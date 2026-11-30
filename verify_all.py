#!/usr/bin/env python3
"""Zero-dependency offline verifier for gowers-long-2inc-certs (safe under python3 -O -B).

Checks:
1. SHA256SUMS integrity across all tracked files (strict).
2. Zero `sorry`, `admit`, `native_decide`, `bv_decide`, or custom `axiom` declarations in Lean 4 sources.
3. Exact CNF regeneration & SHA-256 verification of all 300 boxes in `proofs/lrat_certification_receipts.json`,
   and exact byte-for-byte match of all 8 bundled `.cnf` / `.blrat` sample proof pairs.
4. Exact verification of sharp r = 3 family (3, 3m, m) and r = 4 unbounded (4N + 2)-edge component family.
5. Exact verification of proof-mechanism barriers B1-B4 (including all 157 binary cuts of P15 in exact Fractions).
6. Adversarial negative controls (rejects invalid 2-increasing sequences).
7. Optional: `--replay-cake-lpr` runs `cake_lpr` live on all 8 bundled `.blrat` proofs + truncated tamper rejection.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))
from encode_box_cnf import encode_dimacs_str  # noqa: E402


def require(cond: bool, msg: str = "verification failed") -> None:
    if not cond:
        print(f"VERIFY_FAIL: {msg}", file=sys.stderr)
        raise SystemExit(1)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_sha256sums() -> int:
    sums_path = ROOT / "SHA256SUMS"
    require(sums_path.is_file(), "Missing SHA256SUMS")
    checked = 0
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split("  ", 1)
        target = ROOT / rel
        require(target.is_file(), f"Missing tracked file: {rel}")
        actual = sha256_file(target)
        require(actual == expected, f"SHA-256 mismatch for {rel}: expected {expected}, got {actual}")
        checked += 1
    return checked


def audit_lean_sources() -> dict[str, int]:
    lean_dir = ROOT / "lean"
    lean_files = sorted(lean_dir.rglob("*.lean"))
    require(len(lean_files) >= 5, f"Expected >=5 Lean files, found {len(lean_files)}")
    total_lines = 0
    forbidden = [
        (r"(?m)^\s*axiom\s+", "custom axiom"),
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bbv_decide\b", "bv_decide"),
    ]
    for lf in lean_files:
        txt = lf.read_text(encoding="utf-8")
        total_lines += len(txt.splitlines())
        cleaned = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        cleaned = re.sub(r"--[^\n]*", "", cleaned)
        for pat, label in forbidden:
            m = re.search(pat, cleaned)
            require(m is None, f"Forbidden '{label}' in {lf.relative_to(ROOT)}: {m.group(0) if m else ''!r}")
    return {"lean_files": len(lean_files), "total_lean_lines": total_lines}


def is_2_inc(seq: list[tuple[int, int, int]]) -> bool:
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if sum(seq[i][c] < seq[j][c] for c in range(3)) < 2:
                return False
    return True


def verify_lrat_receipts() -> dict[str, object]:
    rec_path = ROOT / "proofs" / "lrat_certification_receipts.json"
    data = json.loads(rec_path.read_text(encoding="utf-8"))
    boxes = data["boxes"]
    require(data["total_boxes"] == 300 and data["verified_count"] == 300 and data["failed_count"] == 0, "Unexpected LRAT summary counts")
    require(len(boxes) == 300, f"Expected 300 boxes, got {len(boxes)}")

    expected: set[tuple[str, int, int, int, int]] = set()
    for r in range(3, 25):
        for s in range(r, 50):
            for t in range(s, 100):
                if r == s == t:
                    continue
                V = r * s * t
                if V > 600:
                    continue
                L = math.isqrt(V) + 1
                if L > r * s:
                    continue
                cat = "noncubic_le220" if V <= 220 else "noncubic_221_600"
                expected.add((cat, r, s, t, L))
    for n in range(4, 9):
        expected.add(("cube_le600", n, n, n, math.isqrt(n**3) + 1))
    expected.add(("cube_exact_F8", 8, 8, 8, 22))
    expected.add(("post600_tight", 6, 8, 13, 25))

    seen: set[tuple[str, int, int, int, int]] = set()
    receipt_by_key: dict[tuple[int, int, int, int], dict] = {}
    for b in boxes:
        require(b["verified"] is True, f"Unverified box: {b}")
        r, s, t, L = b["r"], b["s"], b["t"], b["L"]
        require(b["V"] == r * s * t, f"Volume mismatch on {(r,s,t)}")
        nv, nc, cnf_txt = encode_dimacs_str(r, s, t, L)
        require(nv == b["vars"] and nc == b["clauses"], f"CNF var/clause mismatch on {(r,s,t,L)}")
        require(sha256_bytes(cnf_txt.encode("ascii")) == b["cnf_sha256"], f"CNF SHA mismatch on {(r,s,t,L)}")
        seen.add((b["category"], r, s, t, L))
        receipt_by_key[(r, s, t, L)] = b

    require(seen == expected, f"Worklist mismatch: missing={expected - seen}, extra={seen - expected}")

    sample_dir = ROOT / "proofs" / "samples"
    sample_blrats = sorted(sample_dir.glob("*.blrat"))
    require(len(sample_blrats) == 8, f"Expected 8 bundled .blrat samples, found {len(sample_blrats)}")
    for blrat in sample_blrats:
        m = re.match(r"^box_(\d+)_(\d+)_(\d+)_L(\d+)\.blrat$", blrat.name)
        require(m is not None, f"Unexpected sample filename: {blrat.name}")
        key = tuple(int(x) for x in m.groups())
        cnf = sample_dir / blrat.name.replace(".blrat", ".cnf")
        require(cnf.is_file(), f"Missing matching CNF for {blrat.name}")
        rec = receipt_by_key[key]
        require(sha256_file(cnf) == rec["cnf_sha256"], f"Sample CNF SHA mismatch: {cnf.name}")
        require(sha256_file(blrat) == rec["blrat_sha256"], f"Sample BLRAT SHA mismatch: {blrat.name}")
        require(blrat.stat().st_size == rec["blrat_bytes"], f"Sample BLRAT size mismatch: {blrat.name}")

    return {
        "total_boxes_cnf_verified": len(boxes),
        "by_category": data["by_category"],
        "bundled_blrat_samples_verified": len(sample_blrats),
    }


def verify_families_and_barriers() -> dict[str, object]:
    for m in (1, 2, 3, 5):
        P = [(i, 3 * (k - 1) + i, k) for k in range(1, m + 1) for i in range(1, 4)]
        require(len(P) == 3 * m and is_2_inc(P), f"r=3 sharp family invalid at m={m}")
        require(len(P) ** 2 == 3 * (3 * m) * m, f"r=3 sharp family bound mismatch at m={m}")

    for N in (1, 2, 5, 10):
        z_list = [1]
        for k in range(1, N + 1):
            z_list.extend([2 * k + 1, 2 * k])
        triples = []
        for idx, z in enumerate(z_list):
            m_idx = idx + 1
            am = 1 if m_idx % 2 == 1 else 3
            triples.append((am, m_idx, z))
            triples.append((am + 1, m_idx + 1, z))
        triples.sort(key=lambda t: (t[2], t[1]))
        require(is_2_inc(triples) and len(triples) == 4 * N + 2, f"r=4 unbounded path invalid at N={N}")
        adj: dict[tuple[str, int], list[tuple[str, int]]] = {}
        for _, y, z in triples:
            adj.setdefault(("y", y), []).append(("z", z))
            adj.setdefault(("z", z), []).append(("y", y))
        start = next(iter(adj))
        vis = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    stack.append(v)
        require(len(vis) == len(adj) == 4 * N + 3, f"r=4 path connectivity failed at N={N}")

    P_sos = [
        (1, 1, 1), (2, 1, 2), (1, 2, 3), (2, 2, 4),
        (3, 3, 1), (3, 5, 2), (4, 4, 3), (4, 5, 4),
    ]
    require(is_2_inc(P_sos), "B1 SOS witness not 2-increasing")
    occ = {(x, y): z for x, y, z in P_sos}
    hole_edges = set()
    by_z: dict[int, list[tuple[int, int]]] = {}
    for x, y, z in P_sos:
        by_z.setdefault(z, []).append((x, y))
    for pts in by_z.values():
        for (x1, y1), (x2, y2) in itertools.combinations(pts, 2):
            h1, h2 = (x1, y2), (x2, y1)
            require(h1 not in occ and h2 not in occ, "B1 hole occupied")
            hole_edges.add(tuple(sorted((h1, h2))))
    require(hole_edges == {
        ((1, 3), (3, 1)),
        ((2, 5), (3, 1)),
        ((2, 5), (4, 2)),
        ((1, 4), (4, 2)),
    }, "B1 hole path mismatch")

    P_time = [(1, 1, 3), (2, 2, 1), (4, 2, 2), (1, 3, 4), (4, 4, 3)]
    require(is_2_inc(P_time), "B2 witness not 2-increasing")
    for k in range(1, 5):
        Lset = set(range(k))
        splits = 0
        for c in range(3):
            fibs: dict[int, set[int]] = {}
            for idx, pt in enumerate(P_time):
                fibs.setdefault(pt[c], set()).add(idx)
            for idxs in fibs.values():
                require(len(idxs) <= 2, "B2 fiber size > 2")
                if (idxs & Lset) and (idxs - Lset):
                    splits += 1
        ratio = Fraction(5**5, (k**k) * ((5 - k) ** (5 - k)) * (4**splits))
        require(ratio < 1, f"B2 failed at k={k}: {ratio}")

    P_cyc = [(3, 2, 1), (1, 1, 1), (2, 1, 3), (3, 3, 3), (1, 3, 2)]
    for i in range(len(P_cyc)):
        for j in range(i + 1, len(P_cyc)):
            lt_ij = sum(P_cyc[i][c] < P_cyc[j][c] for c in range(3)) >= 2
            lt_ji = sum(P_cyc[j][c] < P_cyc[i][c] for c in range(3)) >= 2
            require(lt_ij ^ lt_ji, "B3 not pairwise 2-comparable")
    require(not any(is_2_inc(list(perm)) for perm in itertools.permutations(P_cyc)), "B3 unexpectedly orderable")

    P15 = [
        (1, 1, 2), (2, 1, 3), (3, 2, 1), (4, 2, 2), (3, 3, 3),
        (1, 4, 4), (2, 4, 5), (4, 5, 3), (3, 6, 4), (5, 1, 6),
        (6, 2, 6), (5, 3, 7), (6, 4, 7), (7, 5, 5), (7, 6, 6),
    ]
    require(len(P15) == 15 and is_2_inc(P15), "B4 P15 witness not 2-increasing")
    fibers = [
        {v: {i for i, x in enumerate(col) if x == v} for v in sorted(set(col))}
        for col in zip(*P15)
    ]
    require(all(len(B) <= 3 for F in fibers for B in F.values()), "B4 fiber size > 3")
    factor = {2: Fraction(4), 3: Fraction(27, 4)}
    minimum: dict[int, Fraction] = {}
    cuts_checked = 0
    for c, F in enumerate(fibers):
        for size in range(1, len(F)):
            for A in itertools.combinations(F, size):
                if min(F) not in A:
                    continue
                Lset = set().union(*(F[v] for v in A))
                m = min(len(Lset), 15 - len(Lset))
                Q = Fraction(1)
                for d, D in enumerate(fibers):
                    if d != c:
                        for B in D.values():
                            if (B & Lset) and (B - Lset):
                                Q *= factor[len(B)]
                minimum[m] = min(Q, minimum.get(m, Q))
                cuts_checked += 1
    require(cuts_checked == 157, f"Expected 157 binary cuts, got {cuts_checked}")
    expected_minQ = [
        Fraction(729, 16), Fraction(432), Fraction(2916),
        Fraction(531441, 64), Fraction(19683), Fraction(78732), Fraction(78732),
    ]
    require([minimum[m] for m in range(1, 8)] == expected_minQ, "B4 minQ table mismatch")
    max_ratio = max(Fraction(15**15, (m**m) * ((15 - m) ** (15 - m))) / Q for m, Q in minimum.items())
    exact_expected = Fraction(3**9 * 5**15, 2**10 * 7**14)
    require(max_ratio == exact_expected and max_ratio < 1, f"B4 max ratio mismatch: {max_ratio}")

    require(not is_2_inc([(1, 1, 1), (2, 1, 1)]), "Negative control 1 failed")
    require(not is_2_inc([(1, 2, 3), (2, 2, 3), (3, 3, 4)]), "Negative control 2 failed")

    return {
        "r3_sharp_family_m": [1, 2, 3, 5],
        "r4_unbounded_components_N": [1, 2, 5, 10],
        "B4_binary_cuts_checked": cuts_checked,
        "B4_max_ratio_exact": f"{max_ratio.numerator}/{max_ratio.denominator}",
        "B4_max_G_bits": round(math.log2(float(max_ratio)) / 15.0, 6),
        "negative_controls_passed": 2,
    }


def replay_cake_lpr() -> dict[str, object]:
    checker = os.environ.get("CAKE_LPR") or shutil.which("cake_lpr")
    require(checker is not None, "cake_lpr not found in PATH (set CAKE_LPR=/path/to/cake_lpr)")
    sample_dir = ROOT / "proofs" / "samples"
    checked = 0
    for blrat in sorted(sample_dir.glob("*.blrat")):
        cnf = sample_dir / blrat.name.replace(".blrat", ".cnf")
        proc = subprocess.run([checker, str(cnf), str(blrat)], capture_output=True, text=True, check=False)
        require(proc.returncode == 0 and "s VERIFIED UNSAT" in proc.stdout, f"cake_lpr failed on {blrat.name}: {proc.stdout} {proc.stderr}")
        checked += 1

    smallest = sample_dir / "box_4_4_4_L9.blrat"
    smallest_cnf = sample_dir / "box_4_4_4_L9.cnf"
    with tempfile.TemporaryDirectory(prefix="gl_tamper_") as td:
        trunc = pathlib.Path(td) / "truncated.blrat"
        raw = smallest.read_bytes()
        trunc.write_bytes(raw[: len(raw) // 2])
        bad = subprocess.run([checker, str(smallest_cnf), str(trunc)], capture_output=True, text=True, check=False)
        require(bad.returncode != 0 or "s VERIFIED UNSAT" not in bad.stdout, "Adversarial truncated LRAT proof was not rejected!")
    return {"samples_verified_live": checked, "truncated_proof_rejected": True}


def main() -> None:
    ap = argparse.ArgumentParser(description="Verify gowers-long-2inc-certs archive")
    ap.add_argument("--replay-cake-lpr", action="store_true", help="Replay cake_lpr live on all 8 bundled .blrat proofs + tamper check")
    args = ap.parse_args()

    n_sha = verify_sha256sums()
    lean_info = audit_lean_sources()
    lrat_info = verify_lrat_receipts()
    barrier_info = verify_families_and_barriers()
    out: dict[str, object] = {
        "status": "VERIFY_ALL_PASS",
        "sha256sums_verified": n_sha,
        "lean_audit": lean_info,
        "lrat_receipts": lrat_info,
        "families_and_barriers": barrier_info,
    }
    if args.replay_cake_lpr:
        out["cake_lpr_replay"] = replay_cake_lpr()
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
