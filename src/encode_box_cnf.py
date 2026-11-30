#!/usr/bin/env python3
"""Deterministic DIMACS CNF encoder for 2-increasing sequences of length L in [r] x [s] x [t].

Encodes existence of a 2-increasing sequence a[0], a[1], ..., a[L-1] in {1..r} x {1..s} x {1..t}.
Without loss of generality, by endpoint extremality a[0] = (1, 1, 1) and a[L-1] = (r, s, t),
so only the L - 2 interior points a[1], ..., a[L-2] require order-encoded coordinate variables.
When equal side lengths occur (r == s or s == t), exact coordinate-permutation symmetry breaking
constrains a[1] lexicographically.

Usage:
    python3 encode_box_cnf.py R S T L [output.cnf]
"""
from __future__ import annotations

import pathlib
import sys


def encode_dimacs_str(r: int, s: int, t: int, L: int) -> tuple[int, int, str]:
    dims = (r, s, t)
    var_id = 0
    ge: dict[tuple[int, int, int], int] = {}
    for k in range(1, L - 1):
        for c in range(3):
            for v in range(2, dims[c] + 1):
                var_id += 1
                ge[(k, c, v)] = var_id

    lt: dict[tuple[int, int, int], int] = {}
    for u in range(1, L - 1):
        for v in range(u + 1, L - 1):
            for c in range(3):
                var_id += 1
                lt[(u, v, c)] = var_id

    clauses: list[tuple[int, ...]] = []
    # 1. Order-encoding monotonicity: (x >= v+1) -> (x >= v)
    for k in range(1, L - 1):
        for c in range(3):
            d = dims[c]
            for v in range(2, d):
                clauses.append((-ge[(k, c, v + 1)], ge[(k, c, v)]))

    # 2. Boundary pairs: (1,1,1) <_2 a[k] and a[k] <_2 (r,s,t)
    for k in range(1, L - 1):
        g = [ge[(k, c, 2)] if dims[c] >= 2 else None for c in range(3)]
        for a, b in ((g[0], g[1]), (g[0], g[2]), (g[1], g[2])):
            clauses.append(tuple(x for x in (a, b) if x is not None))
        h = [-ge[(k, c, dims[c])] if dims[c] >= 2 else None for c in range(3)]
        for a, b in ((h[0], h[1]), (h[0], h[2]), (h[1], h[2])):
            clauses.append(tuple(x for x in (a, b) if x is not None))

    # 3. Internal pairs: a[u] <_2 a[v] for 1 <= u < v <= L-2
    for u in range(1, L - 1):
        for v in range(u + 1, L - 1):
            l0, l1, l2 = lt[(u, v, 0)], lt[(u, v, 1)], lt[(u, v, 2)]
            clauses.append((l0, l1))
            clauses.append((l0, l2))
            clauses.append((l1, l2))
            for c in range(3):
                lc = lt[(u, v, c)]
                d = dims[c]
                if d < 2:
                    clauses.append((-lc,))
                else:
                    clauses.append((-lc, ge[(v, c, 2)]))
                    for w in range(2, d):
                        clauses.append((-lc, -ge[(u, c, w)], ge[(v, c, w + 1)]))
                    clauses.append((-lc, -ge[(u, c, d)]))

    # 4. Exact coordinate-permutation symmetry breaking on a[1]
    if L >= 3:
        if r == s:
            for v in range(2, r + 1):
                clauses.append((-ge[(1, 0, v)], ge[(1, 1, v)]))
        if s == t:
            for v in range(2, s + 1):
                clauses.append((-ge[(1, 1, v)], ge[(1, 2, v)]))

    lines = [f"p cnf {var_id} {len(clauses)}\n"]
    lines.extend(" ".join(str(x) for x in cl) + " 0\n" for cl in clauses)
    return var_id, len(clauses), "".join(lines)


def main() -> None:
    if len(sys.argv) not in (5, 6):
        raise SystemExit("Usage: encode_box_cnf.py R S T L [output.cnf]")
    r, s, t, L = map(int, sys.argv[1:5])
    nv, nc, text = encode_dimacs_str(r, s, t, L)
    if len(sys.argv) == 6:
        pathlib.Path(sys.argv[5]).write_text(text, encoding="ascii")
        print(f"Wrote {sys.argv[5]}: vars={nv}, clauses={nc}")
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
