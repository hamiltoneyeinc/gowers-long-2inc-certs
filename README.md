# `gowers-long-2inc-certs`

**Machine-Checked Lean 4 Small-Side & Cyclic Box-Lift Proofs, 300-Box `cake_lpr` LRAT Certification (`r >= 3, rst <= 600` & `F(8) <= 21`), and Five Verified Proof-Mechanism Barriers for the Loh / Gowers–Long Conjecture**

- **Author:** Christopher Hamilton (`christopherhamiltonresearch@gmail.com`), Independent Researcher
- **Target Problem:** Loh / Gowers–Long Conjecture for $2$-Increasing Sequences of Triples (`arXiv:1609.08688`, Conjecture 1.8; Google DeepMind `FormalConjectures` `Arxiv.«1609.08688».maximalLength_le_strong`)
- **Manuscript PDF:** [`paper/main.pdf`](paper/main.pdf) ([LaTeX source](paper/main.tex))
- **Overview & Portfolio:** https://hamiltoneyeinc.github.io/

---

## Abstract

A sequence of triples in $[r] \times [s] \times [t]$ is $2$-increasing if every earlier triple is strictly smaller than every later triple in at least two coordinates. The Loh / Gowers–Long conjecture (`arXiv:1505.07312`, `arXiv:1609.08688`, Conjecture 1.8) posits $F(n) \le n^{3/2}$, equivalently $F(r, s, t) \le \sqrt{rst}$. General $r \ge 4$ remains **open**. This `v1.1.0` archive provides a **1,612-line** standalone Lean 4 (`v4.33.1`, Mathlib) formalization (**18 audited theorems** across 6 files, zero `sorry`, zero `native_decide`, standard axioms only) proving the 3-fold cyclic box-lift theorem ($`L^3 \le F(rqt)`$), sharp $r = 2$ and $r = 3$ linear and quadratic bounds independently via discharging ($3L \le 2(Y+Z)$, $L^2 \le 2YZ$, $5L \le 4(Y+Z)$, and $L^2 \le 3YZ$, with sharpness family $(3, 3m, m)$ proved for all $m$), exact cube values $F(2) = 2$, $F(3) = 4$, $F(4) = 8$, the square lower bound $n^{3/2} \le F(n)$ for all perfect squares $n$, and **all five barrier theorems (B1–B5)** — including all 157 cuts of Engine B (B4) and the universal $r = 4$ unbounded path family for all $N$ (B5) — directly in Lean 4; paired with **300/300 `s VERIFIED UNSAT`** `CaDiCaL 3.1.0` binary LRAT + `cake_lpr` certificates covering all 293 nontrivial non-cubic boxes with $r \ge 3$, $rst \le 600$, and $L = \lfloor \sqrt{rst} \rfloor + 1 \le rs$ ($r \le 2$ proved in Lean), cubes $n = 4..8$, the sharpened bound $F(8) \le 21$, and $(6, 8, 13; 25)$ (with 8 representative `.cnf`/`.blrat` pairs [10.5 MB] bundled for live `cake_lpr` replay).

---

## Scope & Exact Verification Tiers (Honesty Boundary)

The strong Gowers–Long conjecture $F(n) \le n^{3/2}$ for general $n$ (and $F(r, s, t) \le \sqrt{rst}$ for $r \ge 4$) remains **open**. Every contribution is separated by exact verification tier:

| Result | Mathematical Scope | Proof / Verification Tier | Exact Artifact |
|---|---|---|---|
| **3-Fold Cyclic Box-Lift Theorem** | Any $2$-increasing sequence of length $L$ in $[r] \times [q] \times [t]$ lifts to $L^3 \le F(rqt)$ | **Pure Lean 4 (`v4.33.1`) kernel proof** | `Lane2.Wave1.pow_three_le_maximalLength_of_box`, `not_maximalLength_le_strong_of_box` |
| **Sharp `r = 2` Bounds** | `3L <= 2(Y + Z)` and `L^2 <= 2YZ` for all boxes `[2] x [Y] x [Z]` | **Pure Lean 4 kernel proof** | `GowersLongCerts.R3.box_two_linear_bound`, `box_two_sq_bound` |
| **Sharp `r = 3` Bounds (Both Independent)** | `5L <= 4(Y + Z)` (integer discharging) **and** `L^2 <= 3YZ` (real weighted discharging, `4uv = 3`; sharp at `(3, 3m, m)`) | **Pure Lean 4 kernel proof** | `GowersLongCerts.R3.box_three_linear_bound`, `box_three_sq_bound` |
| **15-Point Engine B Witness Validity** | Machine-checked $2$-increasing validity of `P15` in `[7] x [6] x [7]` | **Pure Lean 4 kernel proof** | `GowersLongCerts.R3.engineB_witness_isIncreasing₂` |
| **300-Box `cake_lpr` Certification** | **300/300 `s VERIFIED UNSAT`** via `CaDiCaL 3.1.0` binary LRAT + `cake_lpr` (4.56 GB checked): all 293 nontrivial non-cubic boxes `r >= 3`, `rst <= 600`, `L = isqrt(rst)+1 <= rs` (62 with `V <= 220`, 231 with `221 <= V <= 600`; `r <= 2` proved in Lean), 5 cubes `n = 4..8`, sharpened cube bound `F(8) <= 21` via `(8,8,8; 22)`, and `(6,8,13; 25)` | **Verified LRAT (`cake_lpr`) + 300/300 regenerated CNF SHA-256 receipts + 8 bundled `.blrat` proofs (10.5 MB / 10.0 MiB) for live replay; remaining 292 traces receipt-attested** | `proofs/lrat_certification_receipts.json`, `proofs/samples/`, `src/encode_box_cnf.py`, `verify_all.py` |
| **Auxiliary Non-LRAT Logs** | `(7, 8, 13; 27)` (`V = 728`) UNSAT via `kissat 4.0.4` (166.27 s; timed out in CaDiCaL LRAT at 180 s); 5,933 exact DP boxes (`r = 2, 3, 4`, `min_slack = 0`) | **Archived solver logs (non-LRAT) & exact C++17 DP summary** | `proofs/non_lrat_logs/`, `src/chain_dp.cpp` |
| **Exact Cube Values, Square Lower Bound & `r = 3` Sharpness (`v1.1.0`)** | `F(2) = 2`, `F(3) = 4`, `F(4) = 8`; `n^(3/2) <= F(n)` for every perfect square `n`; `(3, 3m, m)` achieves `L^2 = 3YZ` for every `m` | **Pure Lean 4 (`v4.33.1`) kernel proof** | `GowersLongCerts.BarriersAndExact` (`maximalLength_two/three/four`, `maximalLength_ge_of_isSquare`, `box_three_sharp_family`) |
| **Five Verified Barriers (B1–B5) + Dyadic Equivalence (`v1.1.0`)** | B1 bilinear SOS 8-pt hole path, B2 5-pt binary time-cut entropy, B3 5-triple cyclic seed, B4 15-pt exact-rational Engine B refutation across all 157 binary cuts, B5 universal `r = 4` unbounded `(4N+2)`-edge path family for every `N`; plus dyadic tensor-amplification remark | **Pure Lean 4 kernel proof (`v1.1.0`) + exact Python `Fraction` checks in `verify_all.py`** | `GowersLongCerts.BarriersAndExact` (`barrier_B1..B4`, `barrier_B5_r4_unbounded_paths`, `r4Seq_eq_paper`), `paper/main.pdf`, `verify_all.py` |

All Lean 4 theorems (1,612 lines total across 6 Lean files; 18 audited theorems recorded in `lean/AXIOM_AUDIT.txt`) compile cleanly under Lean `v4.33.1` + Mathlib `v4.33.1` with **zero `sorry`**, **zero `admit`**, **zero `native_decide`/`bv_decide`**, **zero warnings**, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

---

## Quick Verification

### 1. Zero-Dependency Offline Audit (~1 second, safe under `-O`)
```bash
python3 -O -B verify_all.py
```
To also live-replay `cake_lpr` on all 8 bundled `.blrat` certificates AND verify adversarial rejection of a truncated LRAT proof:
```bash
python3 -O -B verify_all.py --replay-cake-lpr
```
To independently verify `SHA256SUMS`:
```bash
sha256sum -c --strict SHA256SUMS
```

### 2. Standalone Lean 4 Kernel Build (`lean/` — Mathlib `v4.33.1`)
```bash
cd lean
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

---

## Citation (BibTeX)

```bibtex
@misc{hamilton2026gowerslong,
  author       = {Hamilton, Christopher},
  title        = {Machine-Checked Small-Side Bounds, 300-Box \texttt{cake\_lpr} Certification, and Proof-Mechanism Barriers for the Gowers--Long Conjecture},
  year         = {2026},
  version      = {1.1.0},
  howpublished = {\url{https://github.com/hamiltoneyeinc/gowers-long-2inc-certs}}
}
```

---

## Licensing & Attribution

- **Code, Lean 4 proofs, and verifiers:** MIT License (`LICENSE`).
- **Manuscript, tables, receipts, and bundled certificates:** CC-BY-4.0 (`LICENSE-DATA`).
- **Third-party problem definitions (`lean/GowersLongCerts/Defs.lean`):** Adapted verbatim from Google DeepMind's `FormalConjectures` under the Apache License 2.0 (full license text bundled in `LICENSE-APACHE-2.0`; attribution in `NOTICE`).
