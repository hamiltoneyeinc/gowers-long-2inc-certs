# `gowers-long-2inc-certs`

**Machine-Checked Small-Side Bounds, 300-Target `cake_lpr` Certification, and Proof-Mechanism Barriers for the Gowers–Long Conjecture**

- **Author:** Christopher Hamilton (ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615); `christopherhamiltonresearch@gmail.com`), Independent Researcher
- **Target Problem:** Loh / Gowers–Long Conjecture for $2$-Increasing Sequences of Triples (`arXiv:1609.08688`, Conjecture 1.8; Google DeepMind `FormalConjectures` `Arxiv.«1609.08688».maximalLength_le_strong`)
- **Preprint PDF (16 pages, v1.2.0):** [`paper/main.pdf`](paper/main.pdf) (SHA-256 `e37260d433d04a4fe3e6d9edafd662a6708f768e9e6809515c438ac189612c3b`; [LaTeX source](paper/main.tex), [figure script](paper/make_figures.py))
- **Zenodo DOI (`v1.2.0`):** [`10.5281/zenodo.25334628`](https://doi.org/10.5281/zenodo.25334628) (evergreen concept DOI: [`10.5281/zenodo.24685664`](https://doi.org/10.5281/zenodo.24685664); previous `v1.1.0`: [`10.5281/zenodo.24755023`](https://doi.org/10.5281/zenodo.24755023))
- **Overview & Portfolio:** https://hamiltoneyeinc.github.io/

---

## Abstract

A sequence of integer triples is 2-increasing if every earlier triple is strictly smaller than every later triple in at least two of the three coordinates. Loh, and Gowers and Long, conjectured that the maximum length F(n) of such a sequence in {1,...,n}^3 is at most n^(3/2). Equivalently, F(r,s,t) <= sqrt(rst) for every box. The conjecture remains open when the smallest side is at least four. This paper reports three kinds of evidence and keeps them separate. First, 18 audited Lean 4 theorems prove the cyclic box lift L^3 <= F(rst), linear and quadratic bounds for smallest sides two and three, the values F(2)=2, F(3)=4 and F(4)=8, and the lower bound F(n) >= n^(3/2) for perfect squares. Second, the verified checker cake_lpr accepts 300 of 300 binary LRAT refutations (4.56 GB). They cover all 293 nontrivial non-cubic boxes with smallest side at least three and volume at most 600, the cubes n=4,...,8, the sharper bound F(8) <= 21, and one box of volume 624. Third, five explicit constructions, whose combinatorial content is checked in Lean, obstruct natural proof strategies: bilinear sum-of-squares certificates, two entropy inductions, order-free arguments, and bounded-component discharging. Solver-only and dynamic-programming results are reported outside the certified total.

---

## Scope & Exact Verification Tiers (Honesty Boundary)

The strong Gowers–Long conjecture $F(n) \le n^{3/2}$ for general $n$ (and $F(r, s, t) \le \sqrt{rst}$ for $r \ge 4$) remains **open**. Every contribution is separated by exact verification tier:

| Result | Exact Scope | Proof / Verification Tier | Exact Artifact |
|---|---|---|---|
| **3-Fold Cyclic Box-Lift Theorem** | Any $2$-increasing sequence of length $L$ in $[r] \times [q] \times [t]$ lifts to $L^3 \le F(rqt)$ | **Lean 4 (`v4.33.1`) kernel proof** | `Lane2.Wave1.pow_three_le_maximalLength_of_box`, `not_maximalLength_le_strong_of_box` |
| **Sharp `r = 2` Bounds** | `3L <= 2(Y + Z)` and `L^2 <= 2YZ` for all boxes `[2] x [Y] x [Z]` (`r = 1` gives `L <= min(Y, Z)` directly; `r = 2` sharpness `(2, k, 2k)` is a direct check) | **Lean 4 kernel proof** | `GowersLongCerts.R3.box_two_linear_bound`, `box_two_sq_bound` |
| **Sharp `r = 3` Bounds (Both Independent)** | `5L <= 4(Y + Z)` (integer discharging) **and** `L^2 <= 3YZ` (weighted discharging, `4u0v0 = 3`; equality on `(3, 3m, m)` proved for all `m`) | **Lean 4 kernel proof** | `GowersLongCerts.R3.box_three_linear_bound`, `box_three_sq_bound`, `GowersLongCerts.box_three_sharp_family` |
| **Exact Cube Values & Square Lower Bound** | `F(2) = 2`, `F(3) = 4`, `F(4) = 8`; `n^(3/2) <= F(n)` for every perfect square `n` | **Lean 4 kernel proof** | `GowersLongCerts.maximalLength_two/three/four`, `maximalLength_ge_of_isSquare` |
| **Five Barrier Witnesses (B1–B5)** | Finite witnesses B1–B4 (including all 157 cuts of Engine B `P15`) and universal `r = 4` unbounded `(4N+2)`-edge path family for every `N` (B5; closed-form equivalence `r4Seq_eq_paper` for `N in {1,2,5,10}`) | **Lean 4 kernel proof + exact Python `Fraction` checks in `verify_all.py`** (pen-and-paper links to Gram/entropy/method limits noted in paper) | `GowersLongCerts.R3.engineB_witness_isIncreasing₂`, `GowersLongCerts.barrier_B1..B5`, `r4Seq_eq_paper`, `verify_all.py` |
| **300-Target `cake_lpr` Refutations (299 Boxes)** | **300/300 `s VERIFIED UNSAT`** via `CaDiCaL 3.1.0` binary LRAT + `cake_lpr` (4,563,557,089 B / 4.56 GB checked): all 293 nontrivial non-cubic boxes `r >= 3`, `rst <= 600`, `L = isqrt(rst)+1 <= rs` (107 with `r = 3` overlapping Theorem 3.4, 186 with `r >= 4`), 5 cubes `n = 4..8`, sharpened cube bound `F(8) <= 21` via `(8,8,8; 22)`, and `(6,8,13; 25)` (`V = 624`) | **Verified LRAT (`cake_lpr`) + 300/300 regenerated CNF SHA-256 receipts + 8 bundled `.cnf`/`.blrat` pairs (10.5 MB / 10.0 MiB) for live replay; 292 remaining proofs receipt-attested** (depends on unverified encoder `src/encode_box_cnf.py`) | `proofs/lrat_certification_receipts.json`, `proofs/samples/`, `src/encode_box_cnf.py`, `verify_all.py` |
| **Weighted Spectral Equivalence** | Conjecture holds iff trilinear spectral norm `Lambda(P) <= 1` for every 2-increasing `P` | **Pen-and-paper proof** (not formalized in Lean) | `paper/main.pdf` (Proposition 2.2) |
| **Non-LRAT Solver Logs & Exact DP** | `kissat 4.0.4` shortlist beyond `V = 600` (`(7,8,13;27)` UNSAT in 166.27 s; 3 targets hit 180 s time limit); 5,933 exact DP boxes (`r in {2,3,4}`, `min_slack = 0`, archived summary only without per-box output/sweep ranges) | **Non-LRAT solver log & archived C++17 DP summary** (not formally verified) | `proofs/non_lrat_logs/`, `src/chain_dp.cpp` |
| **Dyadic Time-Cut Observation** | Lexicographic tensor powering reduces subpolynomial overhead to `n^(3/2+o(1))` | **Qualitative remark only** | `paper/main.pdf` (Remark 6.1) |

All 18 audited Lean 4 theorems (1,612 lines total across 6 Lean files; recorded in `lean/AXIOM_AUDIT.txt`) build under Lean `v4.33.1` + Mathlib `v4.33.1` with **zero `sorry`**, **zero `admit`**, **zero `native_decide`/`bv_decide`**, **zero warnings**, and standard axioms `[propext, Classical.choice, Quot.sound]` only. (Note: the preserved historical `AUDIT.md` from `v1.1.0` still lists the earlier `v1.0.0` counts of 7 theorems / 1,069 lines; `lean/AXIOM_AUDIT.txt` and `paper/main.pdf` Table 5 & Table 9 reflect the actual 18 audited theorems across 1,612 lines.)

---

## Quick Verification & Deterministic Paper Build

### 1. Zero-Dependency Offline Audit (~1 second, safe under `-O`)
```bash
python3 -O -B verify_all.py
sha256sum -c --strict SHA256SUMS
```
To also live-replay `cake_lpr` on all 8 bundled `.blrat` certificates AND verify adversarial rejection of a truncated LRAT proof:
```bash
python3 -O -B verify_all.py --replay-cake-lpr
```

### 2. Standalone Lean 4 Kernel Build (`lean/` — Mathlib `v4.33.1`)
```bash
cd lean
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

### 3. Regenerate Vector Figures & Deterministic PDF (`paper/`)
Requires Python 3 with `matplotlib` + `Liberation Sans` system font and TeX Live (`pdflatex`, `bibtex`):
```bash
python3 paper/make_figures.py
(cd paper && SOURCE_DATE_EPOCH=1797465600 make)
```
*(Note: Using a different `matplotlib` version updates the PDF producer metadata inside `paper/figures/*.pdf` and may change regenerated PDF hashes relative to `SHA256SUMS`, even when plotted geometry matches.)*

---

## Release History

- **v1.2.0 (2026-12-17, `10.5281/zenodo.25334628`):** Upgrades the manuscript (`paper/main.pdf`, 16 pages) to Rule 18 house style with two pure `Liberation Sans` vector figures (`paper/make_figures.py`, verifying all 300 LRAT receipt totals and 5,933 DP summary counts), explicit bilinear Gram derivation for B1, clickable DOI/arXiv links across all 9 references, and a full forensic correction table (Table 9: 18 audited theorems / 1,612 lines, removal of nonexistent `no_5path_three_colors_y` citation, 300 targets on 299 boxes, 107 `r = 3` vs. 186 `r >= 4` non-cubic split, full 5-line Kissat log, archived DP limits, withdrawal of unarchived `V <= 220` prior-frontier claim, and explicit verification tiers for Proposition 2.2 and Remark 6.1). All Lean files, proofs, receipts, source code, and solver logs from `v1.1.0` are preserved byte-for-byte.
- **v1.1.0 (2026-11-30, `10.5281/zenodo.24755023`):** Added `lean/GowersLongCerts/BarriersAndExact.lean` (11 additional audited Lean 4 theorems, bringing the total to 18).
- **v1.0.0 (2026-11-30):** Initial release with 7 audited Lean 4 theorems and 300 LRAT receipts.

---

## Citation (BibTeX)

```bibtex
@misc{hamilton2026gowerslong,
  author    = {Hamilton, Christopher},
  title     = {Machine-Checked Small-Side Bounds, 300-Target \texttt{cake\_lpr} Certification, and Proof-Mechanism Barriers for the Gowers--Long Conjecture},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  version   = {1.2.0},
  doi       = {10.5281/zenodo.25334628},
  url       = {https://doi.org/10.5281/zenodo.25334628}
}
```

---

## Licensing & Attribution

- **Code, Lean 4 proofs, and verifiers:** MIT License (`LICENSE`).
- **Manuscript, tables, receipts, and bundled certificates:** CC-BY-4.0 (`LICENSE-DATA`).
- **Third-party problem definitions (`lean/GowersLongCerts/Defs.lean` and comparability helpers in `lean/GowersLongCerts/BarriersAndExact.lean`):** Adapted from Google DeepMind's `FormalConjectures` under the Apache License 2.0 (full license text bundled in `LICENSE-APACHE-2.0`; attribution in `NOTICE`).
