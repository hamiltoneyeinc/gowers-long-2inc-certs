# Independent Audit & Verification Log (`gowers-long-2inc-certs`)

## 1. Standalone Lean 4 Kernel Audit (`v4.33.1`, Mathlib `v4.33.1`)
Built cleanly via `lake build` (0 errors, 0 warnings) and audited via `lake env lean AxiomAudit.lean`:
- `Lane2.Wave1.pow_three_le_maximalLength_of_box`: `[propext, Classical.choice, Quot.sound]`
- `Lane2.Wave1.not_maximalLength_le_strong_of_box`: `[propext, Classical.choice, Quot.sound]`
- `GowersLongCerts.R3.box_two_linear_bound`: `[propext, Classical.choice, Quot.sound]`
- `GowersLongCerts.R3.box_two_sq_bound`: `[propext, Classical.choice, Quot.sound]`
- `GowersLongCerts.R3.box_three_linear_bound`: `[propext, Classical.choice, Quot.sound]`
- `GowersLongCerts.R3.box_three_sq_bound`: `[propext, Classical.choice, Quot.sound]`
- `GowersLongCerts.R3.engineB_witness_isIncreasing₂`: `[propext, Quot.sound]`

Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero custom axioms across all 1,069 lines in `lean/`.

## 2. `CaDiCaL 3.1.0` Binary LRAT + `cake_lpr` Machine-Checked Certification
- **Total certified boxes:** **300 / 300 `s VERIFIED UNSAT`** (`4,563,557,089` bytes total checked binary LRAT; `457.03` s wall time; `1062.97` s cumulative CaDiCaL; `175.22` s cumulative `cake_lpr`):
  - `noncubic_le220`: 62 / 62 (all sorted non-cubic boxes `r >= 3`, `rst <= 220`, `L = isqrt(rst) + 1 <= rs`; `r <= 2` proved in Lean)
  - `noncubic_221_600`: 231 / 231 (all sorted non-cubic boxes `r >= 3`, `221 <= rst <= 600`, `L = isqrt(rst) + 1 <= rs`)
  - `cube_le600`: 5 / 5 (`n = 4..8` at `L = isqrt(n^3) + 1`)
  - `cube_exact_F8`: 1 / 1 (`(8, 8, 8; 22)`, certifying `F(8) <= 21`, strictly sharper than `isqrt(512) = 22`)
  - `post600_tight`: 1 / 1 (`(6, 8, 13; 25)`, `V = 624`, `L^2 - V = 1`)
- **Non-LRAT auxiliary logs (`proofs/non_lrat_logs/`):**
  - `kissat_post600_shortlist.log`: `(7, 8, 13; 27)` (`V = 728`) solved UNSAT in `166.27` s by `kissat 4.0.4` (timed out under CaDiCaL LRAT at the 180 s cap; excluded from the 300-box `cake_lpr` total).
  - `chain_dp_5933_summary.json`: summary of 5,933 exact frontier-DP boxes (`r = 2`: 4,983; `r = 3`: 755; `r = 4`: 195; `min_slack = 0`; every witness replay-verified `OK`).
- **Bundled live replay:** 8 representative `.cnf`/`.blrat` pairs (`10,476,160` bytes = `10.5 MB` / `10.0 MiB`) are bundled in `proofs/samples/` and checked live via `python3 -O -B verify_all.py --replay-cake-lpr`, including an adversarial truncated-LRAT tamper test confirming `cake_lpr` rejects corrupted proofs. The remaining 292 `.blrat` traces (including `F(8) <= 21` [80.3 MB] and `(6,8,13; 25)` [135.8 MB]) are receipt-attested in `proofs/lrat_certification_receipts.json` and reproducible via `src/encode_box_cnf.py` + `CaDiCaL 3.1.0` + `cake_lpr`.

## 3. Mathematical Precision & Barrier Audits
- **Independent $r = 3$ bounds:** Note that $5L \le 4(Y + Z)$ does not algebraically imply $L^2 \le 3YZ$ on $(3, 3m, m)$ (since $4(4m)/5 = 3.2m > 3m$). Both inequalities are proved independently in `SmallSides.lean` (integer discharging for $5L \le 4(Y+Z)$ and real weighted discharging with $4uv = 3$ for $L^2 \le 3YZ$).
- **Exact rational Engine B refutation:** `verify_all.py` checks all 157 proper binary coordinate cuts of the 15-point witness `P15` in exact `fractions.Fraction` arithmetic, confirming $\max 2^{15 G} = 3^9 \cdot 5^{15} / (2^{10} \cdot 7^{14}) = 600677490234375 / 694500426597376 < 1$ ($\max G \approx -0.013959 < 0$).
