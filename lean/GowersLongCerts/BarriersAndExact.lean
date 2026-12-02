import GowersLongCerts.BoxLift
import GowersLongCerts.SmallSides

/-!
# Exact Small Cubes, Square Lower Bound, Sharp `r = 3` Family and Barriers B1–B5

Machine-checked companions to `paper/main.tex` and `verify_all.py`:

1. `maximalLength_two`, `maximalLength_three`, `maximalLength_four`: the exact values
   `F(2) = 2`, `F(3) = 4`, `F(4) = 8` of `Arxiv.«1609.08688».maximalLength`.
   The upper bound `F(4) ≤ 8` is structural: deleting one `x`-value leaves a 2-increasing sequence
   in a `3 × 4 × 4` box (length `≤ 6` by `box_three_linear_bound`); summing over the four deleted
   values counts every triple three times, so `3 L ≤ 24`.
2. `maximalLength_ge_of_isSquare`: `n.sqrt ^ 3 ≤ F(n)` for every perfect square `n`.
3. `box_three_sharp_family`: the family `(3, 3m, m)` attains `L ^ 2 = 3 Y Z` for every `m`.
4. `barrier_B1_SOS_witness` … `barrier_B5_r4_unbounded_paths`: the five proof-mechanism
   barriers of `paper/main.tex` Section 5. Finite witnesses are checked by kernel `decide`
   (`decide +kernel`); B5 is proved for every `N`.

Zero `sorry`, zero native evaluation; standard axioms only (see `AxiomAudit.lean`).
-/

namespace Arxiv.«1609.08688»

/-- Two triples are `2`-comparable if one of them is `2`-less than the other
(verbatim from `FormalConjectures`, Apache-2.0). -/
def IsComparable₂ {α : Type*} [LT α] (t₁ t₂ : Fin 3 → α) : Prop :=
  lt₂ t₁ t₂ ∨ lt₂ t₂ t₁

/-- A list of triples is `2`-comparable if any two distinct members are `2`-comparable
(verbatim from `FormalConjectures`, Apache-2.0). -/
def IsComparableSet₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop :=
  ∀ t₁ ∈ s, ∀ t₂ ∈ s, t₁ ≠ t₂ → IsComparable₂ t₁ t₂

end Arxiv.«1609.08688»

namespace GowersLongCerts

open Arxiv.«1609.08688»

/-! ## Shared helpers -/

lemma lt₂_iff_coords {a b : Fin 3 → ℕ} :
    lt₂ a b ↔ (a 0 < b 0 ∧ a 1 < b 1) ∨ (a 0 < b 0 ∧ a 2 < b 2) ∨ (a 1 < b 1 ∧ a 2 < b 2) := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, 1, by decide, h1, h2⟩
    · exact ⟨0, 2, by decide, h1, h2⟩
    · exact ⟨1, 2, by decide, h1, h2⟩

lemma range_subset_Icc_iff {a : Fin 3 → ℕ} {n : ℕ} :
    Set.range a ⊆ Set.Icc 1 n ↔ ∀ i, 1 ≤ a i ∧ a i ≤ n := by
  simp [Set.range_subset_iff]

lemma maximalLength_le_of_forall {n L : ℕ}
    (h : ∀ s : List (Fin 3 → ℕ), (∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) → IsIncreasing₂ s →
      s.length ≤ L) :
    maximalLength n ≤ L := by
  rw [maximalLength]
  refine csSup_le ⟨0, [], by simp, isIncreasing₂_nil, rfl⟩ ?_
  rintro _ ⟨s, hs₁, hs₂, rfl⟩
  exact h s hs₁ hs₂

lemma maximalLength_eq_of {n L : ℕ}
    (h : ∀ s : List (Fin 3 → ℕ), (∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) → IsIncreasing₂ s →
      s.length ≤ L)
    (w : List (Fin 3 → ℕ)) (hw₁ : ∀ a ∈ w, ∀ i, 1 ≤ a i ∧ a i ≤ n) (hw₂ : IsIncreasing₂ w)
    (hw₃ : w.length = L) :
    maximalLength n = L := by
  rw [maximalLength]
  refine IsGreatest.csSup_eq ⟨⟨w, fun a ha => range_subset_Icc_iff.2 (hw₁ a ha), hw₂, hw₃⟩, ?_⟩
  rintro _ ⟨s, hs₁, hs₂, rfl⟩
  exact h s hs₁ hs₂

lemma inBox_of_range {n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) : ∀ a ∈ s, R3.InBox n n n a := fun a ha =>
  ⟨hs a ha ⟨0, rfl⟩, hs a ha ⟨1, rfl⟩, hs a ha ⟨2, rfl⟩⟩

/-! ## Perfect squares: `n.sqrt ^ 3 ≤ F(n)` -/

/-- The diagonal sequence `(i, i, 1)`, `1 ≤ i ≤ k`, inside `[k] × [k] × [1]`. -/
def diagSeq (k : ℕ) : List (Fin 3 → ℕ) := (List.range k).map fun i => ![i + 1, i + 1, 1]

/-- **Square lower bound** (closes `FormalConjectures` `maximalLength_ge_of_isSquare`):
lifting the diagonal sequence of `[k] × [k] × [1]` through the cyclic box lift gives
`k ^ 3 ≤ F(k ^ 2)`. -/
theorem maximalLength_ge_of_isSquare {n : ℕ} (h : IsSquare n) :
    n.sqrt ^ 3 ≤ maximalLength n := by
  obtain ⟨k, rfl⟩ := h
  have hbox : ∀ a ∈ diagSeq k, Lane2.Wave1.InBox k k 1 a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> omega
  have hinc : IsIncreasing₂ (diagSeq k) := by
    unfold IsIncreasing₂ diagSeq
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => lt₂_iff_coords.2 (Or.inl ⟨by simpa using h, by simpa using h⟩)
  have := Lane2.Wave1.pow_three_le_maximalLength_of_box hbox hinc
  simpa [diagSeq, Nat.sqrt_eq] using this

/-! ## Exact small cubes -/

/-- **`F(2) = 2`.** -/
theorem maximalLength_two : maximalLength 2 = 2 := by
  refine maximalLength_eq_of (fun s hs hinc => ?_) [![1, 1, 1], ![2, 2, 2]] (by decide)
    (by unfold IsIncreasing₂ lt₂; decide) rfl
  have h := R3.box_two_sq_bound (inBox_of_range hs) hinc
  nlinarith

/-- **`F(3) = 4`** (the integer discharging bound `5 L ≤ 4 (3 + 3)` gives `L ≤ 4`). -/
theorem maximalLength_three : maximalLength 3 = 4 := by
  refine maximalLength_eq_of (fun s hs hinc => ?_)
    [![1, 1, 1], ![1, 2, 2], ![2, 1, 3], ![3, 2, 3]] (by decide)
    (by unfold IsIncreasing₂ lt₂; decide) rfl
  have h := R3.box_three_linear_bound (inBox_of_range hs) hinc
  omega

/-- Delete the `x`-value `c` and close the gap, sending `[1..4] \ {c}` monotonically onto
`[1..3]`. -/
def dropX (c : ℕ) (a : Fin 3 → ℕ) : Fin 3 → ℕ :=
  ![if a 0 < c then a 0 else a 0 - 1, a 1, a 2]

lemma lt₂_dropX {c : ℕ} {a b : Fin 3 → ℕ} (ha : a 0 ≠ c) (hb : b 0 ≠ c) (h : lt₂ a b) :
    lt₂ (dropX c a) (dropX c b) := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  have key : ∀ k : Fin 3, a k < b k → dropX c a k < dropX c b k := by
    intro k hk
    fin_cases k <;> simp only [dropX] at hk ⊢ <;> simp at hk ⊢ <;> (try split_ifs) <;> omega
  exact ⟨i, j, hij, key i hi, key j hj⟩

lemma length_filter_ne_le_six {s : List (Fin 3 → ℕ)} (hs : ∀ a ∈ s, ∀ i, 1 ≤ a i ∧ a i ≤ 4)
    (hinc : IsIncreasing₂ s) {c : ℕ} (hc : 1 ≤ c ∧ c ≤ 4) :
    (s.filter fun a => a 0 ≠ c).length ≤ 6 := by
  have hbox : ∀ a ∈ (s.filter fun a => a 0 ≠ c).map (dropX c), R3.InBox 3 4 4 a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_filter] at hb
    have h0 := hs b hb.1 0
    have h1 := hs b hb.1 1
    have h2 := hs b hb.1 2
    have hne : b 0 ≠ c := by simpa using hb.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [dropX] <;> (try split_ifs) <;> omega
  have hinc' : IsIncreasing₂ ((s.filter fun a => a 0 ≠ c).map (dropX c)) := by
    unfold IsIncreasing₂ at hinc ⊢
    rw [List.pairwise_map]
    exact (hinc.filter _).imp_of_mem fun ha hb h =>
      lt₂_dropX (by simpa using (List.mem_filter.1 ha).2) (by simpa using (List.mem_filter.1 hb).2) h
  have := R3.box_three_linear_bound hbox hinc'
  rw [List.length_map] at this
  omega

lemma sum_length_filter_ne {s : List (Fin 3 → ℕ)} (hs : ∀ a ∈ s, 1 ≤ a 0 ∧ a 0 ≤ 4) :
    (s.filter fun a => a 0 ≠ 1).length + (s.filter fun a => a 0 ≠ 2).length +
      (s.filter fun a => a 0 ≠ 3).length + (s.filter fun a => a 0 ≠ 4).length =
        3 * s.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ih' := ih fun b hb => hs b (List.mem_cons_of_mem _ hb)
    have ha := hs a List.mem_cons_self
    obtain h | h | h | h : a 0 = 1 ∨ a 0 = 2 ∨ a 0 = 3 ∨ a 0 = 4 := by omega
    all_goals simp [h] at ih' ⊢; omega

/-- **`F(4) = 8`** (closes `FormalConjectures` `maximalLength_four`). Lower bound: the square
lower bound at `n = 4`. Upper bound: averaging the `r = 3` bound over the deleted `x`-value. -/
theorem maximalLength_four : maximalLength 4 = 8 := by
  refine le_antisymm (maximalLength_le_of_forall fun s hs hinc => ?_) ?_
  · have hs' : ∀ a ∈ s, ∀ i, 1 ≤ a i ∧ a i ≤ 4 := fun a ha => range_subset_Icc_iff.1 (hs a ha)
    have h1 := length_filter_ne_le_six hs' hinc (c := 1) (by norm_num)
    have h2 := length_filter_ne_le_six hs' hinc (c := 2) (by norm_num)
    have h3 := length_filter_ne_le_six hs' hinc (c := 3) (by norm_num)
    have h4 := length_filter_ne_le_six hs' hinc (c := 4) (by norm_num)
    have hsum := sum_length_filter_ne fun a ha => hs' a ha 0
    omega
  · have := maximalLength_ge_of_isSquare (n := 2 * 2) ⟨2, rfl⟩
    rwa [Nat.sqrt_eq] at this

/-! ## Sharp `r = 3` family -/

/-- `P_m = ((i, 3 (k - 1) + i, k))_{1 ≤ k ≤ m, 1 ≤ i ≤ 3}` in the order of `verify_all.py`. -/
def sharpFamily (m : ℕ) : List (Fin 3 → ℕ) :=
  (List.range m).flatMap fun k => (List.range 3).map fun i => ![i + 1, 3 * k + i + 1, k + 1]

/-- **Sharp `r = 3` family:** for every `m` (in particular every `m ≥ 1`), `P_m` is 2-increasing
in `[3] × [3m] × [m]` and attains `box_three_sq_bound` with equality. -/
theorem box_three_sharp_family (m : ℕ) :
    IsIncreasing₂ (sharpFamily m) ∧ (∀ a ∈ sharpFamily m, R3.InBox 3 (3 * m) m a) ∧
      (sharpFamily m).length = 3 * m ∧ (sharpFamily m).length ^ 2 = 3 * (3 * m) * m := by
  have hlen : (sharpFamily m).length = 3 * m := by
    simp only [sharpFamily, List.length_flatMap, List.length_map, List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  refine ⟨?_, ?_, hlen, by rw [hlen]; ring⟩
  · unfold IsIncreasing₂ sharpFamily
    rw [List.pairwise_flatMap]
    refine ⟨fun k _ => ?_, List.pairwise_lt_range.imp fun {k k'} hkk' x hx y hy => ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun hij => by rw [lt₂_iff_coords]; simp; omega
    · simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      rw [lt₂_iff_coords]; simp; omega
  · intro a ha
    simp only [sharpFamily, List.mem_flatMap, List.mem_map, List.mem_range] at ha
    obtain ⟨k, hk, i, hi, rfl⟩ := ha
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> omega

/-! ## Barrier B1: bilinear SOS hole path -/

/-- `P_SOS` in `[4] × [5] × [4]`. -/
def P_SOS : List (Fin 3 → ℕ) :=
  [![1, 1, 1], ![2, 1, 2], ![1, 2, 3], ![2, 2, 4], ![3, 3, 1], ![3, 5, 2], ![4, 4, 3], ![4, 5, 4]]

/-- All pairs `(l[i], l[j])` with `i < j`. -/
def orderedPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: t => t.map (fun b => (a, b)) ++ orderedPairs t

/-- Orient an edge between two cells lexicographically (Python `tuple(sorted(...))`). -/
def normEdge (e : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 ≤ e.2.2) then e else (e.2, e.1)

/-- Rectangle-hole edges: two triples on the same `z`-level at `(x₁, y₁)`, `(x₂, y₂)` give the
hole edge `(x₁, y₂) – (x₂, y₁)` in the `(x, y)`-projection. -/
def holeEdges (P : List (Fin 3 → ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (orderedPairs P).filterMap fun p =>
    if p.1 2 = p.2 2 then some (normEdge ((p.1 0, p.2 1), (p.2 0, p.1 1))) else none

/-- The `(x, y)`-projection. -/
def xyProj (P : List (Fin 3 → ℕ)) : List (ℕ × ℕ) := P.map fun a => (a 0, a 1)

/-- The 5-vertex hole path `(1,3) – (3,1) – (2,5) – (4,2) – (1,4)`. -/
def holePath : List (ℕ × ℕ) := [(1, 3), (3, 1), (2, 5), (4, 2), (1, 4)]

/-- Consecutive edges of a vertex path. -/
def pathEdges (l : List (ℕ × ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) := (l.zip l.tail).map normEdge

/-- **Barrier B1:** `P_SOS` is 2-increasing in `[4] × [5] × [4]`; every hole cell is unoccupied;
and the hole graph of its `(x, y)`-projection is exactly the simple 5-vertex path
`(1,3) – (3,1) – (2,5) – (4,2) – (1,4)`, whose endpoints share the row `x = 1`. -/
theorem barrier_B1_SOS_witness :
    IsIncreasing₂ P_SOS ∧
      (∀ a ∈ P_SOS, (1 ≤ a 0 ∧ a 0 ≤ 4) ∧ (1 ≤ a 1 ∧ a 1 ≤ 5) ∧ (1 ≤ a 2 ∧ a 2 ≤ 4)) ∧
      (∀ e ∈ holeEdges P_SOS, e.1 ∉ xyProj P_SOS ∧ e.2 ∉ xyProj P_SOS) ∧
      holePath.Nodup ∧ (holeEdges P_SOS).Perm (pathEdges holePath) ∧
      holePath.head?.map Prod.fst = some 1 ∧ holePath.getLast?.map Prod.fst = some 1 := by
  refine ⟨by unfold IsIncreasing₂ P_SOS lt₂; decide +kernel, ?_⟩
  decide +kernel

/-! ## Barrier B2: binary time-cut entropy induction -/

/-- `P_time ⊂ [4]^3`. -/
def P_time : List (Fin 3 → ℕ) := [![1, 1, 3], ![2, 2, 1], ![4, 2, 2], ![1, 3, 4], ![4, 4, 3]]

/-- Distinct values of coordinate `c` in `P`. -/
def coordValues (P : List (Fin 3 → ℕ)) (c : Fin 3) : List ℕ := (P.map (· c)).dedup

/-- The fiber of `P` over the value `v` of coordinate `d`. -/
def fiber (P : List (Fin 3 → ℕ)) (d : Fin 3) (v : ℕ) : List (Fin 3 → ℕ) :=
  P.filter fun a => a d = v

/-- Number of coordinate fibers meeting both the prefix `P.take k` and the suffix `P.drop k`. -/
def prefixSplits (P : List (Fin 3 → ℕ)) (k : ℕ) : ℕ :=
  ([0, 1, 2].map fun c : Fin 3 => ((coordValues P c).filter fun v =>
    (P.take k).any (fun a => a c = v) && (P.drop k).any (fun a => a c = v)).length).sum

/-- Denominator of `2 ^ (|P| G) = |P| ^ |P| / (k ^ k (|P| - k) ^ (|P| - k) 4 ^ splits)` at the
prefix cut `k` (every fiber of `P_time` has size `≤ 2`, so a split fiber contributes `4`). -/
def timeCutDen (P : List (Fin 3 → ℕ)) (k : ℕ) : ℕ :=
  k ^ k * (P.length - k) ^ (P.length - k) * 4 ^ prefixSplits P k

/-- **Barrier B2:** `P_time` is 2-increasing in `[4]^3`, all its fibers have size `≤ 2`, and at
every prefix cut `k ∈ {1, 2, 3, 4}` the exact entropy ratio is `2 ^ (5 G) = 3125 / den < 1`
with `den = 4096, 6912, 6912, 4096`. -/
theorem barrier_B2_timecut_refutation :
    IsIncreasing₂ P_time ∧ (∀ a ∈ P_time, ∀ i, 1 ≤ a i ∧ a i ≤ 4) ∧
      (∀ c ∈ ([0, 1, 2] : List (Fin 3)), ∀ v ∈ coordValues P_time c,
        (fiber P_time c v).length ≤ 2) ∧
      P_time.length ^ P_time.length = 3125 ∧
      [1, 2, 3, 4].map (timeCutDen P_time) = [4096, 6912, 6912, 4096] ∧
      ∀ k ∈ [1, 2, 3, 4], P_time.length ^ P_time.length < timeCutDen P_time k := by
  refine ⟨by unfold IsIncreasing₂ P_time lt₂; decide +kernel, ?_⟩
  decide +kernel

/-! ## Barrier B3: pairwise 2-comparable set with a directed 3-cycle -/

/-- `P_cyc`. -/
def P_cyc : List (Fin 3 → ℕ) := [![3, 2, 1], ![1, 1, 1], ![2, 1, 3], ![3, 3, 3], ![1, 3, 2]]

lemma not_isIncreasing₂_of_cycle {l : List (Fin 3 → ℕ)} (hl : IsIncreasing₂ l)
    {a b c : Fin 3 → ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (h₁ : lt₂ a b) (h₂ : lt₂ b c) (h₃ : lt₂ c a) : False := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  exact R3.no_lt₂_triangle (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (k := ⟨k, hk⟩) hl h₁ h₂ h₃

/-- **Barrier B3:** `P_cyc` is pairwise 2-comparable, contains the directed cycle
`(3,2,1) <₂ (1,3,2) <₂ (2,1,3) <₂ (3,2,1)`, and no ordering of it is 2-increasing. -/
theorem barrier_B3_pairwise_cycle :
    IsComparableSet₂ P_cyc ∧ lt₂ ![3, 2, 1] ![1, 3, 2] ∧ lt₂ ![1, 3, 2] ![2, 1, 3] ∧
      lt₂ ![2, 1, 3] ![3, 2, 1] ∧ ∀ l : List (Fin 3 → ℕ), l.Perm P_cyc → ¬ IsIncreasing₂ l := by
  refine ⟨by unfold IsComparableSet₂ IsComparable₂ P_cyc lt₂; decide +kernel,
    ⟨1, 2, by decide, by decide, by decide⟩, ⟨0, 2, by decide, by decide, by decide⟩,
    ⟨0, 1, by decide, by decide, by decide⟩, fun l hl hinc => ?_⟩
  have mem : ∀ a ∈ P_cyc, a ∈ l := fun a ha => hl.mem_iff.2 ha
  exact not_isIncreasing₂_of_cycle hinc (mem ![3, 2, 1] (by simp [P_cyc]))
    (mem ![1, 3, 2] (by simp [P_cyc])) (mem ![2, 1, 3] (by simp [P_cyc]))
    ⟨1, 2, by decide, by decide, by decide⟩ ⟨0, 2, by decide, by decide, by decide⟩
    ⟨0, 1, by decide, by decide, by decide⟩

/-! ## Barrier B4: Engine B coordinate-split entropy, all 157 binary cuts -/

/-- Proper value subsets `A` of coordinate `c` that contain its least value
(`verify_all.py`: `combinations(F, size)` for `1 ≤ size < |F|` with `min(F) ∈ A`). -/
def binaryCuts (P : List (Fin 3 → ℕ)) (c : Fin 3) : List (List ℕ) :=
  (coordValues P c).sublists.filter fun A =>
    decide (A.length < (coordValues P c).length) &&
      decide ((((P.map (· c)).min?).getD 0) ∈ A)

/-- All binary coordinate cuts `S = (c, A)`. -/
def allCuts (P : List (Fin 3 → ℕ)) : List (Fin 3 × List ℕ) :=
  ([0, 1, 2] : List (Fin 3)).flatMap fun c => (binaryCuts P c).map fun A => (c, A)

/-- Number of fibers of size `k`, in the coordinates `d ≠ c`, that the cut `S = (c, A)` splits. -/
def splitFibers (P : List (Fin 3 → ℕ)) (S : Fin 3 × List ℕ) (k : ℕ) : ℕ :=
  ((([0, 1, 2] : List (Fin 3)).filter (· ≠ S.1)).map fun d =>
    ((coordValues P d).filter fun v =>
      decide ((fiber P d v).length = k) && (fiber P d v).any (fun a => a S.1 ∈ S.2) &&
        (fiber P d v).any (fun a => a S.1 ∉ S.2)).length).sum

/-- `m = min(|L|, |P| - |L|)` for the side `L = {a : a c ∈ A}`. -/
def cutMin (P : List (Fin 3 → ℕ)) (S : Fin 3 × List ℕ) : ℕ :=
  min (P.filter fun a => a S.1 ∈ S.2).length (P.length - (P.filter fun a => a S.1 ∈ S.2).length)

/-- Numerator of `2 ^ (|P| G) = |P| ^ |P| / (m ^ m (|P| - m) ^ (|P| - m) Q)` with
`Q = 4 ^ a (27 / 4) ^ b` (`a`, `b` = split fibers of size 2, 3). -/
def cutNum (P : List (Fin 3 → ℕ)) (S : Fin 3 × List ℕ) : ℕ :=
  P.length ^ P.length * 4 ^ splitFibers P S 3

/-- Denominator of the same exact ratio. -/
def cutDen (P : List (Fin 3 → ℕ)) (S : Fin 3 × List ℕ) : ℕ :=
  cutMin P S ^ cutMin P S * (P.length - cutMin P S) ^ (P.length - cutMin P S) *
    4 ^ splitFibers P S 2 * 27 ^ splitFibers P S 3

/-- **Barrier B4 (Engine B):** for the 15-point witness `P₁₅`, every fiber has size `≤ 3`, there
are exactly 157 proper binary coordinate cuts, and every cut has
`2 ^ (15 G) = num / den ≤ 3 ^ 9 5 ^ 15 / (2 ^ 10 7 ^ 14) < 1`, with equality at the `z`-cut
`A = {1}`. -/
theorem barrier_B4_engineB_all_157_cuts :
    IsIncreasing₂ R3.engineBWitness ∧
      (∀ d ∈ ([0, 1, 2] : List (Fin 3)), ∀ v ∈ coordValues R3.engineBWitness d,
        (fiber R3.engineBWitness d v).length ≤ 3) ∧
      (allCuts R3.engineBWitness).length = 157 ∧
      (∀ S ∈ allCuts R3.engineBWitness,
        cutNum R3.engineBWitness S < cutDen R3.engineBWitness S ∧
        cutNum R3.engineBWitness S * 694500426597376 ≤
          cutDen R3.engineBWitness S * 600677490234375) ∧
      ((2 : Fin 3), [1]) ∈ allCuts R3.engineBWitness ∧
      cutNum R3.engineBWitness (2, [1]) * 694500426597376 =
        cutDen R3.engineBWitness (2, [1]) * 600677490234375 ∧
      (600677490234375 : ℕ) = 3 ^ 9 * 5 ^ 15 ∧ (694500426597376 : ℕ) = 2 ^ 10 * 7 ^ 14 := by
  refine ⟨R3.engineB_witness_isIncreasing₂, ?_⟩
  decide +kernel

/-! ## Barrier B5: unbounded colored paths at `r = 4` -/

/-- Block `k` of the `r = 4` path sequence: the triples with `z ∈ {2k, 2k + 1}`. -/
def r4Block (k : ℕ) : List (Fin 3 → ℕ) :=
  [![1, 2 * k + 1, 2 * k], ![2, 2 * k + 2, 2 * k], ![3, 2 * k, 2 * k + 1],
    ![4, 2 * k + 1, 2 * k + 1]]

/-- The `(4N + 2)`-triple sequence of `paper/main.tex` (Section "Why `r = 4` Breaks
Bounded-Component Discharging"), already sorted by `(z, y)`. -/
def r4Seq (N : ℕ) : List (Fin 3 → ℕ) :=
  [![1, 1, 1], ![2, 2, 1]] ++ (List.range N).flatMap fun k => r4Block (k + 1)

/-- `z_1 = 1`, `z_{2k} = 2k + 1`, `z_{2k+1} = 2k`. -/
def zOf (m : ℕ) : ℕ := if m = 1 then 1 else if m % 2 = 0 then m + 1 else m - 1

/-- Path vertex `i`: `y`-vertex `i / 2 + 1` for even `i`, `z`-vertex `z_{i/2+1}` for odd `i`. -/
def r4Vertex (i : ℕ) : ℕ ⊕ ℕ :=
  if i % 2 = 0 then .inl (i / 2 + 1) else .inr (zOf (i / 2 + 1))

/-- The vertex path `y₁, z_{(1)}, y₂, z_{(2)}, …, z_{(2N+1)}, y_{2N+2}`. -/
def r4Path (N : ℕ) : List (ℕ ⊕ ℕ) := (List.range (4 * N + 3)).map r4Vertex

/-- `u v` is an edge of the colored bipartite graph of `S` (`y`-vertices `inl`, `z`-vertices
`inr`; the triple `a` is the edge `a 1 – a 2` of color `a 0`). -/
def ColoredEdge (S : List (Fin 3 → ℕ)) (u v : ℕ ⊕ ℕ) : Prop :=
  ∃ a ∈ S, (u = .inl (a 1) ∧ v = .inr (a 2)) ∨ (u = .inr (a 2) ∧ v = .inl (a 1))

/-- The paper's construction transcribed from `verify_all.py`, before sorting. -/
def r4SeqPaperUnsorted (N : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (2 * N + 1)).map fun i => i + 1).flatMap fun m =>
    [((if m % 2 = 1 then 1 else 3), m, zOf m), ((if m % 2 = 1 then 1 else 3) + 1, m + 1, zOf m)]

/-- `verify_all.py` sorts by `(z, y)`. -/
def zyLE (a b : ℕ × ℕ × ℕ) : Prop := a.2.2 < b.2.2 ∨ (a.2.2 = b.2.2 ∧ a.2.1 ≤ b.2.1)

instance : DecidableRel zyLE := fun a b => by unfold zyLE; infer_instance

/-- The closed form `r4Seq` equals the sorted paper construction for `N ∈ {1, 2, 5, 10}`
(the values checked in `verify_all.py`). -/
theorem r4Seq_eq_paper :
    ∀ N ∈ [1, 2, 5, 10], (r4Seq N).map (fun a => (a 0, a 1, a 2)) =
      (r4SeqPaperUnsorted N).insertionSort zyLE := by
  decide +kernel

lemma r4Seq_isIncreasing₂ (N : ℕ) : IsIncreasing₂ (r4Seq N) := by
  unfold IsIncreasing₂ r4Seq
  rw [List.pairwise_append, List.pairwise_flatMap]
  refine ⟨by simp [lt₂_iff_coords], ⟨fun k _ => ?_,
    List.pairwise_lt_range.imp fun {k k'} hkk' x hx y hy => ?_⟩, fun x hx y hy => ?_⟩
  · simp [r4Block, lt₂_iff_coords]
  · simp only [r4Block, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [lt₂_iff_coords] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [List.mem_flatMap, List.mem_range, r4Block, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    obtain ⟨k, -, hy⟩ := hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [lt₂_iff_coords] <;> omega

lemma r4Seq_length (N : ℕ) : (r4Seq N).length = 4 * N + 2 := by
  simp only [r4Seq, r4Block, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  ring

lemma r4Seq_box (N : ℕ) : ∀ a ∈ r4Seq N,
    (1 ≤ a 0 ∧ a 0 ≤ 4) ∧ (1 ≤ a 1 ∧ a 1 ≤ 2 * N + 2) ∧ (1 ≤ a 2 ∧ a 2 ≤ 2 * N + 1) := by
  intro a ha
  simp only [r4Seq, r4Block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at ha
  rcases ha with (rfl | rfl) | ⟨k, hk, rfl | rfl | rfl | rfl⟩ <;> simp <;> omega

lemma zOf_even {k : ℕ} (hk : 1 ≤ k) : zOf (2 * k) = 2 * k + 1 := by
  unfold zOf; split_ifs <;> omega

lemma zOf_odd {k : ℕ} (hk : 1 ≤ k) : zOf (2 * k + 1) = 2 * k := by
  unfold zOf; split_ifs <;> omega

lemma r4Vertex_even (j : ℕ) : r4Vertex (2 * j) = .inl (j + 1) := by
  unfold r4Vertex; rw [if_pos (by omega)]; congr 2; omega

lemma r4Vertex_odd (j : ℕ) : r4Vertex (2 * j + 1) = .inr (zOf (j + 1)) := by
  unfold r4Vertex; rw [if_neg (by omega)]; congr 3; omega

lemma r4Vertex_injective : Function.Injective r4Vertex := by
  intro i j h
  unfold r4Vertex zOf at h
  split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq] at h <;> omega

/-- Both edges of path step `m` (`y_m – z_m – y_{m+1}`) are triples of `r4Seq N`. -/
lemma mem_r4Seq_of_step {N m : ℕ} (h₁ : 1 ≤ m) (h₂ : m ≤ 2 * N + 1) :
    (∃ x, ![x, m, zOf m] ∈ r4Seq N) ∧ ∃ x, ![x, m + 1, zOf m] ∈ r4Seq N := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [zOf_even (by omega)]
    refine ⟨⟨3, ?_⟩, ⟨4, ?_⟩⟩ <;>
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), ?_⟩) <;>
      simp [r4Block]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨⟨1, by simp [r4Seq, zOf]⟩, ⟨2, by simp [r4Seq, zOf]⟩⟩
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [zOf_odd (by omega)]
      refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩⟩ <;>
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), ?_⟩) <;>
        simp [r4Block]

lemma r4Path_isChain (N : ℕ) : (r4Path N).IsChain (ColoredEdge (r4Seq N)) := by
  unfold r4Path
  rw [List.isChain_map, show 4 * N + 3 = (4 * N + 2).succ from rfl, List.isChain_range_succ]
  intro i hi
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · obtain ⟨⟨x, hx⟩, -⟩ := mem_r4Seq_of_step (N := N) (m := j + 1) (by omega) (by omega)
    refine ⟨_, hx, Or.inl ⟨?_, ?_⟩⟩
    · rw [r4Vertex_even]; simp
    · rw [Nat.succ_eq_add_one, r4Vertex_odd]; simp
  · obtain ⟨-, ⟨x, hx⟩⟩ := mem_r4Seq_of_step (N := N) (m := j + 1) (by omega) (by omega)
    refine ⟨_, hx, Or.inr ⟨?_, ?_⟩⟩
    · rw [r4Vertex_odd]; simp
    · rw [Nat.succ_eq_add_one, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, r4Vertex_even]; simp

lemma r4Path_covers (N : ℕ) : ∀ a ∈ r4Seq N, ∃ i, i + 1 < 4 * N + 3 ∧
    ((r4Vertex i = .inl (a 1) ∧ r4Vertex (i + 1) = .inr (a 2)) ∨
      (r4Vertex i = .inr (a 2) ∧ r4Vertex (i + 1) = .inl (a 1))) := by
  intro a ha
  simp only [r4Seq, r4Block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at ha
  rcases ha with (rfl | rfl) | ⟨k, hk, rfl | rfl | rfl | rfl⟩
  · exact ⟨0, by omega, Or.inl ⟨by decide, by decide⟩⟩
  · exact ⟨1, by omega, Or.inr ⟨by decide, by decide⟩⟩
  · refine ⟨2 * (2 * (k + 1)), by omega, Or.inl ⟨?_, ?_⟩⟩
    · rw [r4Vertex_even]; simp
    · rw [r4Vertex_odd, zOf_odd (by omega)]; simp
  · refine ⟨2 * (2 * (k + 1)) + 1, by omega, Or.inr ⟨?_, ?_⟩⟩
    · rw [r4Vertex_odd, zOf_odd (by omega)]; simp
    · rw [show 2 * (2 * (k + 1)) + 1 + 1 = 2 * (2 * (k + 1) + 1) by ring, r4Vertex_even]
      simp
  · refine ⟨2 * (2 * k + 1), by omega, Or.inl ⟨?_, ?_⟩⟩
    · rw [r4Vertex_even]; simp; omega
    · rw [r4Vertex_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, zOf_even (by omega)]; simp
  · refine ⟨2 * (2 * k + 1) + 1, by omega, Or.inr ⟨?_, ?_⟩⟩
    · rw [r4Vertex_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, zOf_even (by omega)]; simp
    · rw [show 2 * (2 * k + 1) + 1 + 1 = 2 * (2 * k + 2) by ring, r4Vertex_even]; simp; ring

/-- **Barrier B5 (`r = 4` unbounded paths):** for every `N` (in particular every `N ≥ 1`), the
`(4N + 2)`-triple sequence `r4Seq N` is 2-increasing in `[4] × [2N + 2] × [2N + 1]`, and its
colored bipartite graph on `[2N + 2] ⊔ [2N + 1]` contains the simple path `r4Path N` with
`4N + 3` distinct vertices whose `4N + 2` consecutive steps are edges of the graph and traverse
the edge of every one of the `4N + 2` triples. -/
theorem barrier_B5_r4_unbounded_paths (N : ℕ) :
    IsIncreasing₂ (r4Seq N) ∧ (r4Seq N).length = 4 * N + 2 ∧
      (∀ a ∈ r4Seq N,
        (1 ≤ a 0 ∧ a 0 ≤ 4) ∧ (1 ≤ a 1 ∧ a 1 ≤ 2 * N + 2) ∧ (1 ≤ a 2 ∧ a 2 ≤ 2 * N + 1)) ∧
      (r4Path N).length = 4 * N + 3 ∧ (r4Path N).Nodup ∧
      (r4Path N).IsChain (ColoredEdge (r4Seq N)) ∧
      ∀ a ∈ r4Seq N, ∃ i, ∃ h : i + 1 < (r4Path N).length,
        ((r4Path N)[i] = .inl (a 1) ∧ (r4Path N)[i + 1] = .inr (a 2)) ∨
          ((r4Path N)[i] = .inr (a 2) ∧ (r4Path N)[i + 1] = .inl (a 1)) := by
  refine ⟨r4Seq_isIncreasing₂ N, r4Seq_length N, r4Seq_box N, by simp [r4Path],
    List.nodup_range.map r4Vertex_injective, r4Path_isChain N, fun a ha => ?_⟩
  obtain ⟨i, hi, h⟩ := r4Path_covers N a ha
  exact ⟨i, by simpa [r4Path] using hi, by simpa [r4Path] using h⟩

end GowersLongCerts
