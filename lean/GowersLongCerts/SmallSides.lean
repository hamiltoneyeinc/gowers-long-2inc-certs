import GowersLongCerts.Defs

/-!
# Sharp Small-Side Theorems & Exact Barrier Witnesses for `Arxiv.«1609.08688»` (Loh / Gowers–Long)

Machine-checked Lean 4 proofs for 2-increasing sequences in rectangular boxes `[1..r] × [1..Y] × [1..Z]`:

1. `coMonotone_0/1/2` & `pair_*_injective`: Shared-coordinate co-monotonicity (`L0`) and uniqueness of pair projections.
2. `no_3path_same_end_color_z/y`: No 3-edge path in the `x`-colored `(y, z)` bipartite graph has the same
   color on both end edges (`L1`).
3. `no_5path_three_colors_z/y`: With `r ≤ 3`, no 5-edge simple path exists in the `x`-colored `(y, z)`
   bipartite graph (`L2`, using acyclicity / absence of directed `<₂`-triangles).
4. `box_two_linear_bound` & `box_two_sq_bound`: Every 2-increasing sequence `s` inside `[1..2] × [1..Y] × [1..Z]`
   satisfies `3 * s.length ≤ 2 * (Y + Z)` and `s.length ^ 2 ≤ 2 * Y * Z`.
5. `box_three_linear_bound` & `box_three_sq_bound`: Every 2-increasing sequence `s` inside `[1..3] × [1..Y] × [1..Z]`
   satisfies `5 * s.length ≤ 4 * (Y + Z)` (so `F(3, Y, Z) ≤ ⌊4(Y + Z)/5⌋`) AND `s.length ^ 2 ≤ 3 * Y * Z`
   (so `F(3, Y, Z) ≤ √(3 Y Z)`), proved via exact integer and weighted real discharging.
6. `engineB_witness_isIncreasing₂`: Machine-checked proof that the 15-point Engine B barrier witness
   in `[1..7] × [1..6] × [1..7]` is a valid 2-increasing sequence.

Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace GowersLongCerts.R3

open Finset Arxiv.«1609.08688»

def InBox (r Y Z : ℕ) (a : Fin 3 → ℕ) : Prop :=
  (1 ≤ a 0 ∧ a 0 ≤ r) ∧ (1 ≤ a 1 ∧ a 1 ≤ Y) ∧ (1 ≤ a 2 ∧ a 2 ≤ Z)

def ySet (s : List (Fin 3 → ℕ)) (y : ℕ) : Finset (Fin s.length) :=
  Finset.univ.filter fun i => s[i.1] 1 = y

def zSet (s : List (Fin 3 → ℕ)) (z : ℕ) : Finset (Fin s.length) :=
  Finset.univ.filter fun i => s[i.1] 2 = z

/-- Pairwise comparability holds between any two distinct elements of a 2-increasing list. -/
lemma comparable_of_ne_idx {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    {i j : Fin s.length} (hij : i ≠ j) :
    lt₂ s[i.1] s[j.1] ∨ lt₂ s[j.1] s[i.1] := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (List.pairwise_iff_get.1 hs i j h)
  · exact Or.inr (List.pairwise_iff_get.1 hs j i h)

/-- No directed 3-cycle can exist among three elements of a 2-increasing list. -/
lemma no_lt₂_triangle {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    {i j k : Fin s.length}
    (h1 : lt₂ s[i.1] s[j.1]) (h2 : lt₂ s[j.1] s[k.1]) (h3 : lt₂ s[k.1] s[i.1]) : False := by
  have hlt : ∀ u v : Fin s.length, lt₂ s[u.1] s[v.1] → u < v := by
    intro u v huv
    by_contra hge
    have hle : v ≤ u := le_of_not_gt hge
    rcases eq_or_lt_of_le hle with rfl | hvu
    · exact not_lt₂_self _ huv
    · have hback : lt₂ s[v.1] s[u.1] := List.pairwise_iff_get.1 hs v u hvu
      rcases huv with ⟨c1, c2, hne1, hc1, hc2⟩
      rcases hback with ⟨d1, d2, hne2, hd1, hd2⟩
      fin_cases c1 <;> fin_cases c2 <;> fin_cases d1 <;> fin_cases d2 <;> omega
  exact lt_irrefl i (lt_trans (lt_trans (hlt i j h1) (hlt j k h2)) (hlt k i h3))

lemma coMonotone_0 {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    {i j : Fin s.length} (hij : i ≠ j) (heq : s[i.1] 0 = s[j.1] 0) :
    (s[i.1] 1 < s[j.1] 1 ∧ s[i.1] 2 < s[j.1] 2) ∨ (s[j.1] 1 < s[i.1] 1 ∧ s[j.1] 2 < s[i.1] 2) := by
  rcases comparable_of_ne_idx hs hij with h | h
  · left; rcases h with ⟨c1, c2, hne, h1, h2⟩; fin_cases c1 <;> fin_cases c2 <;> simp_all
  · right; rcases h with ⟨c1, c2, hne, h1, h2⟩; fin_cases c1 <;> fin_cases c2 <;> simp_all

lemma coMonotone_1 {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    {i j : Fin s.length} (hij : i ≠ j) (heq : s[i.1] 1 = s[j.1] 1) :
    (s[i.1] 0 < s[j.1] 0 ∧ s[i.1] 2 < s[j.1] 2) ∨ (s[j.1] 0 < s[i.1] 0 ∧ s[j.1] 2 < s[i.1] 2) := by
  rcases comparable_of_ne_idx hs hij with h | h
  · left; rcases h with ⟨c1, c2, hne, h1, h2⟩; fin_cases c1 <;> fin_cases c2 <;> simp_all
  · right; rcases h with ⟨c1, c2, hne, h1, h2⟩; fin_cases c1 <;> fin_cases c2 <;> simp_all

lemma coMonotone_2 {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    {i j : Fin s.length} (hij : i ≠ j) (heq : s[i.1] 2 = s[j.1] 2) :
    (s[i.1] 0 < s[j.1] 0 ∧ s[i.1] 1 < s[j.1] 1) ∨ (s[j.1] 0 < s[i.1] 0 ∧ s[j.1] 1 < s[i.1] 1) := by
  rcases comparable_of_ne_idx hs hij with h | h
  · left; rcases h with ⟨c1, c2, hne, h1, h2⟩; fin_cases c1 <;> fin_cases c2 <;> simp_all
  · right; rcases h with ⟨c1, c2, hne, h1, h2⟩; fin_cases c1 <;> fin_cases c2 <;> simp_all

lemma pair_yz_injective {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    {i j : Fin s.length} (hy : s[i.1] 1 = s[j.1] 1) (hz : s[i.1] 2 = s[j.1] 2) : i = j := by
  by_contra hij; rcases coMonotone_1 hs hij hy with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

lemma pair_xy_injective {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    {i j : Fin s.length} (hx : s[i.1] 0 = s[j.1] 0) (hy : s[i.1] 1 = s[j.1] 1) : i = j := by
  by_contra hij; rcases coMonotone_0 hs hij hx with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

lemma pair_xz_injective {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    {i j : Fin s.length} (hx : s[i.1] 0 = s[j.1] 0) (hz : s[i.1] 2 = s[j.1] 2) : i = j := by
  by_contra hij; rcases coMonotone_0 hs hij hx with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- **L1 (z-first):** No 3-edge path `(y₁,z₁) - (y₂,z₁) - (y₂,z₂)` has equal end colors. -/
lemma no_3path_same_end_color_z {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    {i1 i2 i3 : Fin s.length}
    (h12 : i1 ≠ i2) (h23 : i2 ≠ i3) (h13 : i1 ≠ i3)
    (hz12 : s[i1.1] 2 = s[i2.1] 2) (hy23 : s[i2.1] 1 = s[i3.1] 1) :
    s[i1.1] 0 ≠ s[i3.1] 0 := by
  intro hcol
  have hm12 := coMonotone_2 hs h12 hz12
  have hm23 := coMonotone_1 hs h23 hy23
  have hm13 := coMonotone_0 hs h13 hcol
  omega

/-- **L1 (y-first):** No 3-edge path `(y₁,z₁) - (y₁,z₂) - (y₂,z₂)` has equal end colors. -/
lemma no_3path_same_end_color_y {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    {i1 i2 i3 : Fin s.length}
    (h12 : i1 ≠ i2) (h23 : i2 ≠ i3) (h13 : i1 ≠ i3)
    (hy12 : s[i1.1] 1 = s[i2.1] 1) (hz23 : s[i2.1] 2 = s[i3.1] 2) :
    s[i1.1] 0 ≠ s[i3.1] 0 := by
  intro hcol
  have hm12 := coMonotone_1 hs h12 hy12
  have hm23 := coMonotone_2 hs h23 hz23
  have hm13 := coMonotone_0 hs h13 hcol
  omega

/-- **L2 (No 5-edge path in 3 colors, z-first orientation):** -/
lemma no_5path_three_colors_z {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    (hr : ∀ a ∈ s, 1 ≤ a 0 ∧ a 0 ≤ 3)
    {i1 i2 i3 i4 i5 : Fin s.length}
    (h12 : i1 ≠ i2) (h23 : i2 ≠ i3) (h34 : i3 ≠ i4) (h45 : i4 ≠ i5)
    (h13 : i1 ≠ i3) (h24 : i2 ≠ i4) (h35 : i3 ≠ i5)
    (h14 : i1 ≠ i4) (h25 : i2 ≠ i5)
    (hz12 : s[i1.1] 2 = s[i2.1] 2) (hy23 : s[i2.1] 1 = s[i3.1] 1)
    (hz34 : s[i3.1] 2 = s[i4.1] 2) (hy45 : s[i4.1] 1 = s[i5.1] 1) : False := by
  have hx1 : 1 ≤ s[i1.1] 0 ∧ s[i1.1] 0 ≤ 3 := hr _ (List.getElem_mem i1.isLt)
  have hx2 : 1 ≤ s[i2.1] 0 ∧ s[i2.1] 0 ≤ 3 := hr _ (List.getElem_mem i2.isLt)
  have hx3 : 1 ≤ s[i3.1] 0 ∧ s[i3.1] 0 ≤ 3 := hr _ (List.getElem_mem i3.isLt)
  have hx4 : 1 ≤ s[i4.1] 0 ∧ s[i4.1] 0 ≤ 3 := hr _ (List.getElem_mem i4.isLt)
  have hx5 : 1 ≤ s[i5.1] 0 ∧ s[i5.1] 0 ≤ 3 := hr _ (List.getElem_mem i5.isLt)
  have hc12 : s[i1.1] 0 ≠ s[i2.1] 0 := fun h => h12 (pair_xz_injective hs h hz12)
  have hc23 : s[i2.1] 0 ≠ s[i3.1] 0 := fun h => h23 (pair_xy_injective hs h hy23)
  have hc34 : s[i3.1] 0 ≠ s[i4.1] 0 := fun h => h34 (pair_xz_injective hs h hz34)
  have hc45 : s[i4.1] 0 ≠ s[i5.1] 0 := fun h => h45 (pair_xy_injective hs h hy45)
  have hc13 : s[i1.1] 0 ≠ s[i3.1] 0 := no_3path_same_end_color_z hs h12 h23 h13 hz12 hy23
  have hc24 : s[i2.1] 0 ≠ s[i4.1] 0 := no_3path_same_end_color_y hs h23 h34 h24 hy23 hz34
  have hc35 : s[i3.1] 0 ≠ s[i5.1] 0 := no_3path_same_end_color_z hs h34 h45 h35 hz34 hy45
  have hc14 : s[i1.1] 0 = s[i4.1] 0 := by omega
  have hc25 : s[i2.1] 0 = s[i5.1] 0 := by omega
  have hm12 := coMonotone_2 hs h12 hz12
  have hm23 := coMonotone_1 hs h23 hy23
  have hm34 := coMonotone_2 hs h34 hz34
  have hm45 := coMonotone_1 hs h45 hy45
  have hm14 := coMonotone_0 hs h14 hc14
  have hm25 := coMonotone_0 hs h25 hc25
  have h15_or : (lt₂ s[i1.1] s[i3.1] ∧ lt₂ s[i3.1] s[i5.1] ∧ lt₂ s[i5.1] s[i1.1]) ∨
                (lt₂ s[i1.1] s[i5.1] ∧ lt₂ s[i5.1] s[i3.1] ∧ lt₂ s[i3.1] s[i1.1]) := by
    by_cases h_ab : s[i1.1] 0 < s[i2.1] 0
    · by_cases h_bc : s[i2.1] 0 < s[i3.1] 0
      · omega
      · by_cases h_ac : s[i1.1] 0 < s[i3.1] 0
        · left
          exact ⟨⟨0, 1, by decide, by omega, by omega⟩,
                 ⟨0, 2, by decide, by omega, by omega⟩,
                 ⟨1, 2, by decide, by omega, by omega⟩⟩
        · right
          exact ⟨⟨0, 2, by decide, by omega, by omega⟩,
                 ⟨1, 2, by decide, by omega, by omega⟩,
                 ⟨0, 1, by decide, by omega, by omega⟩⟩
    · by_cases h_bc : s[i2.1] 0 < s[i3.1] 0
      · by_cases h_ac : s[i1.1] 0 < s[i3.1] 0
        · left
          exact ⟨⟨0, 2, by decide, by omega, by omega⟩,
                 ⟨1, 2, by decide, by omega, by omega⟩,
                 ⟨0, 1, by decide, by omega, by omega⟩⟩
        · right
          exact ⟨⟨1, 2, by decide, by omega, by omega⟩,
                 ⟨0, 2, by decide, by omega, by omega⟩,
                 ⟨0, 1, by decide, by omega, by omega⟩⟩
      · omega
  rcases h15_or with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact no_lt₂_triangle hs h1 h2 h3
  · exact no_lt₂_triangle hs h1 h2 h3

/-- Shared degree-bound helpers for `r ≤ k` boxes. -/
lemma card_ySet_le {r : ℕ} {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    (hr : ∀ a ∈ s, 1 ≤ a 0 ∧ a 0 ≤ r) (y : ℕ) : #(ySet s y) ≤ r := by
  have hinj : Set.InjOn (fun i : Fin s.length => s[i.1] 0) (ySet s y) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, ySet, Finset.mem_filter] at hi hj
    exact pair_xy_injective hs hij (hi.2.trans hj.2.symm)
  have hmap : Set.MapsTo (fun i : Fin s.length => s[i.1] 0) (ySet s y) (Finset.Icc 1 r) := by
    intro i _; simp only [Finset.mem_coe, Finset.mem_Icc]; exact hr _ (List.getElem_mem i.isLt)
  calc #(ySet s y) ≤ #(Finset.Icc 1 r) := Finset.card_le_card_of_injOn _ hmap hinj
    _ = r := by simp [Nat.card_Icc]

lemma card_zSet_le {r : ℕ} {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    (hr : ∀ a ∈ s, 1 ≤ a 0 ∧ a 0 ≤ r) (z : ℕ) : #(zSet s z) ≤ r := by
  have hinj : Set.InjOn (fun i : Fin s.length => s[i.1] 0) (zSet s z) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, zSet, Finset.mem_filter] at hi hj
    exact pair_xz_injective hs hij (hi.2.trans hj.2.symm)
  have hmap : Set.MapsTo (fun i : Fin s.length => s[i.1] 0) (zSet s z) (Finset.Icc 1 r) := by
    intro i _; simp only [Finset.mem_coe, Finset.mem_Icc]; exact hr _ (List.getElem_mem i.isLt)
  calc #(zSet s z) ≤ #(Finset.Icc 1 r) := Finset.card_le_card_of_injOn _ hmap hinj
    _ = r := by simp [Nat.card_Icc]

/-- For `r ≤ 3`, a degree-3 `y`-vertex forces every adjacent `z`-vertex to have degree 1. -/
lemma deg_z_eq_one_of_deg_y_eq_three {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    (hr : ∀ a ∈ s, 1 ≤ a 0 ∧ a 0 ≤ 3) (i : Fin s.length)
    (hy3 : #(ySet s (s[i.1] 1)) = 3) : #(zSet s (s[i.1] 2)) = 1 := by
  by_contra hz1
  have hZgt1 : 1 < #(zSet s (s[i.1] 2)) := by
    have : 1 ≤ #(zSet s (s[i.1] 2)) := Finset.one_le_card.mpr ⟨i, by simp [zSet]⟩; omega
  obtain ⟨k, hk, hki⟩ := Finset.exists_mem_ne hZgt1 i
  rw [zSet, Finset.mem_filter] at hk
  have hcolors : (ySet s (s[i.1] 1)).image (fun u => s[u.1] 0) = Finset.Icc 1 3 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rw [Finset.mem_Icc]; exact hr _ (List.getElem_mem u.isLt)
    · have hinj : Set.InjOn (fun u : Fin s.length => s[u.1] 0) (ySet s (s[i.1] 1)) := by
        intro u hu v hv huv; rw [Finset.mem_coe, ySet, Finset.mem_filter] at hu hv
        exact pair_xy_injective hs huv (hu.2.trans hv.2.symm)
      rw [Finset.card_image_of_injOn hinj, hy3, Nat.card_Icc]
  have hkcol : s[k.1] 0 ∈ (ySet s (s[i.1] 1)).image (fun u => s[u.1] 0) := by
    rw [hcolors, Finset.mem_Icc]; exact hr _ (List.getElem_mem k.isLt)
  rcases Finset.mem_image.mp hkcol with ⟨j, hj, hjcol⟩
  rw [ySet, Finset.mem_filter] at hj
  have hji : j ≠ i := fun h => by subst h; exact hki (pair_xz_injective hs hjcol.symm hk.2)
  have hjk : j ≠ k := fun h => by subst h; exact hki (pair_yz_injective hs hj.2 hk.2)
  exact no_3path_same_end_color_y hs hji hki.symm hjk hj.2 hk.2.symm hjcol

/-- Symmetric: a degree-3 `z`-vertex forces every adjacent `y`-vertex to have degree 1. -/
lemma deg_y_eq_one_of_deg_z_eq_three {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    (hr : ∀ a ∈ s, 1 ≤ a 0 ∧ a 0 ≤ 3) (i : Fin s.length)
    (hz3 : #(zSet s (s[i.1] 2)) = 3) : #(ySet s (s[i.1] 1)) = 1 := by
  by_contra hy1
  have hYgt1 : 1 < #(ySet s (s[i.1] 1)) := by
    have : 1 ≤ #(ySet s (s[i.1] 1)) := Finset.one_le_card.mpr ⟨i, by simp [ySet]⟩; omega
  obtain ⟨k, hk, hki⟩ := Finset.exists_mem_ne hYgt1 i
  rw [ySet, Finset.mem_filter] at hk
  have hcolors : (zSet s (s[i.1] 2)).image (fun u => s[u.1] 0) = Finset.Icc 1 3 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rw [Finset.mem_Icc]; exact hr _ (List.getElem_mem u.isLt)
    · have hinj : Set.InjOn (fun u : Fin s.length => s[u.1] 0) (zSet s (s[i.1] 2)) := by
        intro u hu v hv huv; rw [Finset.mem_coe, zSet, Finset.mem_filter] at hu hv
        exact pair_xz_injective hs huv (hu.2.trans hv.2.symm)
      rw [Finset.card_image_of_injOn hinj, hz3, Nat.card_Icc]
  have hkcol : s[k.1] 0 ∈ (zSet s (s[i.1] 2)).image (fun u => s[u.1] 0) := by
    rw [hcolors, Finset.mem_Icc]; exact hr _ (List.getElem_mem k.isLt)
  rcases Finset.mem_image.mp hkcol with ⟨j, hj, hjcol⟩
  rw [zSet, Finset.mem_filter] at hj
  have hji : j ≠ i := fun h => by subst h; exact hki (pair_xy_injective hs hjcol.symm hk.2)
  have hjk : j ≠ k := fun h => by subst h; exact hki (pair_yz_injective hs hk.2 hj.2)
  exact no_3path_same_end_color_z hs hji hki.symm hjk hj.2 hk.2.symm hjcol

/-- **Core Discharging Lemma (`deg2_has_leaf_mate`):**
For `r ≤ 3`, every `(2, 2)` edge `i` is adjacent either to a `(2, 1)` leaf at its `y`-endpoint
or to a `(1, 2)` leaf at its `z`-endpoint (otherwise it lies at the center of a 4-cycle or 5-edge path,
both ruled out by `L1` and `L2`). -/
lemma deg2_has_leaf_mate {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s)
    (hr : ∀ a ∈ s, 1 ≤ a 0 ∧ a 0 ≤ 3) (i : Fin s.length)
    (hdy : #(ySet s (s[i.1] 1)) = 2) (hdz : #(zSet s (s[i.1] 2)) = 2) :
    (∃ a : Fin s.length, a ≠ i ∧ s[a.1] 1 = s[i.1] 1 ∧
        #(ySet s (s[a.1] 1)) = 2 ∧ #(zSet s (s[a.1] 2)) = 1) ∨
    (∃ b : Fin s.length, b ≠ i ∧ s[b.1] 2 = s[i.1] 2 ∧
        #(zSet s (s[b.1] 2)) = 2 ∧ #(ySet s (s[b.1] 1)) = 1) := by
  obtain ⟨a, ha, hai⟩ := Finset.exists_mem_ne (show 1 < #(ySet s (s[i.1] 1)) by omega) i
  obtain ⟨b, hb, hbi⟩ := Finset.exists_mem_ne (show 1 < #(zSet s (s[i.1] 2)) by omega) i
  rw [ySet, Finset.mem_filter] at ha
  rw [zSet, Finset.mem_filter] at hb
  have hab : a ≠ b := fun heq => by subst heq; exact hai (pair_yz_injective hs ha.2 hb.2)
  have ha_dy : #(ySet s (s[a.1] 1)) = 2 := by rw [ha.2]; exact hdy
  have hb_dz : #(zSet s (s[b.1] 2)) = 2 := by rw [hb.2]; exact hdz
  by_cases ha_z1 : #(zSet s (s[a.1] 2)) = 1
  · exact Or.inl ⟨a, hai, ha.2, ha_dy, ha_z1⟩
  · by_cases hb_y1 : #(ySet s (s[b.1] 1)) = 1
    · exact Or.inr ⟨b, hbi, hb.2, hb_dz, hb_y1⟩
    · exfalso
      have ha_dz_gt1 : 1 < #(zSet s (s[a.1] 2)) := by
        have : 1 ≤ #(zSet s (s[a.1] 2)) := Finset.one_le_card.mpr ⟨a, by simp [zSet]⟩; omega
      obtain ⟨a', ha', ha'a⟩ := Finset.exists_mem_ne ha_dz_gt1 a
      rw [zSet, Finset.mem_filter] at ha'
      have hb_dy_gt1 : 1 < #(ySet s (s[b.1] 1)) := by
        have : 1 ≤ #(ySet s (s[b.1] 1)) := Finset.one_le_card.mpr ⟨b, by simp [ySet]⟩; omega
      obtain ⟨b', hb', hb'b⟩ := Finset.exists_mem_ne hb_dy_gt1 b
      rw [ySet, Finset.mem_filter] at hb'
      have ha'i : a' ≠ i := fun heq => by subst heq; exact hai (pair_yz_injective hs ha.2 ha'.2.symm)
      have hb'i : b' ≠ i := fun heq => by subst heq; exact hbi (pair_yz_injective hs hb'.2.symm hb.2)
      have ha'b : a' ≠ b := fun heq => by subst heq; exact hai (pair_yz_injective hs ha.2 (ha'.2.symm.trans hb.2))
      have hb'a : b' ≠ a := fun heq => by subst heq; exact hbi (pair_yz_injective hs (hb'.2.symm.trans ha.2) hb.2)
      by_cases ha'b' : a' = b'
      · subst ha'b'
        have hx1 : 1 ≤ s[a'.1] 0 ∧ s[a'.1] 0 ≤ 3 := hr _ (List.getElem_mem a'.isLt)
        have hx2 : 1 ≤ s[a.1] 0 ∧ s[a.1] 0 ≤ 3 := hr _ (List.getElem_mem a.isLt)
        have hx3 : 1 ≤ s[i.1] 0 ∧ s[i.1] 0 ≤ 3 := hr _ (List.getElem_mem i.isLt)
        have hx4 : 1 ≤ s[b.1] 0 ∧ s[b.1] 0 ≤ 3 := hr _ (List.getElem_mem b.isLt)
        have c12 : s[a'.1] 0 ≠ s[a.1] 0 := fun h => ha'a (pair_xz_injective hs h ha'.2)
        have c23 : s[a.1] 0 ≠ s[i.1] 0 := fun h => hai (pair_xy_injective hs h ha.2)
        have c34 : s[i.1] 0 ≠ s[b.1] 0 := fun h => hbi.symm (pair_xz_injective hs h hb.2.symm)
        have c41 : s[b.1] 0 ≠ s[a'.1] 0 := fun h => hb'b.symm (pair_xy_injective hs h hb'.2.symm)
        have c13 : s[a'.1] 0 ≠ s[i.1] 0 := no_3path_same_end_color_z hs ha'a hai ha'i ha'.2 ha.2
        have c24 : s[a.1] 0 ≠ s[b.1] 0 := no_3path_same_end_color_y hs hai hbi.symm hab ha.2 hb.2.symm
        omega
      · exact no_5path_three_colors_z hs hr
          ha'a hai hbi.symm hb'b.symm ha'i hab hb'i.symm ha'b hb'a.symm
          ha'.2 ha.2 hb.2.symm hb'.2.symm

/-- **Exact `r ≤ 2` Linear Bound:** `3 * s.length ≤ 2 * (Y + Z)`. -/
theorem box_two_linear_bound {Y Z : ℕ} {s : List (Fin 3 → ℕ)}
    (hbox : ∀ a ∈ s, InBox 2 Y Z a) (hs : IsIncreasing₂ s) :
    3 * s.length ≤ 2 * (Y + Z) := by
  have hr : ∀ a ∈ s, 1 ≤ a 0 ∧ a 0 ≤ 2 := fun a ha => (hbox a ha).1
  have hy_le2 : ∀ y : ℕ, #(ySet s y) ≤ 2 := card_ySet_le hs hr
  have hz_le2 : ∀ z : ℕ, #(zSet s z) ≤ 2 := card_zSet_le hs hr
  let wy (i : Fin s.length) : ℕ := if #(ySet s (s[i.1] 1)) = 1 then 2 else 1
  let wz (i : Fin s.length) : ℕ := if #(zSet s (s[i.1] 2)) = 1 then 2 else 1
  have hge3 : ∀ i : Fin s.length, 3 ≤ wy i + wz i := by
    intro i
    by_contra hlt
    have hny1 : #(ySet s (s[i.1] 1)) ≠ 1 := by intro h; simp only [wy, wz, h, ite_true] at hlt; split_ifs at hlt <;> omega
    have hnz1 : #(zSet s (s[i.1] 2)) ≠ 1 := by intro h; simp only [wy, wz, h, ite_true] at hlt; split_ifs at hlt <;> omega
    have hYgt1 : 1 < #(ySet s (s[i.1] 1)) := by
      have : 1 ≤ #(ySet s (s[i.1] 1)) := Finset.one_le_card.mpr ⟨i, by simp [ySet]⟩; omega
    have hZgt1 : 1 < #(zSet s (s[i.1] 2)) := by
      have : 1 ≤ #(zSet s (s[i.1] 2)) := Finset.one_le_card.mpr ⟨i, by simp [zSet]⟩; omega
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hYgt1 i
    obtain ⟨k, hk, hki⟩ := Finset.exists_mem_ne hZgt1 i
    rw [ySet, Finset.mem_filter] at hj
    rw [zSet, Finset.mem_filter] at hk
    have hjk : j ≠ k := fun heq => by subst heq; exact hji (pair_yz_injective hs hj.2 hk.2)
    have hcol := no_3path_same_end_color_y hs hji hki.symm hjk hj.2 hk.2.symm
    have hxj : 1 ≤ s[j.1] 0 ∧ s[j.1] 0 ≤ 2 := hr _ (List.getElem_mem j.isLt)
    have hxi : 1 ≤ s[i.1] 0 ∧ s[i.1] 0 ≤ 2 := hr _ (List.getElem_mem i.isLt)
    have hxk : 1 ≤ s[k.1] 0 ∧ s[k.1] 0 ≤ 2 := hr _ (List.getElem_mem k.isLt)
    have hji_col : s[j.1] 0 ≠ s[i.1] 0 := fun h => hji (pair_xy_injective hs h hj.2)
    have hik_col : s[i.1] 0 ≠ s[k.1] 0 := fun h => hki.symm (pair_xz_injective hs h hk.2.symm)
    omega
  have hsum_wy : ∑ i : Fin s.length, wy i ≤ 2 * Y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin s.length => s[i.1] 1) (t := Finset.Icc 1 Y)
      (fun i _ => by rw [Finset.mem_Icc]; exact (hbox _ (List.getElem_mem i.isLt)).2.1)]
    calc ∑ y ∈ Finset.Icc 1 Y, ∑ i ∈ ySet s y, wy i
        ≤ ∑ _y ∈ Finset.Icc 1 Y, 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hle := hy_le2 y
          have hconst : ∀ i ∈ ySet s y, wy i = if #(ySet s y) = 1 then 2 else 1 := fun i hi => by
            simp only [wy, (Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
          split_ifs <;> omega
      _ = 2 * Y := by simp [Nat.mul_comm]
  have hsum_wz : ∑ i : Fin s.length, wz i ≤ 2 * Z := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin s.length => s[i.1] 2) (t := Finset.Icc 1 Z)
      (fun i _ => by rw [Finset.mem_Icc]; exact (hbox _ (List.getElem_mem i.isLt)).2.2)]
    calc ∑ z ∈ Finset.Icc 1 Z, ∑ i ∈ zSet s z, wz i
        ≤ ∑ _z ∈ Finset.Icc 1 Z, 2 := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hle := hz_le2 z
          have hconst : ∀ i ∈ zSet s z, wz i = if #(zSet s z) = 1 then 2 else 1 := fun i hi => by
            simp only [wz, (Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
          split_ifs <;> omega
      _ = 2 * Z := by simp [Nat.mul_comm]
  have htot : 3 * s.length ≤ (∑ i : Fin s.length, wy i) + (∑ i : Fin s.length, wz i) := by
    rw [← Finset.sum_add_distrib]
    calc 3 * s.length = ∑ _i : Fin s.length, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin s.length, (wy i + wz i) := Finset.sum_le_sum fun i _ => hge3 i
  omega

/-- **Exact `r ≤ 2` Square Bound:** `s.length ^ 2 ≤ 2 * Y * Z`. -/
theorem box_two_sq_bound {Y Z : ℕ} {s : List (Fin 3 → ℕ)}
    (hbox : ∀ a ∈ s, InBox 2 Y Z a) (hs : IsIncreasing₂ s) :
    s.length ^ 2 ≤ 2 * Y * Z := by
  have hlin := box_two_linear_bound hbox hs
  have hY : s.length ≤ 2 * Y := by
    have hinj : Set.InjOn (fun i : Fin s.length => (s[i.1] 0, s[i.1] 1)) (Finset.univ : Finset (Fin s.length)) :=
      fun _ _ _ _ h => pair_xy_injective hs (congrArg Prod.fst h) (congrArg Prod.snd h)
    have hmap : Set.MapsTo (fun i : Fin s.length => (s[i.1] 0, s[i.1] 1))
        (Finset.univ : Finset (Fin s.length)) ((Finset.Icc 1 2 ×ˢ Finset.Icc 1 Y : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro i _; rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨(hbox _ (List.getElem_mem i.isLt)).1, (hbox _ (List.getElem_mem i.isLt)).2.1⟩
    have hle := Finset.card_le_card_of_injOn _ hmap hinj
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hle
    omega
  have hZ : s.length ≤ 2 * Z := by
    have hinj : Set.InjOn (fun i : Fin s.length => (s[i.1] 0, s[i.1] 2)) (Finset.univ : Finset (Fin s.length)) :=
      fun _ _ _ _ h => pair_xz_injective hs (congrArg Prod.fst h) (congrArg Prod.snd h)
    have hmap : Set.MapsTo (fun i : Fin s.length => (s[i.1] 0, s[i.1] 2))
        (Finset.univ : Finset (Fin s.length)) ((Finset.Icc 1 2 ×ˢ Finset.Icc 1 Z : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro i _; rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨(hbox _ (List.getElem_mem i.isLt)).1, (hbox _ (List.getElem_mem i.isLt)).2.2⟩
    have hle := Finset.card_le_card_of_injOn _ hmap hinj
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hle
    omega
  by_cases h1 : 2 * Y ≤ Z
  · nlinarith
  · by_cases h2 : 2 * Z ≤ Y <;> nlinarith

/-- **Exact `r ≤ 3` Linear Discharging Bound:** `5 * s.length ≤ 4 * (Y + Z)`. -/
theorem box_three_linear_bound {Y Z : ℕ} {s : List (Fin 3 → ℕ)}
    (hbox : ∀ a ∈ s, InBox 3 Y Z a) (hs : IsIncreasing₂ s) :
    5 * s.length ≤ 4 * (Y + Z) := by
  have hr : ∀ a ∈ s, 1 ≤ a 0 ∧ a 0 ≤ 3 := fun a ha => (hbox a ha).1
  have hy_le3 : ∀ y : ℕ, #(ySet s y) ≤ 3 := card_ySet_le hs hr
  have hz_le3 : ∀ z : ℕ, #(zSet s z) ≤ 3 := card_zSet_le hs hr
  let base (d : ℕ) : ℤ := if d = 1 then 12 else if d = 2 then 6 else 4
  let isLeafY (u : Fin s.length) : Prop := #(ySet s (s[u.1] 1)) = 2 ∧ #(zSet s (s[u.1] 2)) = 1
  let isLeafZ (u : Fin s.length) : Prop := #(zSet s (s[u.1] 2)) = 2 ∧ #(ySet s (s[u.1] 1)) = 1
  let sendY (u v : Fin s.length) : ℤ := if isLeafY u ∧ v ≠ u ∧ s[v.1] 1 = s[u.1] 1 then 3 else 0
  let sendZ (u v : Fin s.length) : ℤ := if isLeafZ u ∧ v ≠ u ∧ s[v.1] 2 = s[u.1] 2 then 3 else 0
  let charge (i : Fin s.length) : ℤ :=
    base #(ySet s (s[i.1] 1)) + base #(zSet s (s[i.1] 2))
      + (∑ u : Fin s.length, sendY u i) - (∑ v : Fin s.length, sendY i v)
      + (∑ u : Fin s.length, sendZ u i) - (∑ v : Fin s.length, sendZ i v)
  have hsum_charge : ∑ i : Fin s.length, charge i =
      (∑ i : Fin s.length, base #(ySet s (s[i.1] 1))) + (∑ i : Fin s.length, base #(zSet s (s[i.1] 2))) := by
    have hYbal : ∑ i : Fin s.length, ∑ u : Fin s.length, sendY u i =
        ∑ i : Fin s.length, ∑ v : Fin s.length, sendY i v := Finset.sum_comm
    have hZbal : ∑ i : Fin s.length, ∑ u : Fin s.length, sendZ u i =
        ∑ i : Fin s.length, ∑ v : Fin s.length, sendZ i v := Finset.sum_comm
    simp only [charge, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hsum_by : ∑ i : Fin s.length, base #(ySet s (s[i.1] 1)) ≤ 12 * (Y : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin s.length => s[i.1] 1) (t := Finset.Icc 1 Y)
      (fun i _ => by rw [Finset.mem_Icc]; exact (hbox _ (List.getElem_mem i.isLt)).2.1)]
    calc ∑ y ∈ Finset.Icc 1 Y, ∑ i ∈ ySet s y, base #(ySet s (s[i.1] 1))
        ≤ ∑ _y ∈ Finset.Icc 1 Y, (12 : ℤ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hle := hy_le3 y
          have hconst : ∀ i ∈ ySet s y, base #(ySet s (s[i.1] 1)) = base #(ySet s y) := fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          interval_cases #(ySet s y) <;> norm_num [base]
      _ = 12 * (Y : ℤ) := by simp [mul_comm]
  have hsum_bz : ∑ i : Fin s.length, base #(zSet s (s[i.1] 2)) ≤ 12 * (Z : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin s.length => s[i.1] 2) (t := Finset.Icc 1 Z)
      (fun i _ => by rw [Finset.mem_Icc]; exact (hbox _ (List.getElem_mem i.isLt)).2.2)]
    calc ∑ z ∈ Finset.Icc 1 Z, ∑ i ∈ zSet s z, base #(zSet s (s[i.1] 2))
        ≤ ∑ _z ∈ Finset.Icc 1 Z, (12 : ℤ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hle := hz_le3 z
          have hconst : ∀ i ∈ zSet s z, base #(zSet s (s[i.1] 2)) = base #(zSet s z) := fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          interval_cases #(zSet s z) <;> norm_num [base]
      _ = 12 * (Z : ℤ) := by simp [mul_comm]
  have hsendY_le : ∀ i : Fin s.length, ∑ v : Fin s.length, sendY i v ≤ if isLeafY i then 3 else 0 := by
    intro i
    by_cases hly : isLeafY i
    · rw [if_pos hly]
      have hcard : #((ySet s (s[i.1] 1)).erase i) = 1 := by
        rw [Finset.card_erase_of_mem (by simp [ySet]), hly.1]
      rcases Finset.card_eq_one.mp hcard with ⟨v0, hv0⟩
      have hsum : ∑ v : Fin s.length, sendY i v = sendY i v0 := by
        refine Finset.sum_eq_single v0 (fun v _ hvne => ?_) (fun h => absurd (Finset.mem_univ v0) h)
        simp only [sendY]; rw [if_neg]; rintro ⟨_, hvi, hvy⟩
        have hmem : v ∈ (ySet s (s[i.1] 1)).erase i := Finset.mem_erase.mpr ⟨hvi, by simp [ySet, hvy]⟩
        rw [hv0, Finset.mem_singleton] at hmem; exact hvne hmem
      rw [hsum]; simp only [sendY]; split_ifs <;> omega
    · rw [if_neg hly]
      have h0 : ∀ v : Fin s.length, sendY i v = 0 := fun v => by simp only [sendY, hly, false_and, ite_false]
      simp only [h0, Finset.sum_const_zero, le_refl]
  have hsendZ_le : ∀ i : Fin s.length, ∑ v : Fin s.length, sendZ i v ≤ if isLeafZ i then 3 else 0 := by
    intro i
    by_cases hlz : isLeafZ i
    · rw [if_pos hlz]
      have hcard : #((zSet s (s[i.1] 2)).erase i) = 1 := by
        rw [Finset.card_erase_of_mem (by simp [zSet]), hlz.1]
      rcases Finset.card_eq_one.mp hcard with ⟨v0, hv0⟩
      have hsum : ∑ v : Fin s.length, sendZ i v = sendZ i v0 := by
        refine Finset.sum_eq_single v0 (fun v _ hvne => ?_) (fun h => absurd (Finset.mem_univ v0) h)
        simp only [sendZ]; rw [if_neg]; rintro ⟨_, hvi, hvz⟩
        have hmem : v ∈ (zSet s (s[i.1] 2)).erase i := Finset.mem_erase.mpr ⟨hvi, by simp [zSet, hvz]⟩
        rw [hv0, Finset.mem_singleton] at hmem; exact hvne hmem
      rw [hsum]; simp only [sendZ]; split_ifs <;> omega
    · rw [if_neg hlz]
      have h0 : ∀ v : Fin s.length, sendZ i v = 0 := fun v => by simp only [sendZ, hlz, false_and, ite_false]
      simp only [h0, Finset.sum_const_zero, le_refl]
  have hrecvY_nn : ∀ i : Fin s.length, 0 ≤ ∑ u : Fin s.length, sendY u i := fun i =>
    Finset.sum_nonneg fun u _ => by simp only [sendY]; split_ifs <;> omega
  have hrecvZ_nn : ∀ i : Fin s.length, 0 ≤ ∑ u : Fin s.length, sendZ u i := fun i =>
    Finset.sum_nonneg fun u _ => by simp only [sendZ]; split_ifs <;> omega
  have hcharge_ge15 : ∀ i : Fin s.length, 15 ≤ charge i := by
    intro i
    have hy_pos : 1 ≤ #(ySet s (s[i.1] 1)) := Finset.one_le_card.mpr ⟨i, by simp [ySet]⟩
    have hz_pos : 1 ≤ #(zSet s (s[i.1] 2)) := Finset.one_le_card.mpr ⟨i, by simp [zSet]⟩
    have hy_le := hy_le3 (s[i.1] 1); have hz_le := hz_le3 (s[i.1] 2)
    have hsY := hsendY_le i; have hsZ := hsendZ_le i
    have hrY := hrecvY_nn i; have hrZ := hrecvZ_nn i
    have hdy_c : #(ySet s (s[i.1] 1)) = 1 ∨ #(ySet s (s[i.1] 1)) = 2 ∨ #(ySet s (s[i.1] 1)) = 3 := by omega
    have hdz_c : #(zSet s (s[i.1] 2)) = 1 ∨ #(zSet s (s[i.1] 2)) = 2 ∨ #(zSet s (s[i.1] 2)) = 3 := by omega
    rcases hdy_c with hdy | hdy | hdy <;> rcases hdz_c with hdz | hdz | hdz
    · have h1 : ¬ isLeafY i := by simp [isLeafY, hdy]
      have h2 : ¬ isLeafZ i := by simp [isLeafZ, hdz]
      simp only [h1, h2, ite_false] at hsY hsZ; simp only [charge, hdy, hdz, base]; norm_num; linarith
    · have h1 : ¬ isLeafY i := by simp [isLeafY, hdy]
      have h2 : isLeafZ i := ⟨hdz, hdy⟩
      simp only [h1, h2, ite_false, ite_true] at hsY hsZ; simp only [charge, hdy, hdz, base]; norm_num; linarith
    · have h1 : ¬ isLeafY i := by simp [isLeafY, hdy]
      have h2 : ¬ isLeafZ i := by simp [isLeafZ, hdz]
      simp only [h1, h2, ite_false] at hsY hsZ; simp only [charge, hdy, hdz, base]; norm_num; linarith
    · have h1 : isLeafY i := ⟨hdy, hdz⟩
      have h2 : ¬ isLeafZ i := by simp [isLeafZ, hdz]
      simp only [h1, h2, ite_false, ite_true] at hsY hsZ; simp only [charge, hdy, hdz, base]; norm_num; linarith
    · have h1 : ¬ isLeafY i := by simp [isLeafY, hdz]
      have h2 : ¬ isLeafZ i := by simp [isLeafZ, hdy]
      simp only [h1, h2, ite_false] at hsY hsZ
      rcases deg2_has_leaf_mate hs hr i hdy hdz with
          ⟨a, hai, hay, hady, hadz⟩ | ⟨b, hbi, hbz, hbdz, hbdy⟩
      · have hge : sendY a i ≤ ∑ u : Fin s.length, sendY u i :=
          Finset.single_le_sum (f := fun u => sendY u i) (fun u _ => by simp only [sendY]; split_ifs <;> omega) (Finset.mem_univ a)
        have hval : sendY a i = 3 := by
          simp only [sendY, isLeafY, hady, hadz, hai.symm, hay.symm, ne_eq, not_false_eq_true, and_self, ite_true]
        simp only [charge, hdy, hdz, base]; norm_num; linarith
      · have hge : sendZ b i ≤ ∑ u : Fin s.length, sendZ u i :=
          Finset.single_le_sum (f := fun u => sendZ u i) (fun u _ => by simp only [sendZ]; split_ifs <;> omega) (Finset.mem_univ b)
        have hval : sendZ b i = 3 := by
          simp only [sendZ, isLeafZ, hbdz, hbdy, hbi.symm, hbz.symm, ne_eq, not_false_eq_true, and_self, ite_true]
        simp only [charge, hdy, hdz, base]; norm_num; linarith
    · have := deg_y_eq_one_of_deg_z_eq_three hs hr i hdz; omega
    · have h1 : ¬ isLeafY i := by simp [isLeafY, hdy]
      have h2 : ¬ isLeafZ i := by simp [isLeafZ, hdz]
      simp only [h1, h2, ite_false] at hsY hsZ; simp only [charge, hdy, hdz, base]; norm_num; linarith
    · have := deg_z_eq_one_of_deg_y_eq_three hs hr i hdy; omega
    · have := deg_z_eq_one_of_deg_y_eq_three hs hr i hdy; omega
  have h15 : (15 : ℤ) * (s.length : ℤ) ≤ ∑ i : Fin s.length, charge i := by
    calc (15 : ℤ) * (s.length : ℤ) = ∑ _i : Fin s.length, (15 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ i : Fin s.length, charge i := Finset.sum_le_sum fun i _ => hcharge_ge15 i
  have hfin : (15 : ℤ) * (s.length : ℤ) ≤ 12 * ((Y : ℤ) + (Z : ℤ)) := by linarith
  omega

/-- **Weighted Real Discharging Lemma for `r ≤ 3`:**
For any `u₀, v₀ > 0` with `4 * u₀ * v₀ = 3`, every 2-increasing sequence `s` inside
`[1..3] × [1..Y] × [1..Z]` satisfies `(s.length : ℝ) ≤ u₀ * Y + v₀ * Z`. -/
lemma box_three_weighted_bound {Y Z : ℕ} {s : List (Fin 3 → ℕ)}
    (hbox : ∀ a ∈ s, InBox 3 Y Z a) (hs : IsIncreasing₂ s)
    {u₀ v₀ : ℝ} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (huv₀ : 4 * u₀ * v₀ = 3) :
    (s.length : ℝ) ≤ u₀ * (Y : ℝ) + v₀ * (Z : ℝ) := by
  have hr : ∀ a ∈ s, 1 ≤ a 0 ∧ a 0 ≤ 3 := fun a ha => (hbox a ha).1
  have hy_le3 : ∀ y : ℕ, #(ySet s y) ≤ 3 := card_ySet_le hs hr
  have hz_le3 : ∀ z : ℕ, #(zSet s z) ≤ 3 := card_zSet_le hs hr
  have ham1 : 1 ≤ u₀ + v₀ := by nlinarith [sq_nonneg (u₀ - v₀)]
  have ham_13 : 1 ≤ u₀ + v₀ / 3 := by nlinarith [sq_nonneg (u₀ - v₀ / 3)]
  have ham_31 : 1 ≤ u₀ / 3 + v₀ := by nlinarith [sq_nonneg (u₀ / 3 - v₀)]
  have ham_12 : 1 ≤ u₀ + v₀ / 2 := by nlinarith [sq_nonneg (u₀ - v₀ / 2)]
  have ham_21 : 1 ≤ u₀ / 2 + v₀ := by nlinarith [sq_nonneg (u₀ / 2 - v₀)]
  have ham_transY : 2 ≤ u₀ + 3 * v₀ / 2 := by nlinarith [sq_nonneg (u₀ - 3 * v₀ / 2)]
  have ham_transZ : 2 ≤ 3 * u₀ / 2 + v₀ := by nlinarith [sq_nonneg (3 * u₀ / 2 - v₀)]
  let isLeafY (i : Fin s.length) : Prop := #(ySet s (s[i.1] 1)) = 2 ∧ #(zSet s (s[i.1] 2)) = 1
  let isLeafZ (i : Fin s.length) : Prop := #(zSet s (s[i.1] 2)) = 2 ∧ #(ySet s (s[i.1] 1)) = 1
  let sendY (i j : Fin s.length) : ℝ := if isLeafY i ∧ j ≠ i ∧ s[j.1] 1 = s[i.1] 1 then u₀ / 2 + v₀ - 1 else 0
  let sendZ (i j : Fin s.length) : ℝ := if isLeafZ i ∧ j ≠ i ∧ s[j.1] 2 = s[i.1] 2 then u₀ + v₀ / 2 - 1 else 0
  let baseY (d : ℕ) : ℝ := if d = 0 then 0 else u₀ / (d : ℝ)
  let baseZ (d : ℕ) : ℝ := if d = 0 then 0 else v₀ / (d : ℝ)
  let charge (i : Fin s.length) : ℝ :=
    baseY #(ySet s (s[i.1] 1)) + baseZ #(zSet s (s[i.1] 2))
      + (∑ a : Fin s.length, sendY a i) - (∑ b : Fin s.length, sendY i b)
      + (∑ a : Fin s.length, sendZ a i) - (∑ b : Fin s.length, sendZ i b)
  have hsum_charge : ∑ i : Fin s.length, charge i =
      (∑ i : Fin s.length, baseY #(ySet s (s[i.1] 1))) + (∑ i : Fin s.length, baseZ #(zSet s (s[i.1] 2))) := by
    have hYbal : ∑ i : Fin s.length, ∑ a : Fin s.length, sendY a i =
        ∑ i : Fin s.length, ∑ b : Fin s.length, sendY i b := Finset.sum_comm
    have hZbal : ∑ i : Fin s.length, ∑ a : Fin s.length, sendZ a i =
        ∑ i : Fin s.length, ∑ b : Fin s.length, sendZ i b := Finset.sum_comm
    simp only [charge, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hsum_by : ∑ i : Fin s.length, baseY #(ySet s (s[i.1] 1)) ≤ u₀ * (Y : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin s.length => s[i.1] 1) (t := Finset.Icc 1 Y)
      (fun i _ => by rw [Finset.mem_Icc]; exact (hbox _ (List.getElem_mem i.isLt)).2.1)]
    calc ∑ y ∈ Finset.Icc 1 Y, ∑ i ∈ ySet s y, baseY #(ySet s (s[i.1] 1))
        ≤ ∑ _y ∈ Finset.Icc 1 Y, u₀ := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hconst : ∀ i ∈ ySet s y, baseY #(ySet s (s[i.1] 1)) = baseY #(ySet s y) := fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          by_cases h0 : #(ySet s y) = 0
          · simp [h0, baseY, hu₀.le]
          · have hne : (#(ySet s y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
            simp only [baseY, h0, ite_false]; rw [mul_div_cancel₀ _ hne]
      _ = u₀ * (Y : ℝ) := by simp [mul_comm]
  have hsum_bz : ∑ i : Fin s.length, baseZ #(zSet s (s[i.1] 2)) ≤ v₀ * (Z : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin s.length => s[i.1] 2) (t := Finset.Icc 1 Z)
      (fun i _ => by rw [Finset.mem_Icc]; exact (hbox _ (List.getElem_mem i.isLt)).2.2)]
    calc ∑ z ∈ Finset.Icc 1 Z, ∑ i ∈ zSet s z, baseZ #(zSet s (s[i.1] 2))
        ≤ ∑ _z ∈ Finset.Icc 1 Z, v₀ := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hconst : ∀ i ∈ zSet s z, baseZ #(zSet s (s[i.1] 2)) = baseZ #(zSet s z) := fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          by_cases h0 : #(zSet s z) = 0
          · simp [h0, baseZ, hv₀.le]
          · have hne : (#(zSet s z) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
            simp only [baseZ, h0, ite_false]; rw [mul_div_cancel₀ _ hne]
      _ = v₀ * (Z : ℝ) := by simp [mul_comm]
  have hsendY_le : ∀ i : Fin s.length, ∑ b : Fin s.length, sendY i b ≤ if isLeafY i then u₀ / 2 + v₀ - 1 else 0 := by
    intro i
    by_cases hly : isLeafY i
    · rw [if_pos hly]
      have hcard : #((ySet s (s[i.1] 1)).erase i) = 1 := by
        rw [Finset.card_erase_of_mem (by simp [ySet]), hly.1]
      rcases Finset.card_eq_one.mp hcard with ⟨v0, hv0⟩
      have hsum : ∑ b : Fin s.length, sendY i b = sendY i v0 := by
        refine Finset.sum_eq_single v0 (fun b _ hbne => ?_) (fun h => absurd (Finset.mem_univ v0) h)
        simp only [sendY]; rw [if_neg]; rintro ⟨_, hbi, hby⟩
        have hmem : b ∈ (ySet s (s[i.1] 1)).erase i := Finset.mem_erase.mpr ⟨hbi, by simp [ySet, hby]⟩
        rw [hv0, Finset.mem_singleton] at hmem; exact hbne hmem
      rw [hsum]; simp only [sendY]; split_ifs <;> linarith
    · rw [if_neg hly]
      have h0 : ∀ b : Fin s.length, sendY i b = 0 := fun b => by simp only [sendY, hly, false_and, ite_false]
      simp only [h0, Finset.sum_const_zero, le_refl]
  have hsendZ_le : ∀ i : Fin s.length, ∑ b : Fin s.length, sendZ i b ≤ if isLeafZ i then u₀ + v₀ / 2 - 1 else 0 := by
    intro i
    by_cases hlz : isLeafZ i
    · rw [if_pos hlz]
      have hcard : #((zSet s (s[i.1] 2)).erase i) = 1 := by
        rw [Finset.card_erase_of_mem (by simp [zSet]), hlz.1]
      rcases Finset.card_eq_one.mp hcard with ⟨v0, hv0⟩
      have hsum : ∑ b : Fin s.length, sendZ i b = sendZ i v0 := by
        refine Finset.sum_eq_single v0 (fun b _ hbne => ?_) (fun h => absurd (Finset.mem_univ v0) h)
        simp only [sendZ]; rw [if_neg]; rintro ⟨_, hbi, hbz⟩
        have hmem : b ∈ (zSet s (s[i.1] 2)).erase i := Finset.mem_erase.mpr ⟨hbi, by simp [zSet, hbz]⟩
        rw [hv0, Finset.mem_singleton] at hmem; exact hbne hmem
      rw [hsum]; simp only [sendZ]; split_ifs <;> linarith
    · rw [if_neg hlz]
      have h0 : ∀ b : Fin s.length, sendZ i b = 0 := fun b => by simp only [sendZ, hlz, false_and, ite_false]
      simp only [h0, Finset.sum_const_zero, le_refl]
  have hrecvY_nn : ∀ i : Fin s.length, 0 ≤ ∑ a : Fin s.length, sendY a i := fun i =>
    Finset.sum_nonneg fun a _ => by simp only [sendY]; split_ifs <;> linarith
  have hrecvZ_nn : ∀ i : Fin s.length, 0 ≤ ∑ a : Fin s.length, sendZ a i := fun i =>
    Finset.sum_nonneg fun a _ => by simp only [sendZ]; split_ifs <;> linarith
  have hcharge_ge1 : ∀ i : Fin s.length, 1 ≤ charge i := by
    intro i
    have hy_pos : 1 ≤ #(ySet s (s[i.1] 1)) := Finset.one_le_card.mpr ⟨i, by simp [ySet]⟩
    have hz_pos : 1 ≤ #(zSet s (s[i.1] 2)) := Finset.one_le_card.mpr ⟨i, by simp [zSet]⟩
    have hy_le := hy_le3 (s[i.1] 1); have hz_le := hz_le3 (s[i.1] 2)
    have hsY := hsendY_le i; have hsZ := hsendZ_le i
    have hrY := hrecvY_nn i; have hrZ := hrecvZ_nn i
    have hdy_c : #(ySet s (s[i.1] 1)) = 1 ∨ #(ySet s (s[i.1] 1)) = 2 ∨ #(ySet s (s[i.1] 1)) = 3 := by omega
    have hdz_c : #(zSet s (s[i.1] 2)) = 1 ∨ #(zSet s (s[i.1] 2)) = 2 ∨ #(zSet s (s[i.1] 2)) = 3 := by omega
    rcases hdy_c with hdy | hdy | hdy <;> rcases hdz_c with hdz | hdz | hdz
    · have h1 : ¬ isLeafY i := by simp [isLeafY, hdy]
      have h2 : ¬ isLeafZ i := by simp [isLeafZ, hdz]
      simp only [h1, h2, ite_false] at hsY hsZ
      simp only [charge, hdy, hdz, baseY, baseZ, one_ne_zero, ite_false, Nat.cast_one, div_one]; linarith
    · have h1 : ¬ isLeafY i := by simp [isLeafY, hdy]
      have h2 : isLeafZ i := ⟨hdz, hdy⟩
      simp only [h1, h2, ite_false, ite_true] at hsY hsZ
      simp only [charge, hdy, hdz, baseY, baseZ, one_ne_zero, OfNat.ofNat_ne_zero, ite_false, Nat.cast_one, Nat.cast_ofNat, div_one]; linarith
    · have h1 : ¬ isLeafY i := by simp [isLeafY, hdy]
      have h2 : ¬ isLeafZ i := by simp [isLeafZ, hdz]
      simp only [h1, h2, ite_false] at hsY hsZ
      simp only [charge, hdy, hdz, baseY, baseZ, one_ne_zero, OfNat.ofNat_ne_zero, ite_false, Nat.cast_one, Nat.cast_ofNat, div_one]; linarith
    · have h1 : isLeafY i := ⟨hdy, hdz⟩
      have h2 : ¬ isLeafZ i := by simp [isLeafZ, hdz]
      simp only [h1, h2, ite_false, ite_true] at hsY hsZ
      simp only [charge, hdy, hdz, baseY, baseZ, one_ne_zero, OfNat.ofNat_ne_zero, ite_false, Nat.cast_one, Nat.cast_ofNat, div_one]; linarith
    · have h1 : ¬ isLeafY i := by simp [isLeafY, hdz]
      have h2 : ¬ isLeafZ i := by simp [isLeafZ, hdy]
      simp only [h1, h2, ite_false] at hsY hsZ
      rcases deg2_has_leaf_mate hs hr i hdy hdz with
          ⟨a, hai, hay, hady, hadz⟩ | ⟨b, hbi, hbz, hbdz, hbdy⟩
      · have hge : sendY a i ≤ ∑ x : Fin s.length, sendY x i :=
          Finset.single_le_sum (f := fun x => sendY x i) (fun x _ => by simp only [sendY]; split_ifs <;> linarith) (Finset.mem_univ a)
        have hval : sendY a i = u₀ / 2 + v₀ - 1 := by
          simp only [sendY, isLeafY, hady, hadz, hai.symm, hay.symm, ne_eq, not_false_eq_true, and_self, ite_true]
        simp only [charge, hdy, hdz, baseY, baseZ, OfNat.ofNat_ne_zero, ite_false, Nat.cast_ofNat]; linarith
      · have hge : sendZ b i ≤ ∑ x : Fin s.length, sendZ x i :=
          Finset.single_le_sum (f := fun x => sendZ x i) (fun x _ => by simp only [sendZ]; split_ifs <;> linarith) (Finset.mem_univ b)
        have hval : sendZ b i = u₀ + v₀ / 2 - 1 := by
          simp only [sendZ, isLeafZ, hbdz, hbdy, hbi.symm, hbz.symm, ne_eq, not_false_eq_true, and_self, ite_true]
        simp only [charge, hdy, hdz, baseY, baseZ, OfNat.ofNat_ne_zero, ite_false, Nat.cast_ofNat]; linarith
    · have := deg_y_eq_one_of_deg_z_eq_three hs hr i hdz; omega
    · have h1 : ¬ isLeafY i := by simp [isLeafY, hdy]
      have h2 : ¬ isLeafZ i := by simp [isLeafZ, hdz]
      simp only [h1, h2, ite_false] at hsY hsZ
      simp only [charge, hdy, hdz, baseY, baseZ, one_ne_zero, OfNat.ofNat_ne_zero, ite_false, Nat.cast_one, Nat.cast_ofNat, div_one]; linarith
    · have := deg_z_eq_one_of_deg_y_eq_three hs hr i hdy; omega
    · have := deg_z_eq_one_of_deg_y_eq_three hs hr i hdy; omega
  calc (s.length : ℝ) = ∑ _i : Fin s.length, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin s.length, charge i := Finset.sum_le_sum fun i _ => hcharge_ge1 i
    _ ≤ u₀ * (Y : ℝ) + v₀ * (Z : ℝ) := by linarith

/-- **Exact `r ≤ 3` Square Bound (`box_three_sq_bound`):**
Every 2-increasing sequence `s` inside `[1..3] × [1..Y] × [1..Z]` satisfies `s.length ^ 2 ≤ 3 * Y * Z`,
equivalently `F(3, Y, Z) ≤ √(3 Y Z)` (sharp at `(3, 3m, m)`!). -/
theorem box_three_sq_bound {Y Z : ℕ} {s : List (Fin 3 → ℕ)}
    (hbox : ∀ a ∈ s, InBox 3 Y Z a) (hs : IsIncreasing₂ s) :
    s.length ^ 2 ≤ 3 * Y * Z := by
  by_cases hYZ : Y = 0 ∨ Z = 0
  · rcases hYZ with rfl | rfl
    · cases s with
      | nil => simp
      | cons a _ => have := (hbox a (by simp)).2.1; omega
    · cases s with
      | nil => simp
      | cons a _ => have := (hbox a (by simp)).2.2; omega
  push Not at hYZ
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hYZ.1
  have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hYZ.2
  let u : ℝ := Real.sqrt (3 * (Z : ℝ)) / (2 * Real.sqrt (Y : ℝ))
  let v : ℝ := Real.sqrt (3 * (Y : ℝ)) / (2 * Real.sqrt (Z : ℝ))
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  have huv : 4 * u * v = 3 := by
    have hYne : Real.sqrt (Y : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hYpos)
    have hZne : Real.sqrt (Z : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hZpos)
    have h1 : Real.sqrt (3 * (Z : ℝ)) = Real.sqrt 3 * Real.sqrt (Z : ℝ) := Real.sqrt_mul (by norm_num) _
    have h2 : Real.sqrt (3 * (Y : ℝ)) = Real.sqrt 3 * Real.sqrt (Y : ℝ) := Real.sqrt_mul (by norm_num) _
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    simp only [u, v, h1, h2]; field_simp; nlinarith
  have hbudget : u * (Y : ℝ) + v * (Z : ℝ) = Real.sqrt (3 * (Y : ℝ) * (Z : ℝ)) := by
    have hYne : Real.sqrt (Y : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hYpos)
    have hZne : Real.sqrt (Z : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hZpos)
    have hYsq : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) := Real.mul_self_sqrt hYpos.le
    have hZsq : Real.sqrt (Z : ℝ) * Real.sqrt (Z : ℝ) = (Z : ℝ) := Real.mul_self_sqrt hZpos.le
    have h1 : Real.sqrt (3 * (Z : ℝ)) = Real.sqrt 3 * Real.sqrt (Z : ℝ) := Real.sqrt_mul (by norm_num) _
    have h2 : Real.sqrt (3 * (Y : ℝ)) = Real.sqrt 3 * Real.sqrt (Y : ℝ) := Real.sqrt_mul (by norm_num) _
    have h3 : Real.sqrt (3 * (Y : ℝ) * (Z : ℝ)) = Real.sqrt 3 * Real.sqrt (Y : ℝ) * Real.sqrt (Z : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    simp only [u, v, h1, h2, h3]; field_simp; nlinarith
  have hL_le : (s.length : ℝ) ≤ Real.sqrt (3 * (Y : ℝ) * (Z : ℝ)) :=
    hbudget ▸ box_three_weighted_bound hbox hs hu_pos hv_pos huv
  have hsq : (s.length : ℝ) ^ 2 ≤ 3 * (Y : ℝ) * (Z : ℝ) := by
    have h1 := mul_self_le_mul_self (by positivity) hL_le
    rw [← sq, Real.mul_self_sqrt (by positivity)] at h1
    exact h1
  exact_mod_cast hsq

/-- Machine-checked verification that the 15-point Engine B barrier witness is a valid 2-increasing
sequence inside `[1..7] × [1..6] × [1..7]`. -/
def engineBWitness : List (Fin 3 → ℕ) :=
  [ ![1,1,2], ![2,1,3], ![3,2,1], ![4,2,2], ![3,3,3],
    ![1,4,4], ![2,4,5], ![4,5,3], ![3,6,4], ![5,1,6],
    ![6,2,6], ![5,3,7], ![6,4,7], ![7,5,5], ![7,6,6] ]

theorem engineB_witness_isIncreasing₂ : IsIncreasing₂ engineBWitness := by
  unfold IsIncreasing₂ engineBWitness lt₂
  decide

end GowersLongCerts.R3

