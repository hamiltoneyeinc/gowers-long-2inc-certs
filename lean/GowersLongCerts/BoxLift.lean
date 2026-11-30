import GowersLongCerts.Defs

/-!
# General Cyclic-Product Box Lift Lemma for `Arxiv.«1609.08688»`

Proves that any 2-increasing sequence `s` of length `L` inside `[1..r] × [1..q] × [1..t]`
lifts via a 3-fold cyclic mixed-radix product to a 2-increasing sequence of length `L ^ 3`
inside `[1..(r * q * t)]^3`, yielding `L ^ 3 ≤ maximalLength (r * q * t)`.
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace Lane2.Wave1

open Arxiv.«1609.08688»

/-- Mixed-radix 3-digit encoding into `[1 .. d0 * d1 * d2]` for `x0 ∈ [1..d0], x1 ∈ [1..d1], x2 ∈ [1..d2]`. -/
def encode3 (d1 d2 x0 x1 x2 : ℕ) : ℕ :=
  (x0 - 1) * (d1 * d2) + (x1 - 1) * d2 + x2

lemma encode3_mem_Icc {d0 d1 d2 x0 x1 x2 : ℕ}
    (hx0 : 1 ≤ x0 ∧ x0 ≤ d0) (hx1 : 1 ≤ x1 ∧ x1 ≤ d1) (hx2 : 1 ≤ x2 ∧ x2 ≤ d2) :
    encode3 d1 d2 x0 x1 x2 ∈ Set.Icc 1 (d0 * d1 * d2) := by
  unfold encode3
  constructor
  · omega
  · have h1 : (x0 - 1) * (d1 * d2) + (x1 - 1) * d2 + x2 ≤
        (d0 - 1) * (d1 * d2) + (d1 - 1) * d2 + d2 := by
      have a : (x0 - 1) * (d1 * d2) ≤ (d0 - 1) * (d1 * d2) := Nat.mul_le_mul_right _ (by omega)
      have b : (x1 - 1) * d2 ≤ (d1 - 1) * d2 := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : (d0 - 1) * (d1 * d2) + (d1 - 1) * d2 + d2 = d0 * d1 * d2 := by
      have hd0 : 1 ≤ d0 := by omega
      have hd1 : 1 ≤ d1 := by omega
      zify [hd0, hd1]
      ring
    omega

lemma encode3_lt_of_fst {d1 d2 x0 x1 x2 y0 y1 y2 : ℕ}
    (hx0 : 1 ≤ x0) (hx1 : 1 ≤ x1 ∧ x1 ≤ d1) (hx2 : 1 ≤ x2 ∧ x2 ≤ d2)
    (_hy1 : 1 ≤ y1) (hy2 : 1 ≤ y2) (hlt : x0 < y0) :
    encode3 d1 d2 x0 x1 x2 < encode3 d1 d2 y0 y1 y2 := by
  unfold encode3
  have hbound : (x1 - 1) * d2 + x2 ≤ d1 * d2 := by
    have b : (x1 - 1) * d2 ≤ (d1 - 1) * d2 := Nat.mul_le_mul_right _ (by omega)
    have eq1 : (d1 - 1) * d2 + d2 = d1 * d2 := by
      have hd1 : 1 ≤ d1 := by omega
      zify [hd1]; ring
    omega
  have hstep : (x0 - 1) * (d1 * d2) + d1 * d2 ≤ (y0 - 1) * (d1 * d2) := by
    have : x0 - 1 + 1 ≤ y0 - 1 := by omega
    calc (x0 - 1) * (d1 * d2) + d1 * d2
        = (x0 - 1 + 1) * (d1 * d2) := by ring
      _ ≤ (y0 - 1) * (d1 * d2) := Nat.mul_le_mul_right _ this
  omega

lemma encode3_lt_of_snd {d1 d2 x0 x1 x2 y1 y2 : ℕ}
    (hx1 : 1 ≤ x1) (hx2 : 1 ≤ x2 ∧ x2 ≤ d2) (hy2 : 1 ≤ y2) (hlt : x1 < y1) :
    encode3 d1 d2 x0 x1 x2 < encode3 d1 d2 x0 y1 y2 := by
  unfold encode3
  have hstep : (x1 - 1) * d2 + d2 ≤ (y1 - 1) * d2 := by
    have : x1 - 1 + 1 ≤ y1 - 1 := by omega
    calc (x1 - 1) * d2 + d2
        = (x1 - 1 + 1) * d2 := by ring
      _ ≤ (y1 - 1) * d2 := Nat.mul_le_mul_right _ this
  omega

lemma encode3_lt_of_thd {d1 d2 x0 x1 x2 y2 : ℕ} (hlt : x2 < y2) :
    encode3 d1 d2 x0 x1 x2 < encode3 d1 d2 x0 x1 y2 := by
  unfold encode3
  omega

/-- The 3-fold cyclic mixed-radix product of three triples from `[1..r] × [1..q] × [1..t]`. -/
def cyclicTriple (r q t : ℕ) (a b c : Fin 3 → ℕ) : Fin 3 → ℕ
  | 0 => encode3 q t (a 0) (b 1) (c 2)
  | 1 => encode3 t r (a 1) (b 2) (c 0)
  | 2 => encode3 r q (a 2) (b 0) (c 1)

def InBox (r q t : ℕ) (a : Fin 3 → ℕ) : Prop :=
  (1 ≤ a 0 ∧ a 0 ≤ r) ∧ (1 ≤ a 1 ∧ a 1 ≤ q) ∧ (1 ≤ a 2 ∧ a 2 ≤ t)

lemma cyclicTriple_range {r q t : ℕ} {a b c : Fin 3 → ℕ}
    (ha : InBox r q t a) (hb : InBox r q t b) (hc : InBox r q t c) :
    Set.range (cyclicTriple r q t a b c) ⊆ Set.Icc 1 (r * q * t) := by
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact encode3_mem_Icc ha.1 hb.2.1 hc.2.2
  · have h := encode3_mem_Icc ha.2.1 hb.2.2 hc.1
    simpa [cyclicTriple, mul_comm, mul_left_comm, mul_assoc] using h
  · have h := encode3_mem_Icc ha.2.2 hb.1 hc.2.1
    simpa [cyclicTriple, mul_comm, mul_left_comm, mul_assoc] using h

lemma lt₂_cyclicTriple_fst {r q t : ℕ} {a a' b b' c c' : Fin 3 → ℕ}
    (ha : InBox r q t a) (hb : InBox r q t b) (hc : InBox r q t c)
    (hb' : InBox r q t b') (hc' : InBox r q t c') (hlt : lt₂ a a') :
    lt₂ (cyclicTriple r q t a b c) (cyclicTriple r q t a' b' c') := by
  obtain ⟨i, j, hij, hi, hj⟩ := hlt
  refine ⟨i, j, hij, ?_, ?_⟩
  · fin_cases i
    · exact encode3_lt_of_fst ha.1.1 hb.2.1 hc.2.2 hb'.2.1.1 hc'.2.2.1 hi
    · exact encode3_lt_of_fst ha.2.1.1 hb.2.2 hc.1 hb'.2.2.1 hc'.1.1 hi
    · exact encode3_lt_of_fst ha.2.2.1 hb.1 hc.2.1 hb'.1.1 hc'.2.1.1 hi
  · fin_cases j
    · exact encode3_lt_of_fst ha.1.1 hb.2.1 hc.2.2 hb'.2.1.1 hc'.2.2.1 hj
    · exact encode3_lt_of_fst ha.2.1.1 hb.2.2 hc.1 hb'.2.2.1 hc'.1.1 hj
    · exact encode3_lt_of_fst ha.2.2.1 hb.1 hc.2.1 hb'.1.1 hc'.2.1.1 hj

lemma lt₂_cyclicTriple_snd {r q t : ℕ} {a b b' c c' : Fin 3 → ℕ}
    (hb : InBox r q t b) (hc : InBox r q t c) (hc' : InBox r q t c') (hlt : lt₂ b b') :
    lt₂ (cyclicTriple r q t a b c) (cyclicTriple r q t a b' c') := by
  obtain ⟨i, j, hij, hi, hj⟩ := hlt
  let rot : Fin 3 → Fin 3 := ![2, 0, 1]
  have hrot_inj : Function.Injective rot := by
    intro x y h; fin_cases x <;> fin_cases y <;> simp_all [rot]
  refine ⟨rot i, rot j, fun h => hij (hrot_inj h), ?_, ?_⟩
  · fin_cases i
    · exact encode3_lt_of_snd hb.1.1 hc.2.1 hc'.2.1.1 hi
    · exact encode3_lt_of_snd hb.2.1.1 hc.2.2 hc'.2.2.1 hi
    · exact encode3_lt_of_snd hb.2.2.1 hc.1 hc'.1.1 hi
  · fin_cases j
    · exact encode3_lt_of_snd hb.1.1 hc.2.1 hc'.2.1.1 hj
    · exact encode3_lt_of_snd hb.2.1.1 hc.2.2 hc'.2.2.1 hj
    · exact encode3_lt_of_snd hb.2.2.1 hc.1 hc'.1.1 hj

lemma lt₂_cyclicTriple_thd {r q t : ℕ} {a b c c' : Fin 3 → ℕ} (hlt : lt₂ c c') :
    lt₂ (cyclicTriple r q t a b c) (cyclicTriple r q t a b c') := by
  obtain ⟨i, j, hij, hi, hj⟩ := hlt
  let rot : Fin 3 → Fin 3 := ![1, 2, 0]
  have hrot_inj : Function.Injective rot := by
    intro x y h; fin_cases x <;> fin_cases y <;> simp_all [rot]
  refine ⟨rot i, rot j, fun h => hij (hrot_inj h), ?_, ?_⟩
  · fin_cases i
    · exact encode3_lt_of_thd hi
    · exact encode3_lt_of_thd hi
    · exact encode3_lt_of_thd hi
  · fin_cases j
    · exact encode3_lt_of_thd hj
    · exact encode3_lt_of_thd hj
    · exact encode3_lt_of_thd hj

/-- The 3-fold cyclic product sequence of `s` in `[1..r] × [1..q] × [1..t]`. -/
def cyclicSeq (r q t : ℕ) (s : List (Fin 3 → ℕ)) : List (Fin 3 → ℕ) :=
  s.flatMap fun a => s.flatMap fun b => s.map fun c => cyclicTriple r q t a b c

lemma cyclicSeq_length (r q t : ℕ) (s : List (Fin 3 → ℕ)) :
    (cyclicSeq r q t s).length = s.length ^ 3 := by
  unfold cyclicSeq
  simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

lemma cyclicSeq_range {r q t : ℕ} {s : List (Fin 3 → ℕ)}
    (hbox : ∀ a ∈ s, InBox r q t a) :
    ∀ x ∈ cyclicSeq r q t s, Set.range x ⊆ Set.Icc 1 (r * q * t) := by
  intro x hx
  simp only [cyclicSeq, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨a, ha, b, hb, c, hc, rfl⟩
  exact cyclicTriple_range (hbox a ha) (hbox b hb) (hbox c hc)

lemma isIncreasing₂_cyclicSeq {r q t : ℕ} {s : List (Fin 3 → ℕ)}
    (hbox : ∀ a ∈ s, InBox r q t a) (hinc : IsIncreasing₂ s) :
    IsIncreasing₂ (cyclicSeq r q t s) := by
  unfold IsIncreasing₂ cyclicSeq
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [List.pairwise_map]
      exact hinc.imp fun h => lt₂_cyclicTriple_thd h
    · exact hinc.imp_of_mem fun {b b'} hb hb' hbb' x hx y hy => by
        simp only [List.mem_map] at hx hy
        rcases hx with ⟨c, hc, rfl⟩
        rcases hy with ⟨c', hc', rfl⟩
        exact lt₂_cyclicTriple_snd (hbox b hb) (hbox c hc) (hbox c' hc') hbb'
  · exact hinc.imp_of_mem fun {a a'} ha ha' haa' x hx y hy => by
      simp only [List.mem_flatMap, List.mem_map] at hx hy
      rcases hx with ⟨b, hb, c, hc, rfl⟩
      rcases hy with ⟨b', hb', c', hc', rfl⟩
      exact lt₂_cyclicTriple_fst (hbox a ha) (hbox b hb) (hbox c hc)
        (hbox b' hb') (hbox c' hc') haa'

/-- **General Box-Lift Theorem:** Any 2-increasing sequence of length `L` in `[1..r] × [1..q] × [1..t]`
implies `L ^ 3 ≤ F (r * q * t)`. -/
theorem pow_three_le_maximalLength_of_box {r q t : ℕ} {s : List (Fin 3 → ℕ)}
    (hbox : ∀ a ∈ s, InBox r q t a) (hinc : IsIncreasing₂ s) :
    s.length ^ 3 ≤ maximalLength (r * q * t) := by
  rw [maximalLength]
  have hbdd : BddAbove { List.length u | (u) (_ : ∀ a ∈ u, Set.range a ⊆ Set.Icc 1 (r * q * t))
      (_ : IsIncreasing₂ u) } := by
    refine ⟨(r * q * t) ^ 2, ?_⟩
    rintro _ ⟨u, hu_range, hu_inc, rfl⟩
    by_cases h2 : 2 ≤ r * q * t
    · by_contra hgt
      have hu_len : (r * q * t) ^ 2 < u.length := Nat.lt_of_not_ge hgt
      obtain ⟨i, j, hij, h0, h1⟩ := exists_pair_of_mem_Icc h2 hu_range hu_len
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.ge h1.ge) (List.pairwise_iff_get.1 hu_inc i j hij)
      · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.le h1.le) (List.pairwise_iff_get.1 hu_inc j i hji)
    · have hle : r * q * t ≤ 1 := by omega
      interval_cases hN : r * q * t
      · cases u with
        | nil => simp
        | cons x xs =>
          have hx := hu_range x (by simp) ⟨0, rfl⟩
          simp at hx
      · have hconst : ∀ a ∈ u, ∀ j, a j = 1 := fun a ha j => by
          have := hu_range a ha ⟨j, rfl⟩
          simp only [Set.mem_Icc] at this; omega
        have hlt := isIncreasing₂_const_length hu_inc hconst
        omega
  exact le_csSup hbdd ⟨cyclicSeq r q t s, cyclicSeq_range hbox,
    isIncreasing₂_cyclicSeq hbox hinc, cyclicSeq_length r q t s⟩

/-- Immediate refutation criterion: any box witness with `r * q * t < s.length ^ 2` refutes
`Arxiv.«1609.08688».maximalLength_le_strong`! -/
theorem not_maximalLength_le_strong_of_box {r q t : ℕ} {s : List (Fin 3 → ℕ)}
    (hbox : ∀ a ∈ s, InBox r q t a) (hinc : IsIncreasing₂ s)
    (hbeat : r * q * t < s.length ^ 2) :
    ¬ MaximalLengthStrongConjecture := by
  intro hstrong
  have h1 := hstrong (r * q * t)
  have h2 : ((s.length ^ 3 : ℕ) : ℝ) ≤ (maximalLength (r * q * t) : ℝ) := by
    exact_mod_cast pow_three_le_maximalLength_of_box hbox hinc
  have h3 : ((s.length : ℝ) ^ 3) ≤ Real.sqrt (r * q * t : ℕ) ^ 3 := by
    push_cast at h2
    exact le_trans h2 h1
  have h4 : (s.length : ℝ) ≤ Real.sqrt (r * q * t : ℕ) := by
    by_contra hlt
    push Not at hlt
    have hpow : Real.sqrt (r * q * t : ℕ) ^ 3 < (s.length : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have h5 : (s.length : ℝ) ^ 2 ≤ (r * q * t : ℕ) := by
    have hsq := mul_self_le_mul_self (by positivity) h4
    rw [← sq, Real.mul_self_sqrt (by positivity)] at hsq
    exact hsq
  have h6 : (r * q * t : ℝ) < (s.length : ℝ) ^ 2 := by exact_mod_cast hbeat
  push_cast at h5
  linarith

end Lane2.Wave1

