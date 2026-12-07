import Mathlib

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

/-- Equality of grouped indices is exactly equality of physical clocks. -/
theorem clock_eq_iff {m : ℝ} {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hv : StrictMono v) (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j)
    (i j : Fin 4) : r i = r j ↔
      (![0, 1, m, 1 + m] : Fin 4 → ℝ) i = ![0, 1, m, 1 + m] j := by
  rw [← hc i, ← hc j]
  exact hv.injective.eq_iff.symm

/-- The four physical indices are distinct away from the tied-clock case. -/
theorem clocks_injective {m : ℝ} {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hm : 0 < m) (hm1 : m ≠ 1) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j) : Function.Injective r := by
  intro i j hij
  have h := (clock_eq_iff hv hc i j).mp hij
  fin_cases i <;> fin_cases j <;> norm_num at * <;>
    first | linarith | exact False.elim (hm1 (by linarith))

/-- Summation over sorted distinct clocks can be done in physical order. -/
theorem sum_distinct {m : ℝ} {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hm : 0 < m) (hm1 : m ≠ 1) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j)
    (hr : ∀ i, ∃ j, r j = i) (f : Fin n → ℝ) :
    ∑ i, f i = f (r 0) + f (r 1) + f (r 2) + f (r 3) := by
  let e : Fin 4 ≃ Fin n := Equiv.ofBijective r ⟨clocks_injective hm hm1 hv hc, hr⟩
  rw [← Equiv.sum_comp e f, Fin.sum_univ_four]
  rfl

/-- There are four distinct grouped clocks when the middle clocks differ. -/
theorem n_eq_four {m : ℝ} {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hm : 0 < m) (hm1 : m ≠ 1) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j)
    (hr : ∀ i, ∃ j, r j = i) : n = 4 := by
  let e : Fin 4 ≃ Fin n := Equiv.ofBijective r ⟨clocks_injective hm hm1 hv hc, hr⟩
  simpa using (Fintype.card_congr e).symm

/-- The tied physical indices coincide. -/
theorem middle_tied {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hv : StrictMono v) (hc : ∀ j, v (r j) = ![0, 1, (1 : ℝ), 1 + 1] j) :
    r 1 = r 2 := by
  apply hv.injective
  simp [hc]

/-- Remove the duplicate physical middle clock. -/
def tiedRepresentatives {n : ℕ} (r : Fin 4 → Fin n) : Fin 3 → Fin n :=
  ![r 0, r 1, r 3]

/-- The three tied representatives form a bijection onto the grouped indices. -/
theorem tiedRepresentatives_bijective {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hv : StrictMono v) (hc : ∀ j, v (r j) = ![0, 1, (1 : ℝ), 1 + 1] j)
    (hr : ∀ i, ∃ j, r j = i) : Function.Bijective (tiedRepresentatives r) := by
  have hvalues : ∀ j, v (tiedRepresentatives r j) = (![0, 1, 2] : Fin 3 → ℝ) j := by
    intro j
    fin_cases j <;> simp [tiedRepresentatives, hc] <;> norm_num
  constructor
  · intro i j hij
    have h := congrArg v hij
    rw [hvalues i, hvalues j] at h
    fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i
    obtain ⟨j, hj⟩ := hr i
    have h12 := middle_tied hv hc
    fin_cases j
    · exact ⟨0, hj⟩
    · exact ⟨1, hj⟩
    · exact ⟨1, h12.trans hj⟩
    · exact ⟨2, hj⟩

/-- Summation over the three grouped tied clocks. -/
theorem sum_tied {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hv : StrictMono v) (hc : ∀ j, v (r j) = ![0, 1, (1 : ℝ), 1 + 1] j)
    (hr : ∀ i, ∃ j, r j = i) (f : Fin n → ℝ) :
    ∑ i, f i = f (r 0) + f (r 1) + f (r 3) := by
  let e : Fin 3 ≃ Fin n := Equiv.ofBijective (tiedRepresentatives r)
    (tiedRepresentatives_bijective hv hc hr)
  rw [← Equiv.sum_comp e f, Fin.sum_univ_three]
  rfl

/-- There are three grouped clocks in the tied case. -/
theorem n_eq_three {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hv : StrictMono v) (hc : ∀ j, v (r j) = ![0, 1, (1 : ℝ), 1 + 1] j)
    (hr : ∀ i, ∃ j, r j = i) : n = 3 := by
  let e : Fin 3 ≃ Fin n := Equiv.ofBijective (tiedRepresentatives r)
    (tiedRepresentatives_bijective hv hc hr)
  simpa using (Fintype.card_congr e).symm

/-- The endpoint groups consist of one physical coordinate each. -/
theorem endpoint_fibers {m : ℝ} {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hm : 0 < m) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j) (j : Fin 4) :
    (r j = r 0 ↔ j = 0) ∧ (r j = r 3 ↔ j = 3) := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hL0 : 1 + m ≠ 0 := ne_of_gt (by linarith)
  have hL1 : 1 + m ≠ 1 := by linarith
  have hLm : 1 + m ≠ m := by linarith
  fin_cases j <;>
    simp [clock_eq_iff hv hc, hm0, hL0, hL1, hLm, Ne.symm hL0,
      Ne.symm hL1, Ne.symm hLm]

/-- The endpoint capacities are one. -/
theorem endpoint_bounds {m : ℝ} {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hm : 0 < m) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j) (A : Fin n → ℝ)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ ∑ j : Fin 4, if r j = i then (1 : ℝ) else 0) :
    (0 ≤ A (r 0) ∧ A (r 0) ≤ 1) ∧ (0 ≤ A (r 3) ∧ A (r 3) ≤ 1) := by
  have h0 : (∑ j : Fin 4, if r j = r 0 then (1 : ℝ) else 0) = 1 := by
    simp only [(endpoint_fibers hm hv hc _).1]
    norm_num
  have h3 : (∑ j : Fin 4, if r j = r 3 then (1 : ℝ) else 0) = 1 := by
    simp only [(endpoint_fibers hm hv hc _).2]
    norm_num
  exact ⟨⟨(hA _).1, h0 ▸ (hA _).2⟩, ⟨(hA _).1, h3 ▸ (hA _).2⟩⟩

/-- Distinct-clock capacities are one for every physical coordinate. -/
theorem distinct_bounds {m : ℝ} {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hm : 0 < m) (hm1 : m ≠ 1) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j) (A : Fin n → ℝ)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ ∑ j : Fin 4, if r j = i then (1 : ℝ) else 0)
    (j : Fin 4) : 0 ≤ A (r j) ∧ A (r j) ≤ 1 := by
  have hinj := clocks_injective hm hm1 hv hc
  have hsum : (∑ k : Fin 4, if r k = r j then (1 : ℝ) else 0) = 1 := by
    simp [hinj.eq_iff]
  exact ⟨(hA _).1, hsum ▸ (hA _).2⟩

/-- The tied middle group has capacity two. -/
theorem tied_middle_bounds {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hv : StrictMono v) (hc : ∀ j, v (r j) = ![0, 1, (1 : ℝ), 1 + 1] j)
    (A : Fin n → ℝ)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ ∑ j : Fin 4, if r j = i then (1 : ℝ) else 0) :
    0 ≤ A (r 1) ∧ A (r 1) ≤ 2 := by
  have hsum : (∑ j : Fin 4, if r j = r 1 then (1 : ℝ) else 0) = 2 := by
    rw [Fin.sum_univ_four]
    norm_num [clock_eq_iff hv hc]
  exact ⟨(hA _).1, hsum ▸ (hA _).2⟩

/-- The weighted rate sum in the distinct-clock case. -/
theorem weighted_sum_distinct {m : ℝ} {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hm : 0 < m) (hm1 : m ≠ 1) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j)
    (hr : ∀ i, ∃ j, r j = i) (A : Fin n → ℝ) :
    ∑ i, v i * A i = A (r 1) + m * A (r 2) + (1 + m) * A (r 3) := by
  rw [sum_distinct hm hm1 hv hc hr]
  simp [hc]

/-- The weighted rate sum in the tied-clock case. -/
theorem weighted_sum_tied {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hv : StrictMono v) (hc : ∀ j, v (r j) = ![0, 1, (1 : ℝ), 1 + 1] j)
    (hr : ∀ i, ∃ j, r j = i) (A : Fin n → ℝ) :
    ∑ i, v i * A i = A (r 1) + 2 * A (r 3) := by
  rw [sum_tied hv hc hr]
  norm_num [hc]

/-- Sorted tied-clock indices are the canonical grouping. -/
theorem tied_indices {v : Fin 3 → ℝ} {r : Fin 4 → Fin 3}
    (hv : StrictMono v) (hc : ∀ j, v (r j) = ![0, 1, (1 : ℝ), 1 + 1] j) :
    r = ![0, 1, 1, 2] := by
  have h01 : r 0 < r 1 := hv.lt_iff_lt.mp (by norm_num [hc])
  have h13 : r 1 < r 3 := hv.lt_iff_lt.mp (by norm_num [hc])
  have h12 := middle_tied hv hc
  have h0 : r 0 = 0 := Fin.ext (by omega)
  have h1 : r 1 = 1 := Fin.ext (by omega)
  have h3 : r 3 = 2 := Fin.ext (by omega)
  ext j
  fin_cases j <;> simp_all

/-- Sorted tied-clock values are zero, one, two. -/
theorem tied_values {v : Fin 3 → ℝ} {r : Fin 4 → Fin 3}
    (hv : StrictMono v) (hc : ∀ j, v (r j) = ![0, 1, (1 : ℝ), 1 + 1] j) :
    v = ![0, 1, 2] := by
  have hr := tied_indices hv hc
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [hr] at h0 h1 h3
  ext i
  fin_cases i <;> norm_num at * <;> assumption

/-- Above one, physical and sorted distinct-clock order agree. -/
theorem upper_indices {m : ℝ} {v : Fin 4 → ℝ} {r : Fin 4 → Fin 4}
    (hm : 1 < m) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j) : r = id := by
  have h01 : r 0 < r 1 := hv.lt_iff_lt.mp (by norm_num [hc])
  have h12 : r 1 < r 2 := hv.lt_iff_lt.mp (by simpa [hc] using hm)
  have h23 : r 2 < r 3 := hv.lt_iff_lt.mp (by simp [hc])
  have h0 : r 0 = 0 := Fin.ext (by omega)
  have h1 : r 1 = 1 := Fin.ext (by omega)
  have h2 : r 2 = 2 := Fin.ext (by omega)
  have h3 : r 3 = 3 := Fin.ext (by omega)
  ext j
  fin_cases j <;> simp_all

/-- Below one, sorted order exchanges the two middle physical coordinates. -/
theorem lower_indices {m : ℝ} {v : Fin 4 → ℝ} {r : Fin 4 → Fin 4}
    (hm : 0 < m) (hm1 : m < 1) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j) : r = ![0, 2, 1, 3] := by
  have h02 : r 0 < r 2 := hv.lt_iff_lt.mp (by simpa [hc] using hm)
  have h21 : r 2 < r 1 := hv.lt_iff_lt.mp (by simpa [hc] using hm1)
  have h13 : r 1 < r 3 := hv.lt_iff_lt.mp (by simpa [hc] using hm)
  have h0 : r 0 = 0 := Fin.ext (by omega)
  have h2 : r 2 = 1 := Fin.ext (by omega)
  have h1 : r 1 = 2 := Fin.ext (by omega)
  have h3 : r 3 = 3 := Fin.ext (by omega)
  ext j
  fin_cases j <;> simp_all

end Submission.Obl.br3_affine_block_law_closure_rules
