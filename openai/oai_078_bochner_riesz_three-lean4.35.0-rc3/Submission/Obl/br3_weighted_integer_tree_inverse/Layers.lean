import Submission.Obl.br3_weighted_integer_tree_inverse.Energy
import Submission.Obl.br3_weighted_coefficients_of_unit_populations.CoefficientScales

namespace Submission.Obl.br3_weighted_integer_tree_inverse

open Finset

/-- Reuse the accepted finite dyadic partition for nonnegative real weights. -/
theorem exists_dyadic_weight_tag {α : Type*} [DecidableEq α]
    (S : Finset α) (ν : α → ℝ) (hν : ∀ z ∈ S, 0 ≤ ν z)
    (htop : ∀ z ∈ S, ν z ≤ 1) (L : ℕ) :
    ∃ tag : α → Fin (L + 1),
      (∀ z ∈ S, (tag z).val < L →
        1 / (2 : ℝ) ^ ((tag z).val + 1) < ν z ∧
          ν z ≤ 1 / (2 : ℝ) ^ (tag z).val) ∧
      (∀ z ∈ S, (tag z).val = L → ν z ≤ 1 / (2 : ℝ) ^ L) := by
  classical
  let e := S.equivFin
  let co : Fin S.card → ℂ := fun i => (ν (e.symm i) : ℂ)
  have hco (i : Fin S.card) : ‖co i‖ ≤ 1 := by
    simpa only [co, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hν _ (e.symm i).property)] using htop _ (e.symm i).property
  obtain ⟨t, ht, hlast⟩ :=
    Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients.exists_dyadic_partition
      co (by norm_num : (0 : ℝ) < 1) hco L
  let tag : α → Fin (L + 1) := fun z =>
    if hz : z ∈ S then t (e ⟨z, hz⟩) else ⟨L, by omega⟩
  have htag (z : α) (hz : z ∈ S) : tag z = t (e ⟨z, hz⟩) := by simp [tag, hz]
  have hnorm (z : α) (hz : z ∈ S) : ‖co (e ⟨z, hz⟩)‖ = ν z := by
    simp only [co, Equiv.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hν z hz)]
  refine ⟨tag, ?_, ?_⟩
  · intro z hz hlt
    rw [htag z hz] at hlt ⊢
    simpa only [hnorm z hz] using ht (e ⟨z, hz⟩) hlt
  · intro z hz heq
    rw [htag z hz] at heq
    simpa only [hnorm z hz] using hlast (e ⟨z, hz⟩) heq

/-- Some non-tail dyadic layer keeps mass and normalized unweighted energy.
The cutoff condition is explicit so that exponential losses can be chosen later. -/
theorem exists_weight_layer (X S : Finset ℤ) (hX : X.Nonempty)
    (ν : ℤ → ℝ) (hν : ∀ z ∈ S, 0 ≤ ν z) (hmass : ∑ z ∈ S, ν z = 1)
    (L : ℕ) (q : ℝ) (hq : 0 < q)
    (hcut : (S.card : ℝ) / (2 : ℝ) ^ L ≤ q)
    (henergy : 2 * ((L : ℝ) + 1) ^ 2 * q * X.card ≤ weightedEnergy X S ν) :
    ∃ B : Finset ℤ, B ⊆ S ∧ B.Nonempty ∧
      q ≤ ∑ z ∈ B, ν z ∧
      (q / 4) * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ z ∈ B, a / 2 ≤ ν z ∧ ν z ≤ a := by
  classical
  have htop (z : ℤ) (hz : z ∈ S) : ν z ≤ 1 := by
    rw [← hmass]
    exact single_le_sum hν hz
  obtain ⟨tag, htag, htail⟩ := exists_dyadic_weight_tag S ν hν htop L
  let B : Fin (L + 1) → Finset ℤ := fun i => S.filter (fun z => tag z = i)
  have hsub (i : Fin (L + 1)) : B i ⊆ S := filter_subset _ _
  have hmass0 (i : Fin (L + 1)) : 0 ≤ ∑ z ∈ B i, ν z :=
    sum_nonneg (fun z hz => hν z (hsub i hz))
  have hmass1 (i : Fin (L + 1)) : ∑ z ∈ B i, ν z ≤ 1 := by
    rw [← hmass]
    exact sum_le_sum_of_subset_of_nonneg (hsub i) (fun z hz _ => hν z hz)
  have hsmall (i : Fin (L + 1)) :
      weightedEnergy X (B i) ν ≤ (X.card : ℝ) * ∑ z ∈ B i, ν z := by
    calc
      _ ≤ (X.card : ℝ) * (∑ z ∈ B i, ν z) ^ 2 :=
        weightedEnergy_le_card_mul_mass_sq X (B i) ν (fun z hz => hν z (hsub i hz))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith [hmass0 i, hmass1 i]) (Nat.cast_nonneg _)
  have hlastmass : ∑ z ∈ B ⟨L, by omega⟩, ν z ≤ q := by
    calc
      _ ≤ ∑ z ∈ B ⟨L, by omega⟩, 1 / (2 : ℝ) ^ L := by
        apply sum_le_sum
        intro z hz
        have hz' := mem_filter.mp hz
        exact htail z hz'.1 (congrArg Fin.val hz'.2)
      _ ≤ (S.card : ℝ) / (2 : ℝ) ^ L := by
        simp only [sum_const, nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (hsub _))
          (by positivity)
      _ ≤ q := hcut
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hex : ∃ i : Fin (L + 1), i.val < L ∧
      q * X.card ≤ weightedEnergy X (B i) ν := by
    by_contra h
    have hi (i : Fin (L + 1)) : weightedEnergy X (B i) ν ≤ q * X.card := by
      by_cases hilast : i.val = L
      · have hieq : i = ⟨L, by omega⟩ := Fin.ext hilast
        rw [hieq]
        exact (hsmall _).trans (by nlinarith [hlastmass])
      · have hilt : i.val < L := by omega
        have hnot : ¬ q * X.card ≤ weightedEnergy X (B i) ν :=
          fun hle => h ⟨i, hilt, hle⟩
        exact (lt_of_not_ge hnot).le
    have hpartition := weightedEnergy_partition_le X S univ tag ν (by simp)
    have hupper : weightedEnergy X S ν ≤ ((L : ℝ) + 1) ^ 2 * q * X.card := by
      calc
        _ ≤ ((L : ℝ) + 1) * ∑ i : Fin (L + 1), weightedEnergy X (B i) ν := by
          simpa only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, B]
            using hpartition
        _ ≤ ((L : ℝ) + 1) * ∑ _i : Fin (L + 1), q * X.card :=
          mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hi i)) (by positivity)
        _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    have hpos : 0 < ((L : ℝ) + 1) ^ 2 * q * X.card := by positivity
    nlinarith
  obtain ⟨i, hi, hEi⟩ := hex
  have hBnon : (B i).Nonempty := by
    by_contra h
    have hempty := not_nonempty_iff_eq_empty.mp h
    have : weightedEnergy X (B i) ν = 0 := by simp [weightedEnergy, hempty]
    nlinarith [mul_pos hq hXpos]
  have hBmass : q ≤ ∑ z ∈ B i, ν z := by
    nlinarith [hsmall i]
  let a : ℝ := 1 / (2 : ℝ) ^ i.val
  have ha : 0 < a := by dsimp [a]; positivity
  have hflat (z : ℤ) (hz : z ∈ B i) : a / 2 ≤ ν z ∧ ν z ≤ a := by
    obtain ⟨hzS, hzi⟩ := mem_filter.mp hz
    have hzi' := congrArg Fin.val hzi
    have hval : (tag z).val < L := by simpa only [hzi'] using hi
    have hh := htag z hzS hval
    rw [hzi'] at hh
    constructor
    · have heq : a / 2 = 1 / (2 : ℝ) ^ (i.val + 1) := by
        dsimp [a]
        rw [pow_succ, div_div]
      exact heq ▸ hh.1.le
    · exact hh.2
  have hamass : a * (B i).card ≤ 2 := by
    have hsum : ∑ z ∈ B i, a / 2 ≤ ∑ z ∈ B i, ν z :=
      sum_le_sum (fun z hz => (hflat z hz).1)
    simp only [sum_const, nsmul_eq_mul] at hsum
    nlinarith [hmass1 i]
  have hEflat := weightedEnergy_le_flat X (B i) ν a ha.le
    (fun z hz => ⟨hν z (hsub i hz), (hflat z hz).2⟩)
  have hEpos : (0 : ℝ) ≤ X.addEnergy (B i) := Nat.cast_nonneg _
  have hprod := mul_le_mul_of_nonneg_right (hEi.trans hEflat)
    (sq_nonneg ((B i).card : ℝ))
  have hasq : (a * (B i).card) ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (B i).card)]
  have hfinal : (q / 4) * X.card * ((B i).card : ℝ) ^ 2 ≤
      (X.addEnergy (B i) : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hasq hEpos]
  exact ⟨B i, hsub i, hBnon, hBmass, hfinal, a, ha, hflat⟩

end Submission.Obl.br3_weighted_integer_tree_inverse
