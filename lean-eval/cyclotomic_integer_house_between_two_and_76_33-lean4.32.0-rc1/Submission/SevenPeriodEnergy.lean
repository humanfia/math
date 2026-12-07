import Submission.PeriodEnergy

namespace Submission.SevenPeriodEnergy

open scoped ZMod

lemma additiveEnergy_eq_forty_four
    (S : Finset (ZMod 7)) (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card = 4) :
    PeriodEnergy.additiveEnergy S = 44 := by
  unfold PeriodEnergy.NegationStable at hneg
  unfold PeriodEnergy.additiveEnergy PeriodEnergy.differenceCount
  set_option maxRecDepth 10000 in
    decide +revert

theorem exists_periodValue_normSq_ge_thirteen_div_three
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (S : Finset (ZMod 7)) (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card = 4) :
    ∃ q : ZMod 7, q ≠ 0 ∧
      (13 : ℝ) / 3 ≤
        Complex.normSq (PeriodEnergy.periodValue hω S q) := by
  classical
  let T : Finset (ZMod 7) := Finset.univ.erase 0
  let x : ZMod 7 → ℝ := fun q =>
    Complex.normSq (PeriodEnergy.periodValue hω S q)
  have hzero : x 0 = 16 := by
    dsimp only [x]
    rw [PeriodEnergy.periodValue_zero, hcard]
    norm_num [Complex.normSq_apply]
  have hsecond : ∑ q ∈ T, x q = 12 := by
    have htotal := PeriodEnergy.sum_periodValue_normSq hω S
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7))) (f := x)
      (Finset.mem_univ (0 : ZMod 7))
    change (∑ q ∈ T, x q) + x 0 = ∑ q : ZMod 7, x q at hsplit
    rw [hzero] at hsplit
    have htotal' : ∑ q : ZMod 7, x q = 28 := by
      norm_num [hcard] at htotal
      simpa only [x] using htotal
    rw [htotal'] at hsplit
    linarith
  have hfourth : ∑ q ∈ T, x q ^ 2 = 52 := by
    have htotal := PeriodEnergy.sum_periodValue_normSq_sq hω S
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7))) (f := fun q => x q ^ 2)
      (Finset.mem_univ (0 : ZMod 7))
    change (∑ q ∈ T, x q ^ 2) + x 0 ^ 2 =
      ∑ q : ZMod 7, x q ^ 2 at hsplit
    rw [hzero] at hsplit
    have htotal' : ∑ q : ZMod 7, x q ^ 2 = 308 := by
      rw [show PeriodEnergy.additiveEnergy S = 44 from
        additiveEnergy_eq_forty_four S hneg hcard] at htotal
      norm_num at htotal
      simpa only [x] using htotal
    rw [htotal'] at hsplit
    norm_num at hsplit ⊢
    linarith
  by_contra hexists
  push Not at hexists
  have hupper (q : ZMod 7) (hq : q ∈ T) : x q < (13 : ℝ) / 3 := by
    exact hexists q (Finset.ne_of_mem_erase hq)
  have hnonneg (q : ZMod 7) : 0 ≤ x q :=
    Complex.normSq_nonneg _
  have hpoint (q : ZMod 7) (hq : q ∈ T) :
      x q ^ 2 ≤ (13 : ℝ) / 3 * x q := by
    nlinarith [hupper q hq, hnonneg q]
  have hpositive : ∃ q ∈ T, 0 < x q := by
    by_contra h
    push Not at h
    have hall (q : ZMod 7) (hq : q ∈ T) : x q = 0 :=
      le_antisymm (h q hq) (hnonneg q)
    have : ∑ q ∈ T, x q = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact hall q hq
    linarith
  have hsum_lt :
      ∑ q ∈ T, x q ^ 2 <
        ∑ q ∈ T, (13 : ℝ) / 3 * x q := by
    apply Finset.sum_lt_sum hpoint
    obtain ⟨q, hq, hqpos⟩ := hpositive
    exact ⟨q, hq, by nlinarith [hupper q hq]⟩
  rw [hfourth, ← Finset.mul_sum, hsecond] at hsum_lt
  norm_num at hsum_lt

end Submission.SevenPeriodEnergy
