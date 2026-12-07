import Submission.Degree41BaseRootScaling

set_option warningAsError false

noncomputable section

open Asymptotics Complex Filter Function UpperHalfPlane
open scoped BigOperators Topology

namespace Degree41Analytic

theorem one_le_norm_degree41Lead (z : ℍ) : 1 ≤ ‖degree41Lead z‖ := by
  have hrel : ‖degree41Lead z‖ ^ 24 * ‖degree41Cusp z‖ = 1 := by
    have h := congrArg norm (degree41Lead_pow_24_mul_cusp z)
    simpa only [norm_mul, norm_pow, norm_one] using h
  have ha0 : 0 < ‖degree41Lead z‖ := norm_pos_iff.mpr (degree41Lead_ne_zero z)
  have hapow0 : 0 < ‖degree41Lead z‖ ^ 24 := pow_pos ha0 _
  by_contra hnot
  have ha : ‖degree41Lead z‖ < 1 := lt_of_not_ge hnot
  have hapow : ‖degree41Lead z‖ ^ 24 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ha.le
  have hlt : ‖degree41Lead z‖ ^ 24 * ‖degree41Cusp z‖ < 1 :=
    calc
      ‖degree41Lead z‖ ^ 24 * ‖degree41Cusp z‖ <
          ‖degree41Lead z‖ ^ 24 * 1 :=
        mul_lt_mul_of_pos_left (degree41Cusp_norm_lt_one z) hapow0
      _ ≤ 1 := by simpa using hapow
  linarith

theorem lead_unscale_mul_baseScale (j : Nat) (z : ℍ) (hj : j ≤ 42) :
    degree41Lead z ^ (1722 - j) * baseScale j z = 1 := by
  unfold baseScale
  have hj1722 : j ≤ 1722 := hj.trans (by norm_num)
  calc
    degree41Lead z ^ (1722 - j) *
        (degree41Lead z ^ (j + 6) * degree41Cusp z ^ 72) =
      degree41Lead z ^ 1728 * degree41Cusp z ^ 72 := by
        rw [← mul_assoc, ← pow_add]
        rw [show 1722 - j + (j + 6) = 1728 by
          rw [← Nat.add_assoc, Nat.sub_add_cancel hj1722]]
    _ = 1 := degree41Lead_pow_1728_mul_cusp_pow_72 z

theorem unscale_differenceCoefficient (j : Nat) (z : ℍ) (hj : j ≤ 42) :
    differenceCoefficient j baseState z =
      degree41Lead z ^ (1722 - j) *
        Degree41TaylorKernel.fullScaledDifferenceValue j (degree41Cusp z) := by
  rw [← baseScale_differenceCoefficient j z hj, ← mul_assoc,
    lead_unscale_mul_baseScale j z hj, one_mul]

theorem norm_lead_pow_1728_mul_cusp_pow_141 (z : ℍ) :
    ‖degree41Lead z‖ ^ 1728 * ‖degree41Cusp z‖ ^ 141 =
      ‖degree41Cusp z‖ ^ 69 := by
  have hrel : ‖degree41Lead z‖ ^ 1728 * ‖degree41Cusp z‖ ^ 72 = 1 := by
    have h := congrArg norm (degree41Lead_pow_1728_mul_cusp_pow_72 z)
    simpa only [norm_mul, norm_pow, norm_one] using h
  rw [show 141 = 72 + 69 by norm_num, pow_add]
  calc
    ‖degree41Lead z‖ ^ 1728 *
        (‖degree41Cusp z‖ ^ 72 * ‖degree41Cusp z‖ ^ 69) =
      (‖degree41Lead z‖ ^ 1728 * ‖degree41Cusp z‖ ^ 72) *
        ‖degree41Cusp z‖ ^ 69 := by ring
    _ = ‖degree41Cusp z‖ ^ 69 := by rw [hrel, one_mul]

theorem differenceCoefficient_base_isBigO (j : Nat) (hj : j ≤ 42) :
    differenceCoefficient j baseState =O[atImInfty]
      (fun z : ℍ ↦ degree41Cusp z ^ 69) := by
  have hscaled :=
    (Degree41TaylorKernel.fullScaledDifference_isBigO j hj).comp_tendsto
      degree41Cusp_tendsto_zero
  rcases hscaled.exists_pos with ⟨C, hC0, hC⟩
  rw [isBigOWith_iff] at hC
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hC] with z hz
  simp only [Function.comp_apply] at hz
  rw [unscale_differenceCoefficient j z hj, norm_mul, norm_pow, norm_pow] at ⊢
  rw [norm_pow] at hz
  have hpow : ‖degree41Lead z‖ ^ (1722 - j) ≤
      ‖degree41Lead z‖ ^ 1728 :=
    pow_le_pow_right₀ (one_le_norm_degree41Lead z) (by omega)
  calc
    ‖degree41Lead z‖ ^ (1722 - j) *
        ‖Degree41TaylorKernel.fullScaledDifferenceValue j (degree41Cusp z)‖ ≤
      ‖degree41Lead z‖ ^ 1728 *
        (C * ‖degree41Cusp z‖ ^ 141) :=
          mul_le_mul hpow hz (norm_nonneg _)
            (pow_nonneg (norm_nonneg _) 1728)
    _ = C * ‖degree41Cusp z‖ ^ 69 := by
      rw [show ‖degree41Lead z‖ ^ 1728 *
          (C * ‖degree41Cusp z‖ ^ 141) =
        C * (‖degree41Lead z‖ ^ 1728 *
          ‖degree41Cusp z‖ ^ 141) by ring,
        norm_lead_pow_1728_mul_cusp_pow_141]

theorem differenceCoefficient_base_tendsto_zero (j : Nat) (hj : j ≤ 42) :
    Tendsto (differenceCoefficient j baseState) atImInfty (nhds 0) := by
  apply (differenceCoefficient_base_isBigO j hj).trans_tendsto
  have h := degree41Cusp_tendsto_zero.pow 69
  simpa using h

end Degree41Analytic
