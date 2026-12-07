import Submission.Helpers

namespace Submission.Phase

noncomputable def cis (angle : ℝ) : ℂ :=
  Complex.exp ((angle : ℂ) * Complex.I)


theorem cis_add (left right : ℝ) : cis (left + right) = cis left * cis right := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


theorem cis_neg (angle : ℝ) : starRingEnd ℂ (cis angle) = cis (-angle) := by
  unfold cis
  rw [← Complex.exp_conj]
  congr 1
  simp


theorem cis_pow (angle : ℝ) (n : ℕ) : cis angle ^ n = cis (n * angle) := by
  induction n with
  | zero => simp [cis]
  | succ n ih =>
      rw [pow_succ, ih, ← cis_add]
      congr 1
      push_cast
      ring


theorem cis_eq_cos_add_sin_mul_I (angle : ℝ) :
    cis angle = (Real.cos angle : ℂ) + (Real.sin angle : ℂ) * Complex.I := by
  unfold cis
  rw [Complex.exp_mul_I]
  congr 1 <;> simp


theorem cis_three_pi_div_two : cis (3 * Real.pi / 2) = -Complex.I := by
  rw [cis_eq_cos_add_sin_mul_I]
  have angle_eq : (3 : ℝ) * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  rw [angle_eq, Real.cos_add, Real.sin_add]
  simp


theorem cis_neg_three_pi_div_two : cis (-(3 * Real.pi / 2)) = Complex.I := by
  have conjugated := cis_neg (3 * Real.pi / 2)
  rw [cis_three_pi_div_two] at conjugated
  simpa using conjugated.symm


theorem cis_add_cis_neg (angle : ℝ) :
    cis angle + cis (-angle) = (2 * Real.cos angle : ℝ) := by
  rw [cis_eq_cos_add_sin_mul_I, cis_eq_cos_add_sin_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring


noncomputable def hexRotation : ℂ :=
  cis (2 * Real.pi / 3)


noncomputable def parafermionPhase : ℂ :=
  cis (-(5 * Real.pi / 24))


theorem criticalFugacity_inv_eq_two_mul_cos :
    Submission.Helpers.criticalFugacity⁻¹ = 2 * Real.cos (Real.pi / 8) := by
  rw [Submission.Helpers.criticalFugacity_inv, Real.cos_pi_div_eight]
  ring


theorem criticalFugacity_mul_two_mul_cos :
    Submission.Helpers.criticalFugacity * (2 * Real.cos (Real.pi / 8)) = 1 := by
  rw [← criticalFugacity_inv_eq_two_mul_cos]
  exact mul_inv_cancel₀ Submission.Helpers.criticalFugacity_pos.ne'


theorem pair_phase_cancellation :
    hexRotation * (starRingEnd ℂ parafermionPhase) ^ 4 +
      (starRingEnd ℂ hexRotation) * parafermionPhase ^ 4 = 0 := by
  unfold hexRotation parafermionPhase
  rw [cis_neg]
  rw [cis_neg]
  rw [cis_pow, cis_pow]
  rw [← cis_add, ← cis_add]
  simp only [Nat.cast_ofNat, neg_neg]
  have positiveAngle : 2 * Real.pi / 3 + 4 * (5 * Real.pi / 24) = 3 * Real.pi / 2 := by ring
  have negativeAngle : -(2 * Real.pi / 3) + 4 * (-(5 * Real.pi / 24)) = -(3 * Real.pi / 2) := by ring
  rw [positiveAngle, negativeAngle, cis_three_pi_div_two, cis_neg_three_pi_div_two]
  ring


theorem triplet_phase_cancellation :
    1 + Submission.Helpers.criticalFugacity * hexRotation *
        starRingEnd ℂ parafermionPhase +
      Submission.Helpers.criticalFugacity * starRingEnd ℂ hexRotation *
        parafermionPhase = 0 := by
  unfold hexRotation parafermionPhase
  rw [cis_neg, cis_neg]
  simp only [neg_neg]
  rw [show
    1 + (Submission.Helpers.criticalFugacity : ℂ) * cis (2 * Real.pi / 3) *
        cis (5 * Real.pi / 24) +
      (Submission.Helpers.criticalFugacity : ℂ) * cis (-(2 * Real.pi / 3)) *
        cis (-(5 * Real.pi / 24)) =
      1 + (Submission.Helpers.criticalFugacity : ℂ) *
          (cis (2 * Real.pi / 3) * cis (5 * Real.pi / 24)) +
        (Submission.Helpers.criticalFugacity : ℂ) *
          (cis (-(2 * Real.pi / 3)) * cis (-(5 * Real.pi / 24))) by ring]
  rw [← cis_add, ← cis_add]
  have positiveAngle : 2 * Real.pi / 3 + 5 * Real.pi / 24 = 7 * Real.pi / 8 := by ring
  have negativeAngle : -(2 * Real.pi / 3) + -(5 * Real.pi / 24) = -(7 * Real.pi / 8) := by ring
  rw [positiveAngle, negativeAngle]
  rw [show
    1 + (Submission.Helpers.criticalFugacity : ℂ) * cis (7 * Real.pi / 8) +
        (Submission.Helpers.criticalFugacity : ℂ) * cis (-(7 * Real.pi / 8)) =
      1 + (Submission.Helpers.criticalFugacity : ℂ) *
        (cis (7 * Real.pi / 8) + cis (-(7 * Real.pi / 8))) by ring]
  rw [cis_add_cis_neg]
  have angle_eq : (7 : ℝ) * Real.pi / 8 = Real.pi - Real.pi / 8 := by ring
  have cosine_eq : Real.cos (7 * Real.pi / 8) = -Real.cos (Real.pi / 8) := by
    rw [angle_eq, Real.cos_pi_sub]
  have real_zero :
      1 + Submission.Helpers.criticalFugacity *
        (2 * Real.cos (7 * Real.pi / 8)) = 0 := by
    rw [cosine_eq]
    nlinarith [criticalFugacity_mul_two_mul_cos]
  exact_mod_cast real_zero

end Submission.Phase
