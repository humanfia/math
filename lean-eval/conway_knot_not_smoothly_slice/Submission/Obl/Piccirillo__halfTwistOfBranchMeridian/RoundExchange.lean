-- Adapted from o048, session x0111, d16597b, RoundExchange.lean.
import Submission.Obl.Piccirillo__halfTwistOfBranchMeridian.ExchangeLoops

namespace Submission.Obl.Piccirillo__halfTwistOfBranchMeridian

open Function Set Complex Metric

def parabolicPoint (t : ℝ) : ℂ :=
  ⟨1-2*t, -2*(t*(1-t))⟩

private theorem parabolic_in_disk (t : unitInterval) : ‖parabolicPoint t‖ ≤ 1 := by
  have ht := t.property
  let a := (t:ℝ)*(1-t)
  have ha : 0 ≤ a := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hb : a ≤ 1 := (mul_le_of_le_one_left (sub_nonneg.mpr ht.2) ht.2).trans (by linarith [ht.1])
  have sq := Complex.sq_norm (parabolicPoint t)
  rw [Complex.normSq_apply] at sq
  change ‖parabolicPoint t‖ ^ 2 = (1-2*t)*(1-2*t) + (-2*a)*(-2*a) at sq
  dsimp [a] at *
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hb), norm_nonneg (parabolicPoint t)]

private theorem parabolic_ne_zero (t : unitInterval) : parabolicPoint t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  change 1-2*(t:ℝ) = 0 at hre
  change -2*((t:ℝ)*(1-t)) = 0 at him
  have : (t:ℝ) = 1/2 := by linarith
  rw [this] at him
  norm_num at him

def parabolicPhase : Path phaseOne phaseNegOne where
  toFun t := ⟨parabolicPoint t, parabolic_ne_zero t, parabolic_in_disk t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun t : unitInterval => (1-2*(t:ℝ), -2*((t:ℝ)*(1-t)))) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp hc
  source' := by apply Subtype.ext; apply Complex.ext <;> norm_num [phaseOne,parabolicPoint]
  target' := by apply Subtype.ext; apply Complex.ext <;> norm_num [phaseNegOne,parabolicPoint]

/-- The clockwise semicircle in the complex displacement parameter. -/
noncomputable def clockwisePhase : Path phaseOne phaseNegOne where
  toFun t := ⟨Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) * I), Complex.exp_ne_zero _, by
    simp [Complex.norm_exp]⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp [phaseOne]
  target' := by
    apply Subtype.ext
    simp [phaseNegOne, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]

private theorem phase_interpolation (a b : Path phaseOne phaseNegOne)
    (ha : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → (a t).val.im < 0)
    (hb : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → (b t).val.im < 0) :
    a.Homotopic b := by
  let F (x : unitInterval × unitInterval) := (1-(x.1:ℝ)) • (a x.2).val + (x.1:ℝ) • (b x.2).val
  have edge (u : unitInterval) (t : unitInterval) (eq : a t = b t) : F (u,t) = (a t).val := by
    change (1-(u:ℝ)) • (a t).val + (u:ℝ) • (b t).val = _
    rw [← eq, ← add_smul, sub_add_cancel, one_smul]
  have nz (x : unitInterval × unitInterval) : F x ≠ 0 := by
    obtain ⟨u,t⟩ := x
    rcases eq_or_lt_of_le t.property.1 with e | h
    · have et : t = 0 := Subtype.ext e.symm
      subst t
      rw [edge _ _ (a.source.trans b.source.symm)]
      exact (a 0).property.1
    rcases eq_or_lt_of_le t.property.2 with e | h'
    · have et : t = 1 := Subtype.ext e
      subst t
      rw [edge _ _ (a.target.trans b.target.symm)]
      exact (a 1).property.1
    have im : (F (u,t)).im ∈ Iio (0 : ℝ) := by
      change ((1-(u:ℝ)) • (a t).val + (u:ℝ) • (b t).val).im < 0
      rw [Complex.add_im, Complex.smul_im, Complex.smul_im]
      exact (convex_Iio (𝕜 := ℝ) (0:ℝ)) (ha t h h') (hb t h h')
        (sub_nonneg.mpr u.property.2) u.property.1 (sub_add_cancel _ _)
    exact fun he => (show (F (u,t)).im < 0 from im).ne (congrArg Complex.im he)
  have bd (x : unitInterval × unitInterval) : ‖F x‖ ≤ 1 := by
    apply mem_closedBall_zero_iff.mp
    exact (convex_closedBall (E := ℂ) 0 1)
      (mem_closedBall_zero_iff.mpr (a x.2).property.2) (mem_closedBall_zero_iff.mpr (b x.2).property.2)
      (sub_nonneg.mpr x.1.property.2) x.1.property.1 (sub_add_cancel _ _)
  refine ⟨{ toFun := fun x => ⟨F x, nz x, bd x⟩
            continuous_toFun := by dsimp [F]; fun_prop
            map_zero_left := fun t => Subtype.ext (by simp [F])
            map_one_left := fun t => Subtype.ext (by simp [F])
            prop' := ?_ }⟩
  intro u t ht
  rcases ht with h | h
  · subst t; exact Subtype.ext (edge u _ (a.source.trans b.source.symm))
  · obtain rfl : t = 1 := h
    exact Subtype.ext (edge u _ (a.target.trans b.target.symm))

/-- The standard signed exchange and the round half turn are homotopic with
both endpoints fixed, avoiding collision throughout. -/
theorem clockwise_homotopic_parabolic : clockwisePhase.Homotopic parabolicPhase := by
  apply phase_interpolation
  · intro t h₁ h₂
    change (Complex.exp (((-(Real.pi*t) : ℝ) : ℂ)*I)).im < 0
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h₁)
      (mul_lt_of_lt_one_right Real.pi_pos h₂))
  · intro t h₁ h₂
    change -2*((t:ℝ)*(1-t)) < 0
    exact mul_neg_of_neg_of_pos (by norm_num) (mul_pos h₁ (sub_pos.mpr h₂))

end Submission.Obl.Piccirillo__halfTwistOfBranchMeridian
