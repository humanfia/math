import Submission.Obl.Root.WeakMidpointLinear

open Set

namespace Submission.Obl.Root.WeakMidpointDensity

/-- The amplification factor for a source whose Hessian is bounded above by α. -/
noncomputable def generalFactor (α b a H : ℝ) : ℝ :=
  Real.exp (-α * H ^ 2 / 2 + b * a ^ 2 / (2 * H ^ 2))

theorem generalFactor_gt_one {α b a H : ℝ} (hα : 0 ≤ α) (hb : 0 < b) (hH : 0 < H)
    (ha : Real.sqrt (α / b) * H ^ 2 < a) : 1 < generalFactor α b a H := by
  have ha0 : 0 < a := (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg H)).trans_lt ha
  have hroot : b * (Real.sqrt (α / b)) ^ 2 = α := by
    rw [Real.sq_sqrt (div_nonneg hα hb.le)]
    field_simp
  have hsq : (Real.sqrt (α / b) * H ^ 2) ^ 2 < a ^ 2 :=
    (sq_lt_sq₀ (by positivity) ha0.le).mpr ha
  have hh : α * H ^ 4 < b * a ^ 2 := by
    have ht := mul_pos hb (sub_pos.mpr hsq)
    have hr := congrArg (fun t : ℝ => t * H ^ 4) hroot
    nlinarith
  have hd : 0 < 2 * H ^ 2 := by positivity
  apply Real.one_lt_exp_iff.mpr
  change 0 < -α * H ^ 2 / 2 + b * a ^ 2 / (2 * H ^ 2)
  have hg : α * H ^ 2 / 2 < b * a ^ 2 / (2 * H ^ 2) := by
    apply (lt_div_iff₀ hd).mpr
    nlinarith
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Density amplification for general upper-curvature-bounded sources, including
the reverse transport from a regular target to the Gaussian. -/
theorem midpoint_density_general_linear {P Q : E →L[ℝ] E}
    (hP : P.IsPositive) (hQ : Q.IsPositive) (hdP : P.det ≠ 0) (hdQ : Q.det ≠ 0)
    {V : E → ℝ} (hV : ContDiff ℝ 2 V) {α b a H δ uplus uminus u : ℝ}
    (hα : 0 ≤ α) (hb : 0 < b) (hH : 0 < H) (ha : Real.sqrt (α / b) * H ^ 2 < a)
    (hbound : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (p q : E) (hp : Real.log |P.det| = V p - uplus)
    (hq : Real.log |Q.det| = V q - uminus)
    (hsource : (uplus + uminus) / 2 ≤ u + α * H ^ 2 / 2)
    (hδ : 2 * a < δ) (hinc : δ ≤ ‖p - q‖ * H) :
    generalFactor α b a H * Real.exp (-u) ≤
      |((1 / 2 : ℝ) • (P + Q)).det| * Real.exp (-V ((1 / 2 : ℝ) • (p + q))) := by
  have ha0 : 0 < a := (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg H)).trans_lt ha
  have hd : 0 < 2 * H ^ 2 := by positivity
  have hinc' : 2 * a ≤ ‖p - q‖ * H := hδ.le.trans hinc
  have hs : 4 * a ^ 2 ≤ ‖p - q‖ ^ 2 * H ^ 2 := by
    nlinarith [sq_nonneg (‖p - q‖ * H - 2 * a)]
  have hgain : b * a ^ 2 / (2 * H ^ 2) ≤ b * ‖p - q‖ ^ 2 / 8 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hs)]
  calc
    generalFactor α b a H * Real.exp (-u) =
        Real.exp (-α * H ^ 2 / 2 + b * a ^ 2 / (2 * H ^ 2) - u) := by
      rw [generalFactor, ← Real.exp_add]
      congr 1
    _ ≤ Real.exp (-(uplus + uminus) / 2 + b * ‖p - q‖ ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := midpoint_density_linear hP hQ hdP hdQ hV hbound p q hp hq

/-- The source-side finite-difference bound follows from its upper Hessian bound. -/
theorem source_midpoint_bound {U : E → ℝ} (hU : ContDiff ℝ 2 U) {α : ℝ}
    (hbound : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ α * ‖v‖ ^ 2) (x h : E) :
    (U (x + h) + U (x - h)) / 2 ≤ U x + α * ‖h‖ ^ 2 / 2 := by
  linarith [HessianTaylor.central_upper hU hbound x h]

end Submission.Obl.Root.WeakMidpointDensity
