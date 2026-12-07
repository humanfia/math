import Mathlib

/-! The second metric jet in first-order normal coordinates. -/

noncomputable section

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The Hessian of the metric pulled back by the quadratic normal correction. -/
def normalMetricJet (g : E →L[ℝ] E →L[ℝ] ℝ)
    (dg : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (ddg : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E) (h k a b : E) : ℝ :=
  ddg h k a b - dg (Γ h k) a b
    - dg h (Γ k a) b - dg h a (Γ k b)
    - dg k (Γ h a) b - dg k a (Γ h b)
    + g (Γ h a) (Γ k b) + g (Γ k a) (Γ h b)

/-- The coordinate curvature expression, using compatibility differentiated
once. The first two arguments of `dΓ` are the derivative direction and the
first connection argument, respectively. -/
theorem curvature_eq_metric_second_jet
    (g : E →L[ℝ] E →L[ℝ] ℝ)
    (dg : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (ddg : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E)
    (dΓ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (hg : ∀ a b, g a b = g b a)
    (hΓ : ∀ a b, Γ a b = Γ b a)
    (hdΓ : ∀ h a b, dΓ h a b = dΓ h b a)
    (hcompat : ∀ h a b, dg h a b = g (Γ h a) b + g a (Γ h b))
    (hcompat₂ : ∀ h k a b, ddg h k a b =
      dg h (Γ k a) b + g (dΓ h k a) b + dg h a (Γ k b) + g a (dΓ h k b))
    (a b : E) :
    g (dΓ a b b - dΓ b a b + Γ a (Γ b b) - Γ b (Γ a b)) a =
      ddg a b a b - (ddg a a b b + ddg b b a a) / 2
        + g (Γ a b) (Γ a b) - g (Γ a a) (Γ b b) := by
  simp only [map_sub, map_add, sub_apply, add_apply, hcompat₂, hcompat]
  simp only [hg, hΓ, hdΓ]
  ring

/-- Only the first metric jet must be normalized: the curvature combination
of the second jet is unaffected by the unused cubic coordinate correction. -/
theorem normalMetricJet_curvature
    (g : E →L[ℝ] E →L[ℝ] ℝ)
    (dg : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (ddg : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E)
    (hg : ∀ a b, g a b = g b a)
    (hΓ : ∀ a b, Γ a b = Γ b a)
    (hcompat : ∀ h a b, dg h a b = g (Γ h a) b + g a (Γ h b))
    (a b : E) :
    normalMetricJet g dg ddg Γ a b a b -
        (normalMetricJet g dg ddg Γ a a b b + normalMetricJet g dg ddg Γ b b a a) / 2 =
      ddg a b a b - (ddg a a b b + ddg b b a a) / 2
        + g (Γ a b) (Γ a b) - g (Γ a a) (Γ b b) := by
  simp only [normalMetricJet, hcompat, hg, hΓ]
  ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
