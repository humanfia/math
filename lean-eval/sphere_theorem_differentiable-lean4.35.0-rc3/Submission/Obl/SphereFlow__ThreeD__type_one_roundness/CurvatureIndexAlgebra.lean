import Mathlib

set_option maxSynthPendingDepth 3

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The curvature expression for a coordinate connection and its derivative. -/
noncomputable def coordinateCurvature
    (Γ : F →L[ℝ] F →L[ℝ] F) (DΓ : F →L[ℝ] F →L[ℝ] F →L[ℝ] F)
    (u v w : F) : F :=
  DΓ u v w - DΓ v u w + Γ u (Γ v w) - Γ v (Γ u w)

/-- Differentiating metric compatibility shows that curvature is skew with
respect to the metric in its two final slots. -/
theorem curvature_skew_of_metric_derivatives
    (g : F →L[ℝ] F →L[ℝ] ℝ)
    (Dg : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (Hg : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (Γ : F →L[ℝ] F →L[ℝ] F) (DΓ : F →L[ℝ] F →L[ℝ] F →L[ℝ] F)
    (hmetric : ∀ u v w, Dg u v w = g (Γ u v) w + g v (Γ u w))
    (hmetric' : ∀ u v w z,
      Hg u v w z = Dg u (Γ v w) z + g (DΓ u v w) z +
        Dg u w (Γ v z) + g w (DΓ u v z))
    (hsym : ∀ u v w z, Hg u v w z = Hg v u w z) (u v w z : F) :
    g (coordinateCurvature Γ DΓ u v w) z + g w (coordinateCurvature Γ DΓ u v z) = 0 := by
  have h₁ := hmetric' u v w z
  have h₂ := hmetric' v u w z
  have h₃ := hsym u v w z
  simp only [hmetric] at h₁ h₂
  simp only [coordinateCurvature, map_add, map_sub, add_apply, sub_apply]
  linarith

/-- The algebra in the second-variation formula, including the moving-endpoint
boundary term. The velocity is `T`, variation field is `J`, its coordinate
velocity is `W`, and the variation acceleration and its derivative are `B, C`. -/
theorem second_density_eq_index_add_boundary
    (g : F →L[ℝ] F →L[ℝ] ℝ)
    (Dg : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (Hg : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (Γ : F →L[ℝ] F →L[ℝ] F) (DΓ : F →L[ℝ] F →L[ℝ] F →L[ℝ] F)
    (hgs : ∀ u v, g u v = g v u)
    (hΓs : ∀ u v, Γ u v = Γ v u)
    (hDΓs : ∀ u v w, DΓ u v w = DΓ u w v)
    (hmetric : ∀ u v w, Dg u v w = g (Γ u v) w + g v (Γ u w))
    (hmetric' : ∀ u v w z,
      Hg u v w z = Dg u (Γ v w) z + g (DΓ u v w) z +
        Dg u w (Γ v z) + g w (DΓ u v z))
    (hsym : ∀ u v w z, Hg u v w z = Hg v u w z)
    (T J W B C : F) :
    Hg J J T T + Dg B T T + 2 * Dg J W T + 2 * Dg J T W +
        2 * g W W + g C T + g T C =
      2 * (g (W + Γ T J) (W + Γ T J) - g (coordinateCurvature Γ DΓ J T T) J) +
      2 * g (C + DΓ T J J + Γ W J + Γ J W + Γ T (B + Γ J J)) T := by
  have hH := hmetric' J J T T
  have hR := curvature_skew_of_metric_derivatives g Dg Hg Γ DΓ hmetric hmetric' hsym J T T J
  simp only [hmetric] at hH
  simp only [coordinateCurvature, hmetric, map_add, map_sub, add_apply, sub_apply,
    hgs, hΓs, hDΓs] at hH hR ⊢
  linarith

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
