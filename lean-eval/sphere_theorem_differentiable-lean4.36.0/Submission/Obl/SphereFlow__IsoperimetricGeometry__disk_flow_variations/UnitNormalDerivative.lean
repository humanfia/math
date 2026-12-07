import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.VariationEnergy

open Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A unit vector field has covariant derivative perpendicular to itself. -/
theorem unit_normal_covariant_derivative_orthogonal
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {C : E → E →L[ℝ] E →L[ℝ] E}
    {γ : ℝ → E} {X : E → E} {t : ℝ} {T : E}
    (hG : DifferentiableAt ℝ G (γ t)) (hX : DifferentiableAt ℝ X (γ t))
    (hcompat : ∀ a b c, fderiv ℝ G (γ t) a b c =
      G (γ t) (C (γ t) a b) c + G (γ t) b (C (γ t) a c))
    (hGsym : ∀ a b, G (γ t) a b = G (γ t) b a)
    (hγ : HasDerivAt γ T t)
    (hunit : ∀ᶠ s in 𝓝 t, G (γ s) (X (γ s)) (X (γ s)) = 1) :
    G (γ t) (fderiv ℝ X (γ t) T + C (γ t) T (X (γ t))) (X (γ t)) = 0 := by
  have hq : HasDerivAt (fun s => X (γ s)) (fderiv ℝ X (γ t) T) t :=
    hX.hasFDerivAt.comp_hasDerivAt t hγ
  have h := Variation.pairing_hasDerivAt hG hcompat hγ hq hq
  have hz : HasDerivAt (fun s => G (γ s) (X (γ s)) (X (γ s))) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hunit
  have he := h.unique hz
  rw [hGsym (X (γ t))] at he
  linarith

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
