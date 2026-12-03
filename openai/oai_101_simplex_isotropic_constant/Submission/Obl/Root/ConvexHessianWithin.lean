import Submission.Obl.Root.ConvexGradientConvergence
import Submission.Obl.Root.MoreauResolvent
import Submission.Obl.Root.LipschitzChangeVariables
import Submission.Obl.Root.WeakHessian

/-! Almost-everywhere differentiation of a finite convex gradient within the
conull set where its potential is differentiable. The derivative is obtained by
inverting a nonsingular derivative of its Lipschitz Moreau resolvent. -/

open MeasureTheory Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.ConvexHessianWithin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A nonsingular resolvent derivative differentiates the original gradient
within the differentiability set of the potential. -/
theorem derivative_of_resolvent {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (hφ : Continuous φ) {R : E → E}
    (hR : ∀ x, DifferentiableAt ℝ φ x → R (x+gradient φ x)=x)
    {x : E} (hx : DifferentiableAt ℝ φ x) (D : E ≃L[ℝ] E)
    (hD : HasFDerivAt R (D : E →L[ℝ] E) (x+gradient φ x)) :
    HasFDerivWithinAt (gradient φ) ((D.symm : E →L[ℝ] E)-ContinuousLinearMap.id ℝ E)
      {y | DifferentiableAt ℝ φ y} x := by
  let s : Set E := {y | DifferentiableAt ℝ φ y}
  let G : E → E := fun y => y+gradient φ y
  have hG : ContinuousWithinAt G s x :=
    continuousWithinAt_id.add (ConvexGradientConvergence.continuousWithinAt_gradient hφ hc hx)
  have hinv : HasFDerivWithinAt G (D.symm : E →L[ℝ] E) s x := by
    apply HasFDerivWithinAt.of_local_left_inverse (t := univ) (f := R) (f' := D)
    · simpa only [nhdsWithin_univ] using hG.tendsto
    · exact hD.hasFDerivWithinAt
    · exact hx
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hR y hy
  convert hinv.sub (hasFDerivWithinAt_id x s) using 1
  ext y
  simp only [Pi.sub_apply,G,add_sub_cancel_left,id_eq]

/-- Every finite continuous convex potential has an almost-everywhere Hessian
within its conull differentiability set. This does not assert differentiability
of the totalized gradient across its singular points. -/
theorem ae_differentiableWithinAt_gradient {φ : E → ℝ}
    (hc : ConvexOn ℝ univ φ) (hφ : Continuous φ) {μ : Measure E} (hμ : μ ≪ volume) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x ∧
      DifferentiableWithinAt ℝ (gradient φ) {y | DifferentiableAt ℝ φ y} x := by
  have hae : ∀ᵐ x ∂volume, DifferentiableAt ℝ φ x :=
    Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hc volume
  obtain ⟨x₀,hx₀⟩ := hae.exists
  obtain ⟨R,hR,_,_,hrecover,_⟩ := MoreauResolvent.exists_resolvent hc hφ
    (convex_gradient_tangent hc hx₀)
  let G : E → E := fun x => x+gradient φ x
  have hG : Measurable G := measurable_id.add
    (Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient φ)
  let η := Measure.map G μ
  have hid : ∀ᵐ x ∂μ, R (G x)=x := by
    filter_upwards [hμ.ae_le hae] with x hx
    exact hrecover x (gradient φ x) (convex_gradient_tangent hc hx)
  have hmap : Measure.map R η=μ := by
    rw [show η=Measure.map G μ from rfl,Measure.map_map hR.continuous.measurable hG]
    calc
      Measure.map (R ∘ G) μ = Measure.map id μ := Measure.map_congr hid
      _ = μ := Measure.map_id
  have hd := LipschitzChangeVariables.ae_differentiable_det_ne_zero_of_lipschitz_map hR hmap hμ
  have hd' : ∀ᵐ x ∂μ, DifferentiableAt ℝ R (G x) ∧ (fderiv ℝ R (G x)).det ≠ 0 :=
    ae_of_ae_map hG.aemeasurable hd
  filter_upwards [hμ.ae_le hae,hd'] with x hx hdx
  have hker : LinearMap.ker (fderiv ℝ R (G x)).toLinearMap=⊥ := by
    by_contra h
    exact hdx.2 (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  let D : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (fderiv ℝ R (G x)).toLinearMap
    (LinearMap.ker_eq_bot.mp hker)).toContinuousLinearEquiv
  have hD : HasFDerivAt R (D : E →L[ℝ] E) (G x) := hdx.1.hasFDerivAt
  exact ⟨hx,(derivative_of_resolvent hc hφ
    (fun y hy => hrecover y (gradient φ y) (convex_gradient_tangent hc hy)) hx D hD).differentiableWithinAt⟩

end Submission.Obl.Root.ConvexHessianWithin
