import Submission.Obl.Root.ConvexHessianWithin
import Submission.Obl.Root.MintyEquation

/-! The exact almost-everywhere Monge--Ampere equation for finite convex
transport potentials, with derivatives taken within their differentiability set. -/

open MeasureTheory Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.ConvexHessianEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The canonical derivative of the gradient within the potential's
set of differentiability points. -/
noncomputable def hessian (φ : E → ℝ) (x : E) : E →L[ℝ] E :=
  fderivWithin ℝ (gradient φ) {y | DifferentiableAt ℝ φ y} x

lemma uniqueDiffWithinAt_differentiability_set {φ : E → ℝ}
    (hc : ConvexOn ℝ univ φ) (x : E) :
    UniqueDiffWithinAt ℝ {y | DifferentiableAt ℝ φ y} x := by
  have hd := volume.dense_of_ae
    (Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hc volume)
  apply UniqueDiffWithinAt.of_closure
  rw [hd.closure_eq]
  exact uniqueDiffWithinAt_univ

/-- The canonical within-set Hessian differentiates the convex gradient almost
everywhere for every absolutely continuous source. -/
theorem ae_hasFDerivWithinAt_hessian {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (hφ : Continuous φ) {μ : Measure E} (hμ : μ ≪ volume) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x ∧
      HasFDerivWithinAt (gradient φ) (hessian φ x) {y | DifferentiableAt ℝ φ y} x := by
  filter_upwards [ConvexHessianWithin.ae_differentiableWithinAt_gradient hc hφ hμ] with x hx
  exact ⟨hx.1,hx.2.hasFDerivWithinAt⟩

/-- The almost-everywhere Hessian is strongly measurable. -/
theorem aestronglyMeasurable_hessian {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (hφ : Continuous φ) : AEStronglyMeasurable (hessian φ) volume := by
  let s : Set E := {x | DifferentiableAt ℝ φ x ∧
    HasFDerivWithinAt (gradient φ) (hessian φ x) {y | DifferentiableAt ℝ φ y} x}
  have hs : ∀ᵐ x ∂volume, x ∈ s := ae_hasFDerivWithinAt_hessian hc hφ Measure.AbsolutelyContinuous.rfl
  obtain ⟨t,ht,htm,hte⟩ :=
    (NullMeasurableSet.of_compl (NullMeasurableSet.of_null hs)).exists_measurable_subset_ae_eq
  have htae : ∀ᵐ x ∂volume, x ∈ t := by
    filter_upwards [hs,hte] with x hx he
    exact he.mpr hx
  have hm := aemeasurable_fderivWithin volume htm
    (fun x hx => (ht hx).2.mono (fun y hy => (ht hy).1))
  rw [Measure.restrict_eq_self_of_ae_mem htae] at hm
  exact hm.aestronglyMeasurable

/-- Inverting the first coordinate differentiates the original convex gradient;
the determinant of that Hessian is the ratio of the coordinate determinants. -/
lemma inverse_hessian_algebra (D : E ≃L[ℝ] E) {B : E →L[ℝ] E}
    (hs : (D : E →L[ℝ] E)+B=ContinuousLinearMap.id ℝ E) (hB : B.det ≠ 0) :
    let J := (D.symm : E →L[ℝ] E)-ContinuousLinearMap.id ℝ E
    J.det ≠ 0 ∧ Real.log |J.det|=Real.log |B.det|-Real.log |(D : E →L[ℝ] E).det| := by
  dsimp only
  let J := (D.symm : E →L[ℝ] E)-ContinuousLinearMap.id ℝ E
  have hcomp : J.comp (D : E →L[ℝ] E)=B := by
    have hB' : B=ContinuousLinearMap.id ℝ E-(D : E →L[ℝ] E) := eq_sub_of_add_eq' hs
    rw [hB']
    ext v
    simp only [J,ContinuousLinearMap.comp_apply,sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe,D.symm_apply_apply]
  have hdet : J.det*(D : E →L[ℝ] E).det=B.det := by
    rw [← LinearMap.det_comp]
    exact congrArg ContinuousLinearMap.det hcomp
  have hJ : J.det ≠ 0 := by intro h; rw [h,zero_mul] at hdet; exact hB hdet.symm
  have hD : (D : E →L[ℝ] E).det ≠ 0 := by
    intro h; rw [h,mul_zero] at hdet; exact hB hdet.symm
  refine ⟨hJ,?_⟩
  have hh : Real.log |B.det|=Real.log |J.det|+Real.log |(D : E →L[ℝ] E).det| := by
    rw [← hdet,abs_mul,Real.log_mul (abs_ne_zero.mpr hJ) (abs_ne_zero.mpr hD)]
  linarith

/-- Exact weak Hessian equation for a convex-gradient transport between positive
exponential densities. No smoothness or Lipschitz assumption on that gradient
is made. -/
theorem ae_hessian_equation {φ U V : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (hφ : Continuous φ) (hU : Measurable U) (hV : Measurable V)
    (hlaw : Measure.map (gradient φ)
      (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))) =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x))),
      DifferentiableAt ℝ φ x ∧
      HasFDerivWithinAt (gradient φ) (hessian φ x) {y | DifferentiableAt ℝ φ y} x ∧
      (hessian φ x).IsPositive ∧ (hessian φ x).det ≠ 0 ∧
      Real.log |(hessian φ x).det|=V (gradient φ x)-U x := by
  let μ := volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hae : ∀ᵐ x ∂volume, DifferentiableAt ℝ φ x :=
    Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hc volume
  obtain ⟨x₀,hx₀⟩ := hae.exists
  obtain ⟨R,hR,hS,_,hrecover,hmin⟩ := MoreauResolvent.exists_resolvent hc hφ
    (convex_gradient_tangent hc hx₀)
  obtain ⟨Q,W,hCQ,hQ,hCW,hW,hgQ,hgW⟩ := MoreauResolvent.resolvent_potentials hc hmin
  let S : E → E := fun z => z-R z
  let G : E → E := fun x => x+gradient φ x
  have hG : Measurable G := measurable_id.add
    (Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient φ)
  let η := Measure.map G μ
  have hpointR (x) (hx : DifferentiableAt ℝ φ x) : R (G x)=x :=
    hrecover x (gradient φ x) (convex_gradient_tangent hc hx)
  have hid : ∀ᵐ x ∂μ, R (G x)=x := by
    filter_upwards [hμ.ae_le hae] with x hx
    exact hpointR x hx
  have hmapR : Measure.map R η=μ := by
    rw [show η=Measure.map G μ from rfl,Measure.map_map hR.continuous.measurable hG]
    exact (Measure.map_congr hid).trans Measure.map_id
  have hmapS : Measure.map S η=volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) := by
    rw [show η=Measure.map G μ from rfl,Measure.map_map hS.continuous.measurable hG]
    calc
      Measure.map (S ∘ G) μ=Measure.map (gradient φ) μ := by
        apply Measure.map_congr
        filter_upwards [hid] with x hx
        simp only [Function.comp_apply,S,G,hx,add_sub_cancel_left]
      _ = _ := hlaw
  have hweak := MintyEquation.ae_equation hR hS hQ hW hCQ hCW (funext hgQ) (funext hgW)
    (show ∀ z, R z+S z=z by intro z; dsimp [S]; abel) hU hV hmapR hmapS
  have hpull := ae_of_ae_map hG.aemeasurable hweak
  filter_upwards [hμ.ae_le hae,hpull] with x hx hdx
  rcases hdx with ⟨hdR,hdS,hpR,hpS,hnR,hnS,hsum,hlog⟩
  have hker : LinearMap.ker (fderiv ℝ R (G x)).toLinearMap=⊥ := by
    by_contra h
    exact hnR (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  let D : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (fderiv ℝ R (G x)).toLinearMap
    (LinearMap.ker_eq_bot.mp hker)).toContinuousLinearEquiv
  have hD : HasFDerivAt R (D : E →L[ℝ] E) (G x) := hdR.hasFDerivAt
  have hderiv := ConvexHessianWithin.derivative_of_resolvent hc hφ hpointR hx D hD
  have he : hessian φ x=(D.symm : E →L[ℝ] E)-ContinuousLinearMap.id ℝ E :=
    hderiv.fderivWithin (uniqueDiffWithinAt_differentiability_set hc x)
  have hpositive : (hessian φ x).IsPositive := by
    rw [he]
    exact WeakHessian.inverse_sub_id_positive D hpR.isSymmetric
      (WeakHessian.derivative_firm (MoreauResolvent.proximal_firm hc hmin) hD)
  have halg := inverse_hessian_algebra D hsum hnS
  refine ⟨hx,he.symm ▸ hderiv,hpositive,he ▸ halg.1,?_⟩
  rw [he,halg.2]
  change Real.log |(fderiv ℝ S (G x)).det|-Real.log |(fderiv ℝ R (G x)).det| = _
  rw [hlog,hpointR x hx]
  simp only [S,G,hpointR x hx,add_sub_cancel_left]

/-- Positive exponential source densities make the same weak equation valid
Lebesgue almost everywhere. -/
theorem ae_hessian_equation_volume {φ U V : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (hφ : Continuous φ) (hU : Measurable U) (hV : Measurable V)
    (hlaw : Measure.map (gradient φ)
      (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))) =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ φ x ∧
      HasFDerivWithinAt (gradient φ) (hessian φ x) {y | DifferentiableAt ℝ φ y} x ∧
      (hessian φ x).IsPositive ∧ (hessian φ x).det ≠ 0 ∧
      Real.log |(hessian φ x).det|=V (gradient φ x)-U x := by
  have hρ : Measurable (fun x => ENNReal.ofReal (Real.exp (-U x))) :=
    hU.neg.exp.ennreal_ofReal
  have hh := (ae_withDensity_iff hρ).mp (ae_hessian_equation hc hφ hU hV hlaw)
  filter_upwards [hh] with x hx
  exact hx (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))

/-- A Borel conull domain on which the weak Hessian equation holds pointwise.
The derivative is taken within this same domain, as needed by the area formula. -/
theorem exists_measurable_hessian_domain {φ U V : E → ℝ} (hc : ConvexOn ℝ univ φ)
    (hφ : Continuous φ) (hU : Measurable U) (hV : Measurable V)
    (hlaw : Measure.map (gradient φ)
      (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))) =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    ∃ D : Set E, MeasurableSet D ∧ volume Dᶜ=0 ∧
      ∀ x ∈ D, DifferentiableAt ℝ φ x ∧
        HasFDerivWithinAt (gradient φ) (hessian φ x) D x ∧
        (hessian φ x).IsPositive ∧ (hessian φ x).det ≠ 0 ∧
        Real.log |(hessian φ x).det|=V (gradient φ x)-U x := by
  have hae := ae_hessian_equation_volume hc hφ hU hV hlaw
  obtain ⟨D,hD,hm,hde⟩ :=
    (NullMeasurableSet.of_compl (NullMeasurableSet.of_null hae)).exists_measurable_subset_ae_eq
  have haD : ∀ᵐ x ∂volume, x ∈ D := by
    filter_upwards [hae,hde] with x hx he
    exact he.mpr hx
  refine ⟨D,hm,haD,?_⟩
  intro x hx
  have hh := hD hx
  exact ⟨hh.1,hh.2.1.mono (fun y hy => (hD hy).1),hh.2.2⟩

end Submission.Obl.Root.ConvexHessianEquation
