import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GraphContinuation
import Submission.LeanPool.JacobianDiffgeo.Surface.InverseFunction

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A locally injective holomorphic function on a Riemann surface has
nonzero manifold derivative. -/
theorem mfderiv_ne_zero_of_local_injectivity
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {p : X → ℂ} (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω p) {a : X}
    {N : Set X} (hN : N ∈ 𝓝 a) (hi : InjOn p N) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) p a ≠ 0 := by
  obtain ⟨U, hUN, hUo, haU⟩ := _root_.mem_nhds_iff.mp hN
  let e := chartAt ℂ a
  have has : a ∈ e.source := mem_chart_source ℂ a
  let W := e.target ∩ e.symm ⁻¹' U
  have hWo : IsOpen W := e.symm.continuousOn.isOpen_inter_preimage e.open_target hUo
  have haW : e a ∈ W := by
    refine ⟨e.map_source has, ?_⟩
    change e.symm (e a) ∈ U
    rw [e.left_inv has]
    exact haU
  have hpa : DifferentiableOn ℂ (p ∘ e.symm) W := by
    intro t ht
    have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm t :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) ht.1
    exact ((hp _).comp t hs).contDiffAt.differentiableAt (by simp) |>.differentiableWithinAt
  have hinj : InjOn (p ∘ e.symm) W := by
    intro s hs t ht he
    apply e.symm.injOn hs.1 ht.1
    exact hi (hUN hs.2) (hUN ht.2) he
  have hd : deriv (p ∘ e.symm) (e a) ≠ 0 := deriv_ne_zero_of_inj hWo hpa hinj haW
  apply (RS.mfderiv_ne_zero_iff_deriv_ne_zero ((hp a).mdifferentiableAt (by simp))).mpr
  exact hd

/-- First projection is one-to-one on the original graph piece of the
continuation surface. -/
theorem GraphContinuationData.first_injective_on_initial (D : GraphContinuationData) :
    InjOn (fun g : PowerCurveGerm => g.val.1.1) ((D.family 0).lift '' D.domain) := by
  rintro g ⟨s, hs, rfl⟩ h ⟨t, ht, rfl⟩ he
  have hst : s = t := by
    simpa only [D.family_lift_val 0 hs, D.family_lift_val 0 ht,
      datum, iterate_zero_apply] using he
  rw [hst]

/-- The first projection is unramified at the marked point of the initial graph. -/
theorem GraphContinuationData.mfderiv_first_ne_zero (D : GraphContinuationData) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun g : D.surface => g.val.val.1.1)
      (D.pointOf 0 D.point D.point_mem) ≠ 0 := by
  have hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun g : D.surface => g.val.val.1.1) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).contDiff.contMDiff.comp D.contMDiff_eval
  let A := (D.family 0).lift '' D.domain
  have hAo : IsOpen A := (D.family 0).isOpen_image_lift D.open_domain subset_rfl
  have haA : (D.pointOf 0 D.point D.point_mem).val ∈ A :=
    ⟨D.point, D.point_mem, rfl⟩
  have hN : (Subtype.val ⁻¹' A : Set D.surface) ∈ 𝓝 (D.pointOf 0 D.point D.point_mem) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hAo.mem_nhds haA)
  apply mfderiv_ne_zero_of_local_injectivity hp hN
  intro g hg h hh he
  exact Subtype.ext (D.first_injective_on_initial hg hh he)

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
