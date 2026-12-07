import Submission.P2M.Context_af94185ca97144d194776c9f815b2daa
import Submission.Definitions.Def_Geometry_Equichordal_HornRetractionData
import Submission.Theorems.Thm_Geometry_Equichordal_fixedLine_horn_forward_data
import Submission.Theorems.Thm_Geometry_Equichordal_fixedLine_horn_limit_data
import Submission.Theorems.Thm_Geometry_Equichordal_analyticOnNhd_and_fderiv_tendstoLocallyUniformlyOn
import Mathlib.Tactic
                                                              
                                                                    
                                                                  
                                                                                           
                     

open Topology Filter Metric Set

namespace Geometry.Equichordal

private theorem affineReflectHorizontal_continuous : Continuous affineReflectHorizontal := by
  unfold affineReflectHorizontal
  fun_prop

private theorem fixedLine_iterate_analytic
    (D : FixedLineHornData) (F : HornForwardData D) (n : ℕ) :
    AnalyticOnNhd ℂ (D.T^[n]) F.horn := by
  induction n with
  | zero =>
      change AnalyticOnNhd ℂ (fun x : (ℂ × ℂ) ↦ x) F.horn
      exact analyticOnNhd_id
  | succ n ih =>
      rw [Function.iterate_succ']
      exact D.analytic_T.comp ih
        (fun z hz ↦ F.horn_subset ((F.forward.iterate n) hz))


end Geometry.Equichordal

open Geometry.Equichordal

theorem _root_.P2M_Sol_c5e52bdd5c4341db9b30c7b9edd59082.solution
    (D : FixedLineHornData) : Nonempty (HornRetraction D) := by
  obtain ⟨F₀⟩ := fixedLine_horn_forward_data D
  obtain ⟨L, _⟩ := fixedLine_horn_limit_data D F₀
  let F := L.forwardData
  obtain ⟨hπAnalytic, hderivativeLimit⟩ :=
    analyticOnNhd_and_fderiv_tendstoLocallyUniformlyOn F.horn_open
      (fixedLine_iterate_analytic D F) L.iterate_uniform.tendstoLocallyUniformlyOn
  have haxisDerivative : ∀ x ∈ D.inner,
      (fderiv ℂ L.π ((x : ℂ), 0) (1, 0)).1 = 1 := by
    intro x hx
    let axis : ℂ →L[ℂ] (ℂ × ℂ) :=
      ContinuousLinearMap.inl ℂ ℂ ℂ
    let a : (ℂ × ℂ) := ((x : ℂ), 0)
    have haHorn : a ∈ F.horn := by
      exact F.inner_axis_subset x hx
    have heventHorn : ∀ᶠ t : ℂ in 𝓝 (x : ℂ), axis t ∈ F.horn := by
      have hopen : IsOpen (axis ⁻¹' F.horn) :=
        F.horn_open.preimage axis.continuous
      have hmem : (x : ℂ) ∈ axis ⁻¹' F.horn := by
        simpa [axis, a] using haHorn
      exact hopen.mem_nhds hmem
    have heventEq : (L.π ∘ axis) =ᶠ[𝓝 (x : ℂ)] axis := by
      filter_upwards [heventHorn] with t ht
      simpa [Function.comp_apply, axis] using
        L.π_axis_projection (axis t) ht
    have hcomp : HasFDerivAt (L.π ∘ axis)
        (((fderiv ℂ L.π a)).comp axis) (x : ℂ) := by
      exact (hπAnalytic a haHorn).differentiableAt.hasFDerivAt.comp (x : ℂ) axis.hasFDerivAt
    have haxisWithDerivative : HasFDerivAt axis
        (((fderiv ℂ L.π a)).comp axis) (x : ℂ) :=
      hcomp.congr_of_eventuallyEq heventEq.symm
    have hcompEq : ((fderiv ℂ L.π a)).comp axis = axis := by
      rw [← haxisWithDerivative.fderiv, axis.hasFDerivAt.fderiv]
    have hhorizontal : (fderiv ℂ L.π a) (1, 0) = (1, 0) := by
      change (fderiv ℂ L.π a) (axis 1) = axis 1
      rw [← ContinuousLinearMap.comp_apply, hcompEq]
    simpa [a] using congrArg Prod.fst hhorizontal
  have hπReflection : ∀ z ∈ F.horn,
      L.π (affineReflectHorizontal z) =
        affineReflectHorizontal (L.π z) := by
    intro z hz
    have hreflectIter : ∀ n : ℕ,
        (D.T^[n]) (affineReflectHorizontal z) =
          affineReflectHorizontal ((D.T^[n]) z) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          have hn : (D.T^[n]) z ∈ F.horn := (F.forward.iterate n) hz
          simpa [affineReflectHorizontal] using
            D.reflection ((D.T^[n]) z) (F.horn_subset hn)
    have hleft := L.iterate_limit (affineReflectHorizontal z)
      (F.reflection hz)
    have hright : Tendsto
        (fun n : ℕ => affineReflectHorizontal ((D.T^[n]) z)) atTop
        (𝓝 (affineReflectHorizontal (L.π z))) :=
      affineReflectHorizontal_continuous.continuousAt.tendsto.comp
        (L.iterate_limit z hz)
    exact tendsto_nhds_unique hleft
      (hright.congr' (Eventually.of_forall fun n => (hreflectIter n).symm))
  exact ⟨{
    horn := F.horn
    horn_open := F.horn_open
    horn_subset := F.horn_subset
    inner_axis_subset := F.inner_axis_subset
    horn_reflection := F.reflection
    forward := F.forward
    π := L.π
    π_differentiable := hπAnalytic.differentiableOn
    π_analytic := hπAnalytic
    π_second_zero := L.π_second_zero
    π_axis := L.π_axis
    π_invariant := L.π_invariant
    π_reflection := hπReflection
    iterate_limit := L.iterate_limit
    normal_geometric := F.normal_geometric
    derivative_limit := hderivativeLimit
    axis_derivative := haxisDerivative }⟩

