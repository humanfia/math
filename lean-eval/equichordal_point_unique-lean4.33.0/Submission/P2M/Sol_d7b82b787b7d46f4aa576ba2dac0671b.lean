import Submission.P2M.Context_8c5f6ef478e440f19164e1987e2bf86e
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_exists_primitive_image_chart
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_image_germ_lift_of_locally_injective
import Mathlib.Analysis.Complex.OpenMapping
                                                                                
                                                                                      
                                           

open Geometry.Equichordal Topology Filter Metric Set

-- The scalar parameter preserves full neighborhood filters, including at ramification points.
theorem _root_.P2M_Sol_d7b82b787b7d46f4aa576ba2dac0671b.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → E) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnon : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ r > 0, ∃ ψ : ℂ → E, ∃ h : ℂ → ℂ, ∃ U : Set ℂ,
      IsOpen U ∧ a ∈ U ∧
      AnalyticOnNhd ℂ ψ (closedBall 0 r) ∧ InjOn ψ (closedBall 0 r) ∧
      ψ 0 = f a ∧ h a = 0 ∧ AnalyticOnNhd ℂ h U ∧ MapsTo h U (ball 0 r) ∧
      (∀ z ∈ U, f z = ψ (h z)) ∧
      (∀ z ∈ U, Filter.map h (𝓝 z) = 𝓝 (h z)) ∧
      (∀ z ∈ U, Filter.map f (𝓝 z) = Filter.map ψ (𝓝 (h z))) := by
  obtain ⟨r, hr, ψ, hψ, hemb, hψ0, hgerm, _⟩ :=
    analyticAt_exists_primitive_image_chart f a hf hnon
  have hinj : InjOn ψ (closedBall 0 r) := by
    intro z hz w hw heq
    exact congrArg Subtype.val (hemb.injective (show ψ (⟨z, hz⟩ : closedBall (0 : ℂ) r) =
      ψ (⟨w, hw⟩ : closedBall (0 : ℂ) r) from heq))
  obtain ⟨h, hha, hh, hfactor, _⟩ :=
    analytic_image_germ_lift_of_locally_injective f ψ a 0 hf
      (hψ 0 (mem_closedBall_self hr.le)) (closedBall 0 r)
      (closedBall_mem_nhds 0 hr) hinj hψ0.symm (le_of_eq hgerm.symm)
  have hhnon : ¬ ∀ᶠ z in 𝓝 a, h z = h a := by
    intro hc
    apply hnon
    filter_upwards [hc, hfactor] with z hz heq
    simpa only [Function.comp_apply, hz, hha, hψ0] using heq.symm
  have hev : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ h z ∧ f z = ψ (h z) ∧ h z ∈ ball 0 r := by
    filter_upwards [(isOpen_analyticAt ℂ h).eventually_mem hh, hfactor,
      hh.continuousAt (by simpa [hha] using ball_mem_nhds (0 : ℂ) hr)] with z hz heq hm
    exact ⟨hz, heq.symm, hm⟩
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hev
  let U := ball a s
  have haU : a ∈ U := mem_ball_self hs
  have hhU : AnalyticOnNhd ℂ h U := fun z hz => (hsub hz).1
  have hopen : ∀ z ∈ U, Filter.map h (𝓝 z) = 𝓝 (h z) := by
    intro z hz
    apply le_antisymm (hhU z hz).continuousAt
    apply (hhU z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro hc
    have hall := hhU.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball a s).isPreconnected hz hc
    apply hhnon
    filter_upwards [isOpen_ball.mem_nhds haU] with w hw
    exact (hall hw).trans (hall haU).symm
  refine ⟨r, hr, ψ, h, U, isOpen_ball, haU, hψ, hinj, hψ0, hha, hhU,
    (fun z hz => (hsub hz).2.2), (fun z hz => (hsub hz).2.1), hopen, ?_⟩
  intro z hz
  have heq : f =ᶠ[𝓝 z] ψ ∘ h := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hsub hw).2.1
  rw [Filter.map_congr heq, ← Filter.map_map, hopen z hz]

