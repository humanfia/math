import Submission.P2M.Context_394bf7e7af2e4268b855f143f3f78e08
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_image_germ_lift_of_locally_injective
import Mathlib.Analysis.Complex.OpenMapping
                                                                                      
                                           

open Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_f2c007ed9e27452da59effb0c9a2bdb9.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f g : ℂ → E) (a b : ℂ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (hnon : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (U V : Set ℂ) (hU : U ∈ 𝓝 a) (hV : V ∈ 𝓝 b)
    (hginj : InjOn g V) (hcenter : f a = g b)
    (himage : Filter.map f (𝓝 a) ≤ Filter.map g (𝓝 b)) :
    ∃ r > 0, ∃ h : ℂ → ℂ,
      ball a r ⊆ U ∧ h a = b ∧ AnalyticOnNhd ℂ h (ball a r) ∧
      MapsTo h (ball a r) V ∧
      (∀ z ∈ ball a r, g (h z) = f z) ∧
      (∀ z ∈ ball a r, Filter.map h (𝓝 z) = 𝓝 (h z)) ∧
      (∀ z ∈ ball a r, Filter.map f (𝓝 z) = Filter.map g (𝓝 (h z))) ∧
      ∀ k : ℂ → ℂ, k a = b → ContinuousAt k a →
        (g ∘ k =ᶠ[𝓝 a] f) → k =ᶠ[𝓝 a] h := by
  obtain ⟨h, hab, hha, hfactor, huniq⟩ :=
    analytic_image_germ_lift_of_locally_injective f g a b hf hg V hV hginj hcenter himage
  have hnear : ∀ᶠ z in 𝓝 a, z ∈ U ∧ AnalyticAt ℂ h z ∧ h z ∈ V ∧ g (h z) = f z := by
    have hhV : ∀ᶠ z in 𝓝 a, h z ∈ V := hha.continuousAt (hab.symm ▸ hV)
    filter_upwards [hU, hha.eventually_analyticAt, hhV, hfactor] with z hz hzA hzV hzf
    exact ⟨hz, hzA, hzV, hzf⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have han : AnalyticOnNhd ℂ h (ball a r) := fun z hz => (hball hz).2.1
  have hnc : ∀ z ∈ ball a r, ¬ ∀ᶠ w in 𝓝 z, h w = h z := by
    intro z hz hconst
    have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball a r).isPreconnected hz hconst
    apply hnon
    filter_upwards [ball_mem_nhds a hr] with w hw
    calc
      f w = g (h w) := (hball hw).2.2.2.symm
      _ = g (h a) := congrArg g ((heq hw).trans (heq (mem_ball_self hr)).symm)
      _ = f a := (hball (mem_ball_self hr)).2.2.2
  have hopen : ∀ z ∈ ball a r, Filter.map h (𝓝 z) = 𝓝 (h z) := by
    intro z hz
    exact le_antisymm (han z hz).continuousAt
      ((han z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left (hnc z hz))
  refine ⟨r, hr, h, fun z hz => (hball hz).1, hab, han,
    fun z hz => (hball hz).2.2.1, fun z hz => (hball hz).2.2.2, hopen, ?_, huniq⟩
  intro z hz
  have heq : f =ᶠ[𝓝 z] g ∘ h := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hball hw).2.2.2.symm
  rw [Filter.map_congr heq, ← Filter.map_map, hopen z hz]

