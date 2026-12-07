import Submission.P2M.Context_10761378b7524ce8bd921a3596899d5c
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_image_germ_exists_open_lift
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
                                                                             
                                                        

open Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_8f5b2307076d474b9f025f8c3a9b9ab1.solution {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f g : ℂ → M) (a b : ℂ) (c : OpenPartialHomeomorph M E)
    (hc : f a ∈ c.source) (hf : ContinuousAt f a) (hg : ContinuousAt g b)
    (hanf : AnalyticAt ℂ (c ∘ f) a) (hang : AnalyticAt ℂ (c ∘ g) b)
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
  have hfsource : ∀ᶠ z in 𝓝 a, f z ∈ c.source := hf (c.open_source.mem_nhds hc)
  have hgsource : ∀ᶠ z in 𝓝 b, g z ∈ c.source :=
    hg (c.open_source.mem_nhds (hcenter ▸ hc))
  have hnc : ¬ ∀ᶠ z in 𝓝 a, (c ∘ f) z = (c ∘ f) a := by
    intro hconst
    apply hnon
    filter_upwards [hfsource, hconst] with z hz heq
    exact c.injOn hz hc heq
  have hin : InjOn (c ∘ g) (V ∩ g ⁻¹' c.source) := by
    intro z hz w hw heq
    exact hginj hz.1 hw.1 (c.injOn hz.2 hw.2 heq)
  have hmap : Filter.map (c ∘ f) (𝓝 a) ≤ Filter.map (c ∘ g) (𝓝 b) := by
    rw [← Filter.map_map, ← Filter.map_map]
    exact Filter.map_mono himage
  obtain ⟨r, hr, h, hrU, hab, hha, hhV, hfactor, hopen, _, huniq⟩ :=
    analytic_image_germ_exists_open_lift (c ∘ f) (c ∘ g) a b hanf hang hnc
      (U ∩ f ⁻¹' c.source) (V ∩ g ⁻¹' c.source) (inter_mem hU hfsource)
      (inter_mem hV hgsource) hin (congrArg c hcenter) hmap
  have heq : ∀ z ∈ ball a r, g (h z) = f z := by
    intro z hz
    exact c.injOn (hhV hz).2 (hrU hz).2 (hfactor z hz)
  refine ⟨r, hr, h, fun z hz => (hrU hz).1, hab, hha,
    fun z hz => (hhV hz).1, heq, hopen, ?_, ?_⟩
  · intro z hz
    have hnear : f =ᶠ[𝓝 z] g ∘ h := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (heq w hw).symm
    rw [Filter.map_congr hnear, ← Filter.map_map, hopen z hz]
  · intro k hka hk hkg
    apply huniq k hka hk
    filter_upwards [hkg] with z hz
    exact congrArg c hz

