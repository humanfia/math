import Submission.P2M.Context_0d497be2632f48ebb9408adcd69b6106
import Submission.Theorems.Thm_Geometry_Equichordal_continuous_germ_lift_of_compact_injective
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_of_continuous_germ_of_analytic_comp
                                                                                  
                                                                                       

open Geometry.Equichordal Topology Filter Metric Set

theorem _root_.P2M_Sol_8cb23e7c98734107a4c32824cb11feca.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f g : ℂ → E) (a b : ℂ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (U : Set ℂ) (hU : U ∈ 𝓝 b) (hginj : InjOn g U)
    (hcenter : f a = g b) (himage : Filter.map f (𝓝 a) ≤ Filter.map g (𝓝 b)) :
    ∃ h : ℂ → ℂ, h a = b ∧ AnalyticAt ℂ h a ∧
      (g ∘ h =ᶠ[𝓝 a] f) ∧
      ∀ k : ℂ → ℂ, k a = b → ContinuousAt k a →
        (g ∘ k =ᶠ[𝓝 a] f) → k =ᶠ[𝓝 a] h := by
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hg.eventually_analyticAt)
  let K : Set ℂ := closedBall b (r / 2)
  have hKr : K ⊆ ball b r := closedBall_subset_ball (half_lt_self hr)
  have hKb : K ∈ 𝓝 b := closedBall_mem_nhds b (half_pos hr)
  have hKU : K ⊆ U := fun z hz => (hrsub (hKr hz)).1
  have hgK : ContinuousOn g K := fun z hz =>
    ((hrsub (hKr hz)).2).continuousAt.continuousWithinAt
  obtain ⟨h, hh0, hhc, hheq, huniq⟩ :=
    continuous_germ_lift_of_compact_injective f g a b K (isCompact_closedBall _ _)
      hKb hgK (hginj.mono hKU)
      (hf.eventually_analyticAt.mono fun _ hx => hx.continuousAt) hcenter himage
  have hgn : ¬ ∀ᶠ w in 𝓝 b, g w = g b := by
    intro hc
    have hne : ∀ᶠ w in 𝓝[≠] b, w ≠ b := self_mem_nhdsWithin
    have hboth : ∀ᶠ w in 𝓝 b, w ∈ U ∧ g w = g b := by
      filter_upwards [hU, hc] with w hw hc
      exact ⟨hw, hc⟩
    obtain ⟨w, ⟨hwU, hwg⟩, hwne⟩ :=
      ((hboth.filter_mono nhdsWithin_le_nhds).and hne).exists
    exact hwne (hginj hwU (mem_of_mem_nhds hU) hwg)
  have hha : AnalyticAt ℂ h a :=
    analyticAt_of_continuous_germ_of_analytic_comp g h a
      (by simpa only [hh0] using hg) (by simpa only [hh0] using hgn)
      hhc (hf.congr hheq.symm)
  exact ⟨h, hh0, hha, hheq, huniq⟩

