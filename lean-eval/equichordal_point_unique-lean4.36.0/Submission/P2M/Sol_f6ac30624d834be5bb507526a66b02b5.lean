import Submission.P2M.Context_f3b495fc82a34215a588dbd8e073101e
import Mathlib.Analysis.Complex.OpenMapping
                                           

open Set Filter Topology

theorem _root_.P2M_Sol_f6ac30624d834be5bb507526a66b02b5.solution {E : Type*} (f g : ℂ → E) (q : ℂ → ℂ × ℂ) (a : ℂ)
    (hq : AnalyticAt ℂ q a)
    (hfn : ¬ ∀ᶠ z in 𝓝 (q a).1, f z = f (q a).1)
    (hgn : ¬ ∀ᶠ z in 𝓝 (q a).2, g z = g (q a).2)
    (hqn : ¬ ∀ᶠ z in 𝓝 a, q z = q a)
    (hrel : ∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) :
    (¬ ∀ᶠ z in 𝓝 a, (q z).1 = (q a).1) ∧
      (¬ ∀ᶠ z in 𝓝 a, (q z).2 = (q a).2) ∧
      Filter.map f (𝓝 (q a).1) = Filter.map g (𝓝 (q a).2) := by
  have hu : AnalyticAt ℂ (fun z => (q z).1) a := analyticAt_fst.comp hq
  have hv : AnalyticAt ℂ (fun z => (q z).2) a := analyticAt_snd.comp hq
  have hnon₁ : ¬ ∀ᶠ z in 𝓝 a, (q z).1 = (q a).1 := by
    intro hc₁
    have hnon₂ : ¬ ∀ᶠ z in 𝓝 a, (q z).2 = (q a).2 := by
      intro hc₂
      apply hqn
      filter_upwards [hc₁, hc₂] with z hz₁ hz₂
      exact Prod.ext hz₁ hz₂
    have hm : Filter.map (fun z => (q z).2) (𝓝 a) = 𝓝 (q a).2 :=
      le_antisymm hv.continuousAt
        (hv.eventually_constant_or_nhds_le_map_nhds.resolve_left hnon₂)
    apply hgn
    rw [← hm]
    change ∀ᶠ z in 𝓝 a, g (q z).2 = g (q a).2
    filter_upwards [hc₁, hrel] with z hzc hzr
    rw [← hzr, hzc, hrel.self_of_nhds]
  have hnon₂ : ¬ ∀ᶠ z in 𝓝 a, (q z).2 = (q a).2 := by
    intro hc₂
    have hm : Filter.map (fun z => (q z).1) (𝓝 a) = 𝓝 (q a).1 :=
      le_antisymm hu.continuousAt
        (hu.eventually_constant_or_nhds_le_map_nhds.resolve_left hnon₁)
    apply hfn
    rw [← hm]
    change ∀ᶠ z in 𝓝 a, f (q z).1 = f (q a).1
    filter_upwards [hc₂, hrel] with z hzc hzr
    rw [hzr, hzc, hrel.self_of_nhds]
  refine ⟨hnon₁, hnon₂, ?_⟩
  have hm₁ : Filter.map (fun z => (q z).1) (𝓝 a) = 𝓝 (q a).1 :=
    le_antisymm hu.continuousAt
      (hu.eventually_constant_or_nhds_le_map_nhds.resolve_left hnon₁)
  have hm₂ : Filter.map (fun z => (q z).2) (𝓝 a) = 𝓝 (q a).2 :=
    le_antisymm hv.continuousAt
      (hv.eventually_constant_or_nhds_le_map_nhds.resolve_left hnon₂)
  rw [← hm₁, ← hm₂, Filter.map_map, Filter.map_map]
  exact Filter.map_congr hrel

