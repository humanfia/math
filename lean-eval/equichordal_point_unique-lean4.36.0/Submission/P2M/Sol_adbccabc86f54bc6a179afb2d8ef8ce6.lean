import Submission.P2M.Context_92563dc4daf14994b671a45886e9958d
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_curve_germs_eq_or_isolated
                                                                               

open Geometry.Equichordal Topology Filter Set

theorem _root_.P2M_Sol_adbccabc86f54bc6a179afb2d8ef8ce6.solution {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (a b : ℂ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (hnf : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hng : ¬ ∀ᶠ z in 𝓝 b, g z = g b)
    (l : Filter ι) [l.NeBot] (u v : ι → ℂ)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hrel : ∀ᶠ i in l, f (u i) = g (v i) ∧
      Filter.map f (𝓝 (u i)) = Filter.map g (𝓝 (v i))) :
    f a = g b ∧ Filter.map f (𝓝 a) = Filter.map g (𝓝 b) := by
  have hbase : f a = g b :=
    tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt.tendsto.comp hu)
      (hg.continuousAt.tendsto.comp hv) (hrel.mono fun i hi => hi.1)
  refine ⟨hbase, ?_⟩
  rcases holomorphic_curve_germs_eq_or_isolated
    f g a b hf hg hnf hng hbase with heq | ⟨U, V, hU, haU, hV, hbV, hiso⟩
  · exact heq
  · have hUevent : ∀ᶠ i in l, u i ∈ U := hu (hU.mem_nhds haU)
    have hVevent : ∀ᶠ i in l, v i ∈ V := hv (hV.mem_nhds hbV)
    obtain ⟨i, hi, huU, hvV⟩ := (hrel.and (hUevent.and hVevent)).exists
    obtain ⟨hui, hvi⟩ := (hiso _ huU _ hvV).mp hi.1
    simpa only [hui, hvi] using hi.2

