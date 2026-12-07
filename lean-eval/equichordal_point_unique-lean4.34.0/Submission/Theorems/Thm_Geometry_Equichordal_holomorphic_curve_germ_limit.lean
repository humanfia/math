import Submission.P2M.Sol_adbccabc86f54bc6a179afb2d8ef8ce6
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_curve_germ_limit {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (a b : ℂ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (hnf : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hng : ¬ ∀ᶠ z in 𝓝 b, g z = g b)
    (l : Filter ι) [l.NeBot] (u v : ι → ℂ)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hrel : ∀ᶠ i in l, f (u i) = g (v i) ∧
      Filter.map f (𝓝 (u i)) = Filter.map g (𝓝 (v i))) :
    f a = g b ∧ Filter.map f (𝓝 a) = Filter.map g (𝓝 b) := by
  first
    | (revert E ι f g a b hf hg hnf hng l u v hu hv hrel; exact @_root_.P2M_Sol_adbccabc86f54bc6a179afb2d8ef8ce6.solution)
    | (revert E ι f g a b hf hg hnf hng l u v hu hv hrel; exact no_implicit_lambda% _root_.P2M_Sol_adbccabc86f54bc6a179afb2d8ef8ce6.solution)
    | (revert E ι f g a b hf hg hnf hng l u v hu hv hrel; exact _root_.P2M_Sol_adbccabc86f54bc6a179afb2d8ef8ce6.solution)
    | (apply _root_.P2M_Sol_adbccabc86f54bc6a179afb2d8ef8ce6.solution <;> assumption)
    | exact _root_.P2M_Sol_adbccabc86f54bc6a179afb2d8ef8ce6.solution
    | (intros; apply _root_.P2M_Sol_adbccabc86f54bc6a179afb2d8ef8ce6.solution <;> assumption)
