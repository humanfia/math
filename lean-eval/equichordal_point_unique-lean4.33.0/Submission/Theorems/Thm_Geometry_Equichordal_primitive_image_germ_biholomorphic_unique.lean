import Submission.P2M.Sol_8c1c9247c9c74be89ab8d81a5291c971
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.primitive_image_germ_biholomorphic_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f g : ℂ → E) (a b : ℂ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (U V : Set ℂ) (hU : U ∈ 𝓝 a) (hV : V ∈ 𝓝 b)
    (hfinj : InjOn f U) (hginj : InjOn g V)
    (hcenter : f a = g b) (himage : Filter.map f (𝓝 a) = Filter.map g (𝓝 b)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      a ∈ e.source ∧ e.source ⊆ U ∧ e a = b ∧ e.target ⊆ V ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      (∀ z ∈ e.source, g (e z) = f z) ∧
      ∀ k : ℂ → ℂ, k a = b → ContinuousAt k a →
        (g ∘ k =ᶠ[𝓝 a] f) → k =ᶠ[𝓝 a] e := by
  first
    | (revert E f g a b hf hg U V hU hV hfinj hginj hcenter himage; exact @_root_.P2M_Sol_8c1c9247c9c74be89ab8d81a5291c971.solution)
    | (revert E f g a b hf hg U V hU hV hfinj hginj hcenter himage; exact no_implicit_lambda% _root_.P2M_Sol_8c1c9247c9c74be89ab8d81a5291c971.solution)
    | (revert E f g a b hf hg U V hU hV hfinj hginj hcenter himage; exact _root_.P2M_Sol_8c1c9247c9c74be89ab8d81a5291c971.solution)
    | (apply _root_.P2M_Sol_8c1c9247c9c74be89ab8d81a5291c971.solution <;> assumption)
    | exact _root_.P2M_Sol_8c1c9247c9c74be89ab8d81a5291c971.solution
    | (intros; apply _root_.P2M_Sol_8c1c9247c9c74be89ab8d81a5291c971.solution <;> assumption)
