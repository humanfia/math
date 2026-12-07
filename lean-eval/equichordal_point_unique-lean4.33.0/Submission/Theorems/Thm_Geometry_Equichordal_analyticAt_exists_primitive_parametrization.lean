import Submission.P2M.Sol_eca1ffb3a6f94e74bb87959a4d423c5b
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Separation.Hausdorff

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_exists_primitive_parametrization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∃ d : ℕ, 0 < d ∧ d ∣ analyticOrderNatAt (fun z => f z - f a) a ∧
      ∃ r > 0, ∃ φ : ℂ → ℂ, ∃ ψ : ℂ → E,
        AnalyticOnNhd ℂ φ (ball 0 r) ∧ InjOn φ (ball 0 r) ∧ φ 0 = a ∧
        Filter.map φ (𝓝 0) = 𝓝 a ∧ MapsTo φ (ball 0 r) V ∧
        AnalyticOnNhd ℂ ψ (ball 0 (r ^ d)) ∧ InjOn ψ (ball 0 (r ^ d)) ∧ ψ 0 = f a ∧
        (∀ z ∈ ball (0 : ℂ) r, f (φ z) = ψ (z ^ d)) ∧
        ψ '' ball 0 (r ^ d) = (fun z => f (φ z)) '' ball 0 r ∧
        Filter.map ψ (𝓝 0) = Filter.map f (𝓝 a) := by
  first
    | (revert E f a hf hnonconst V hV; exact @_root_.P2M_Sol_eca1ffb3a6f94e74bb87959a4d423c5b.solution)
    | (revert E f a hf hnonconst V hV; exact no_implicit_lambda% _root_.P2M_Sol_eca1ffb3a6f94e74bb87959a4d423c5b.solution)
    | (revert E f a hf hnonconst V hV; exact _root_.P2M_Sol_eca1ffb3a6f94e74bb87959a4d423c5b.solution)
    | (apply _root_.P2M_Sol_eca1ffb3a6f94e74bb87959a4d423c5b.solution <;> assumption)
    | exact _root_.P2M_Sol_eca1ffb3a6f94e74bb87959a4d423c5b.solution
    | (intros; apply _root_.P2M_Sol_eca1ffb3a6f94e74bb87959a4d423c5b.solution <;> assumption)
