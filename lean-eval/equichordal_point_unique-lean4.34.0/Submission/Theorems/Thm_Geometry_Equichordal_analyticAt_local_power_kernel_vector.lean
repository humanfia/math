import Submission.P2M.Sol_6a96a581a5ec4acca9abe3c0a0ba02d2
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_local_power_kernel_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∃ d : ℕ, 0 < d ∧ d ∣ analyticOrderNatAt (fun z => f z - f a) a ∧
      ∃ r > 0, ∃ φ : ℂ → ℂ,
        AnalyticOnNhd ℂ φ (ball 0 r) ∧ InjOn φ (ball 0 r) ∧ φ 0 = a ∧
        Filter.map φ (𝓝 0) = 𝓝 a ∧ MapsTo φ (ball 0 r) V ∧
        AnalyticOnNhd ℂ (fun z => f (φ z)) (ball 0 r) ∧
        (∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
          f (φ z) = f (φ w) ↔ z ^ d = w ^ d) := by
  first
    | (revert E f a hf hnonconst V hV; exact @_root_.P2M_Sol_6a96a581a5ec4acca9abe3c0a0ba02d2.solution)
    | (revert E f a hf hnonconst V hV; exact no_implicit_lambda% _root_.P2M_Sol_6a96a581a5ec4acca9abe3c0a0ba02d2.solution)
    | (revert E f a hf hnonconst V hV; exact _root_.P2M_Sol_6a96a581a5ec4acca9abe3c0a0ba02d2.solution)
    | (apply _root_.P2M_Sol_6a96a581a5ec4acca9abe3c0a0ba02d2.solution <;> assumption)
    | exact _root_.P2M_Sol_6a96a581a5ec4acca9abe3c0a0ba02d2.solution
    | (intros; apply _root_.P2M_Sol_6a96a581a5ec4acca9abe3c0a0ba02d2.solution <;> assumption)
