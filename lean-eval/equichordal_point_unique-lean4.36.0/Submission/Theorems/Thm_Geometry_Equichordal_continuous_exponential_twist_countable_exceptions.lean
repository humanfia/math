import Submission.P2M.Sol_a717ece9c6604e00a67c0ca5b0161ff1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Topology.Bases

open Set Filter Topology TopologicalSpace
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.continuous_exponential_twist_countable_exceptions {M : Type*} [TopologicalSpace M] [SeparableSpace M]
    (t f : M → ℂ) (ht : Continuous t)
    (htn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, t y = t x)
    (hfn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    {c : ℂ | ∃ x, ∀ᶠ y in 𝓝 x,
      Complex.exp (c * t y) * f y = Complex.exp (c * t x) * f x}.Countable ∧
    ∃ c : ℂ, ∀ x, ¬ ∀ᶠ y in 𝓝 x,
      Complex.exp (c * t y) * f y = Complex.exp (c * t x) * f x := by
  first
    | (revert M t f ht htn hfn; exact @_root_.P2M_Sol_a717ece9c6604e00a67c0ca5b0161ff1.solution)
    | (revert M t f ht htn hfn; exact no_implicit_lambda% _root_.P2M_Sol_a717ece9c6604e00a67c0ca5b0161ff1.solution)
    | (revert M t f ht htn hfn; exact _root_.P2M_Sol_a717ece9c6604e00a67c0ca5b0161ff1.solution)
    | (apply _root_.P2M_Sol_a717ece9c6604e00a67c0ca5b0161ff1.solution <;> assumption)
    | exact _root_.P2M_Sol_a717ece9c6604e00a67c0ca5b0161ff1.solution
    | (intros; apply _root_.P2M_Sol_a717ece9c6604e00a67c0ca5b0161ff1.solution <;> assumption)
