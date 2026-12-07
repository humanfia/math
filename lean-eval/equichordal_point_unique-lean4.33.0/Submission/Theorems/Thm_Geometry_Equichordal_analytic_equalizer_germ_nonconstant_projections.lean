import Submission.P2M.Sol_f6ac30624d834be5bb507526a66b02b5
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Set.Card

open Set Filter Topology

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_equalizer_germ_nonconstant_projections {E : Type*} (f g : ℂ → E) (q : ℂ → ℂ × ℂ) (a : ℂ)
    (hq : AnalyticAt ℂ q a)
    (hfn : ¬ ∀ᶠ z in 𝓝 (q a).1, f z = f (q a).1)
    (hgn : ¬ ∀ᶠ z in 𝓝 (q a).2, g z = g (q a).2)
    (hqn : ¬ ∀ᶠ z in 𝓝 a, q z = q a)
    (hrel : ∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) :
    (¬ ∀ᶠ z in 𝓝 a, (q z).1 = (q a).1) ∧
      (¬ ∀ᶠ z in 𝓝 a, (q z).2 = (q a).2) ∧
      Filter.map f (𝓝 (q a).1) = Filter.map g (𝓝 (q a).2) := by
  first
    | (revert E f g q a hq hfn hgn hqn hrel; exact @_root_.P2M_Sol_f6ac30624d834be5bb507526a66b02b5.solution)
    | (revert E f g q a hq hfn hgn hqn hrel; exact no_implicit_lambda% _root_.P2M_Sol_f6ac30624d834be5bb507526a66b02b5.solution)
    | (revert E f g q a hq hfn hgn hqn hrel; exact _root_.P2M_Sol_f6ac30624d834be5bb507526a66b02b5.solution)
    | (apply _root_.P2M_Sol_f6ac30624d834be5bb507526a66b02b5.solution <;> assumption)
    | exact _root_.P2M_Sol_f6ac30624d834be5bb507526a66b02b5.solution
    | (intros; apply _root_.P2M_Sol_f6ac30624d834be5bb507526a66b02b5.solution <;> assumption)
