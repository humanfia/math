import Submission.P2M.Sol_073317e8a38f4c88a7090f4f233be3bf
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Set.Card

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_binomial_curve_normalization_lift (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a)
    (hrel : ∀ᶠ z in 𝓝 a, (q z).1 ^ n = (q z).2 ^ m) :
    let d := m.gcd n
    ∃ (α : ℂ) (t : ℂ → ℂ), α ^ n = 1 ∧ AnalyticAt ℂ t a ∧
      (∀ᶠ z in 𝓝 a, q z = (α * t z ^ (m / d), t z ^ (n / d))) ∧
      (∀ r : ℂ → ℂ,
        (∀ᶠ z in 𝓝 a, q z = (α * r z ^ (m / d), r z ^ (n / d))) →
        ∀ᶠ z in 𝓝 a, r z = t z) ∧
      ((¬ ∀ᶠ z in 𝓝 a, q z = 0) → ∀ (β : ℂ) (r : ℂ → ℂ),
        (∀ᶠ z in 𝓝 a, q z = (β * r z ^ (m / d), r z ^ (n / d))) →
        β ^ (n / d) = α ^ (n / d)) := by
  first
    | (revert m n hm hn q a hq hrel; exact @_root_.P2M_Sol_073317e8a38f4c88a7090f4f233be3bf.solution)
    | (revert m n hm hn q a hq hrel; exact no_implicit_lambda% _root_.P2M_Sol_073317e8a38f4c88a7090f4f233be3bf.solution)
    | (revert m n hm hn q a hq hrel; exact _root_.P2M_Sol_073317e8a38f4c88a7090f4f233be3bf.solution)
    | (apply _root_.P2M_Sol_073317e8a38f4c88a7090f4f233be3bf.solution <;> assumption)
    | exact _root_.P2M_Sol_073317e8a38f4c88a7090f4f233be3bf.solution
    | (intros; apply _root_.P2M_Sol_073317e8a38f4c88a7090f4f233be3bf.solution <;> assumption)
