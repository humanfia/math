import Submission.P2M.Sol_78354fdac88a48c1bba173f6da531aa9
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Maps.Proper.Basic

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.binomial_curve_normalization_universal_lift (m n d : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hcop : m.Coprime n)
    (α : {ζ : ℂ | ζ ^ d = 1} → ℂ) (hα : ∀ ζ, α ζ ^ n = ζ.val)
    (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a)
    (hrel : ∀ᶠ z in 𝓝 a, (q z).1 ^ (n * d) = (q z).2 ^ (m * d)) :
    let R : Set ℂ := {ζ | ζ ^ d = 1}
    let ν : R × ℂ → ℂ × ℂ := fun p => (α p.1 * p.2 ^ m, p.2 ^ n)
    ∃ (ζ : R) (t : ℂ → ℂ), AnalyticAt ℂ t a ∧
      (∀ᶠ z in 𝓝 a, q z = ν (ζ, t z)) ∧
      (q a = 0 → t a = 0) ∧
      (∀ r : ℂ → ℂ, (∀ᶠ z in 𝓝 a, q z = ν (ζ, r z)) →
        ∀ᶠ z in 𝓝 a, r z = t z) ∧
      ((¬ ∀ᶠ z in 𝓝 a, q z = 0) →
        ∀ (η : R) (r : ℂ → ℂ), (∀ᶠ z in 𝓝 a, q z = ν (η, r z)) →
          η = ζ ∧ ∀ᶠ z in 𝓝 a, r z = t z) ∧
      ((¬ ∀ᶠ z in 𝓝 a, q z = 0) →
        ∀ k : ℂ → R × ℂ, ContinuousAt k a → (∀ᶠ z in 𝓝 a, q z = ν (k z)) →
          ∀ᶠ z in 𝓝 a, k z = (ζ, t z)) := by
  first
    | (revert m n d hm hn hd hcop α hα q a hq hrel; exact @_root_.P2M_Sol_78354fdac88a48c1bba173f6da531aa9.solution)
    | (revert m n d hm hn hd hcop α hα q a hq hrel; exact no_implicit_lambda% _root_.P2M_Sol_78354fdac88a48c1bba173f6da531aa9.solution)
    | (revert m n d hm hn hd hcop α hα q a hq hrel; exact _root_.P2M_Sol_78354fdac88a48c1bba173f6da531aa9.solution)
    | (apply _root_.P2M_Sol_78354fdac88a48c1bba173f6da531aa9.solution <;> assumption)
    | exact _root_.P2M_Sol_78354fdac88a48c1bba173f6da531aa9.solution
    | (intros; apply _root_.P2M_Sol_78354fdac88a48c1bba173f6da531aa9.solution <;> assumption)
