import Submission.P2M.Sol_bd370843e9ba4df68d380a456af4ee35
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Maps.Proper.Basic

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.binomial_curve_finite_normalization (m n d : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hcop : m.Coprime n) :
    let R : Set ℂ := {ζ | ζ ^ d = 1}
    R.Finite ∧ R.ncard = d ∧
      ∃ α : R → ℂ, (∀ ζ, α ζ ^ n = ζ.val) ∧
        let ν : R × ℂ → ℂ × ℂ := fun q => (α q.1 * q.2 ^ m, q.2 ^ n)
        (∀ ζ, AnalyticOnNhd ℂ (fun t : ℂ => ν (ζ, t)) univ) ∧
        IsProperMap ν ∧
        range ν = {p : ℂ × ℂ | p.1 ^ (n * d) = p.2 ^ (m * d)} ∧
        (∀ p, (ν ⁻¹' {p}).Finite) ∧
        ν ⁻¹' {0} = {q | q.2 = 0} ∧
        (ν ⁻¹' {0}).ncard = d ∧
        ∀ p : ℂ × ℂ, p.1 ^ (n * d) = p.2 ^ (m * d) → p ≠ 0 →
          ∃! q : R × ℂ, ν q = p := by
  first
    | (revert m n d hm hn hd hcop; exact @_root_.P2M_Sol_bd370843e9ba4df68d380a456af4ee35.solution)
    | (revert m n d hm hn hd hcop; exact no_implicit_lambda% _root_.P2M_Sol_bd370843e9ba4df68d380a456af4ee35.solution)
    | (revert m n d hm hn hd hcop; exact _root_.P2M_Sol_bd370843e9ba4df68d380a456af4ee35.solution)
    | (apply _root_.P2M_Sol_bd370843e9ba4df68d380a456af4ee35.solution <;> assumption)
    | exact _root_.P2M_Sol_bd370843e9ba4df68d380a456af4ee35.solution
    | (intros; apply _root_.P2M_Sol_bd370843e9ba4df68d380a456af4ee35.solution <;> assumption)
