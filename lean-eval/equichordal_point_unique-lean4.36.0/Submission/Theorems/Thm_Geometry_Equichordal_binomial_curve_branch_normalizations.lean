import Submission.P2M.Sol_c47fc34efbf44b7fa0f96bc40e473b02
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Set.Card

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.binomial_curve_branch_normalizations (m n d : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hcop : m.Coprime n) :
    let R : Set ℂ := {ζ | ζ ^ d = 1}
    let B : ℂ → Set (ℂ × ℂ) := fun ζ => {p | p.1 ^ n = ζ * p.2 ^ m}
    R.Finite ∧ R.ncard = d ∧
      {p : ℂ × ℂ | p.1 ^ (n * d) = p.2 ^ (m * d)} = (⋃ ζ ∈ R, B ζ) ∧
      (∀ ζ ∈ R, ∃ α : ℂ, α ^ n = ζ ∧
        AnalyticOnNhd ℂ (fun t : ℂ => (α * t ^ m, t ^ n)) univ ∧
        IsClosedEmbedding (fun t : ℂ => (α * t ^ m, t ^ n)) ∧
        range (fun t : ℂ => (α * t ^ m, t ^ n)) = B ζ ∧
        ∃ e : ℂ ≃ₜ B ζ, ∀ t, (e t).val = (α * t ^ m, t ^ n)) ∧
      (∀ ζ ∈ R, ∀ η ∈ R, ζ ≠ η → B ζ ∩ B η = {0}) ∧
      (B '' R).ncard = d := by
  first
    | (revert m n d hm hn hd hcop; exact @_root_.P2M_Sol_c47fc34efbf44b7fa0f96bc40e473b02.solution)
    | (revert m n d hm hn hd hcop; exact no_implicit_lambda% _root_.P2M_Sol_c47fc34efbf44b7fa0f96bc40e473b02.solution)
    | (revert m n d hm hn hd hcop; exact _root_.P2M_Sol_c47fc34efbf44b7fa0f96bc40e473b02.solution)
    | (apply _root_.P2M_Sol_c47fc34efbf44b7fa0f96bc40e473b02.solution <;> assumption)
    | exact _root_.P2M_Sol_c47fc34efbf44b7fa0f96bc40e473b02.solution
    | (intros; apply _root_.P2M_Sol_c47fc34efbf44b7fa0f96bc40e473b02.solution <;> assumption)
