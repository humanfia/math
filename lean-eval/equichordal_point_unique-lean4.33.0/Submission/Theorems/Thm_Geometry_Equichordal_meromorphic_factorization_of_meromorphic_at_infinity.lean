import Submission.P2M.Sol_6546e2edb2c74cfeb24d0579f416ead4
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic
open Filter Topology Set Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.meromorphic_factorization_of_meromorphic_at_infinity (f : ℂ → ℂ) (hf : Meromorphic f)
    (hinf : MeromorphicAt (fun z => f z⁻¹) 0)
    (hne : ∃ a : ℂ, meromorphicOrderAt f a ≠ ⊤) :
    ∃ (S : Finset ℂ) (d : ℂ → ℤ) (c : ℂ), c ≠ 0 ∧
      (∀ a, d a = (MeromorphicOn.divisor f univ) a) ∧
      (∀ a, d a ≠ 0 ↔ a ∈ S) ∧
      f =ᶠ[cofinite] (fun z => c * ∏ a ∈ S, (z - a) ^ d a) := by
  first
    | (revert f hf hinf hne; exact @_root_.P2M_Sol_6546e2edb2c74cfeb24d0579f416ead4.solution)
    | (revert f hf hinf hne; exact no_implicit_lambda% _root_.P2M_Sol_6546e2edb2c74cfeb24d0579f416ead4.solution)
    | (revert f hf hinf hne; exact _root_.P2M_Sol_6546e2edb2c74cfeb24d0579f416ead4.solution)
    | (apply _root_.P2M_Sol_6546e2edb2c74cfeb24d0579f416ead4.solution <;> assumption)
    | exact _root_.P2M_Sol_6546e2edb2c74cfeb24d0579f416ead4.solution
    | (intros; apply _root_.P2M_Sol_6546e2edb2c74cfeb24d0579f416ead4.solution <;> assumption)
