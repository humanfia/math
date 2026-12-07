import Submission.P2M.Sol_65c2dd2bc9e44d5387dfc1fcfb2505c1
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic
open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.entire_nonvanishing_meromorphic_at_infinity_constant (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hzero : ∀ z, f z ≠ 0)
    (hinf : MeromorphicAt (fun z => f z⁻¹) 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, f z = c := by
  first
    | (revert f hf hzero hinf; exact @_root_.P2M_Sol_65c2dd2bc9e44d5387dfc1fcfb2505c1.solution)
    | (revert f hf hzero hinf; exact no_implicit_lambda% _root_.P2M_Sol_65c2dd2bc9e44d5387dfc1fcfb2505c1.solution)
    | (revert f hf hzero hinf; exact _root_.P2M_Sol_65c2dd2bc9e44d5387dfc1fcfb2505c1.solution)
    | (apply _root_.P2M_Sol_65c2dd2bc9e44d5387dfc1fcfb2505c1.solution <;> assumption)
    | exact _root_.P2M_Sol_65c2dd2bc9e44d5387dfc1fcfb2505c1.solution
    | (intros; apply _root_.P2M_Sol_65c2dd2bc9e44d5387dfc1fcfb2505c1.solution <;> assumption)
