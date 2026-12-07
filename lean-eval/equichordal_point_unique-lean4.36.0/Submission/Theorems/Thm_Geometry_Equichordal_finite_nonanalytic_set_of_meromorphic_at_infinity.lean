import Submission.P2M.Sol_c931acb71a9f4ba5a572a3fac4505a8a
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic
open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.finite_nonanalytic_set_of_meromorphic_at_infinity (f : ℂ → ℂ) (hf : Meromorphic f)
    (hinf : MeromorphicAt (fun z => f z⁻¹) 0) :
    {a : ℂ | ¬ AnalyticAt ℂ f a}.Finite := by
  first
    | (revert f hf hinf; exact @_root_.P2M_Sol_c931acb71a9f4ba5a572a3fac4505a8a.solution)
    | (revert f hf hinf; exact no_implicit_lambda% _root_.P2M_Sol_c931acb71a9f4ba5a572a3fac4505a8a.solution)
    | (revert f hf hinf; exact _root_.P2M_Sol_c931acb71a9f4ba5a572a3fac4505a8a.solution)
    | (apply _root_.P2M_Sol_c931acb71a9f4ba5a572a3fac4505a8a.solution <;> assumption)
    | exact _root_.P2M_Sol_c931acb71a9f4ba5a572a3fac4505a8a.solution
    | (intros; apply _root_.P2M_Sol_c931acb71a9f4ba5a572a3fac4505a8a.solution <;> assumption)
