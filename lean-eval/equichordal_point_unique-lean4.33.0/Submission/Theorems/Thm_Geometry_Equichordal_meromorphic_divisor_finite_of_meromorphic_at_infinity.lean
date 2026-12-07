import Submission.P2M.Sol_b15e22bfa2a64527979b193f71c897bc
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.meromorphic_divisor_finite_of_meromorphic_at_infinity (f : ℂ → ℂ) (hf : Meromorphic f)
    (hinf : MeromorphicAt (fun z => f z⁻¹) 0) :
    (MeromorphicOn.divisor f univ).support.Finite := by
  first
    | (revert f hf hinf; exact @_root_.P2M_Sol_b15e22bfa2a64527979b193f71c897bc.solution)
    | (revert f hf hinf; exact no_implicit_lambda% _root_.P2M_Sol_b15e22bfa2a64527979b193f71c897bc.solution)
    | (revert f hf hinf; exact _root_.P2M_Sol_b15e22bfa2a64527979b193f71c897bc.solution)
    | (apply _root_.P2M_Sol_b15e22bfa2a64527979b193f71c897bc.solution <;> assumption)
    | exact _root_.P2M_Sol_b15e22bfa2a64527979b193f71c897bc.solution
    | (intros; apply _root_.P2M_Sol_b15e22bfa2a64527979b193f71c897bc.solution <;> assumption)
