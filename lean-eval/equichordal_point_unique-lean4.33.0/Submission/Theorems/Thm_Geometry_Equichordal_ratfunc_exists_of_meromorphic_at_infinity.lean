import Submission.P2M.Sol_105da226aeae4509824fa39252094a41
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Filter Topology Set Polynomial
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_exists_of_meromorphic_at_infinity (f : ℂ → ℂ) (hf : Meromorphic f)
    (hinf : MeromorphicAt (fun z => f z⁻¹) 0) :
    ∃! r : RatFunc ℂ, f =ᶠ[cofinite] (fun z => RatFunc.eval (RingHom.id ℂ) z r) := by
  first
    | (revert f hf hinf; exact @_root_.P2M_Sol_105da226aeae4509824fa39252094a41.solution)
    | (revert f hf hinf; exact no_implicit_lambda% _root_.P2M_Sol_105da226aeae4509824fa39252094a41.solution)
    | (revert f hf hinf; exact _root_.P2M_Sol_105da226aeae4509824fa39252094a41.solution)
    | (apply _root_.P2M_Sol_105da226aeae4509824fa39252094a41.solution <;> assumption)
    | exact _root_.P2M_Sol_105da226aeae4509824fa39252094a41.solution
    | (intros; apply _root_.P2M_Sol_105da226aeae4509824fa39252094a41.solution <;> assumption)
