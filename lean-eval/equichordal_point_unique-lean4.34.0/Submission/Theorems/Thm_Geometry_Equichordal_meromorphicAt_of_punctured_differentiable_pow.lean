import Submission.P2M.Sol_6169744bea854d36bbb07dcbf1b265f6
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

open Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.meromorphicAt_of_punctured_differentiable_pow (f : ℂ → ℂ) (a : ℂ) (n : ℕ) (hn : 0 < n)
    (hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z)
    (hp : MeromorphicAt (fun z => f z ^ n) a) : MeromorphicAt f a := by
  first
    | (revert f a n hn hd hp; exact @_root_.P2M_Sol_6169744bea854d36bbb07dcbf1b265f6.solution)
    | (revert f a n hn hd hp; exact no_implicit_lambda% _root_.P2M_Sol_6169744bea854d36bbb07dcbf1b265f6.solution)
    | (revert f a n hn hd hp; exact _root_.P2M_Sol_6169744bea854d36bbb07dcbf1b265f6.solution)
    | (apply _root_.P2M_Sol_6169744bea854d36bbb07dcbf1b265f6.solution <;> assumption)
    | exact _root_.P2M_Sol_6169744bea854d36bbb07dcbf1b265f6.solution
    | (intros; apply _root_.P2M_Sol_6169744bea854d36bbb07dcbf1b265f6.solution <;> assumption)
