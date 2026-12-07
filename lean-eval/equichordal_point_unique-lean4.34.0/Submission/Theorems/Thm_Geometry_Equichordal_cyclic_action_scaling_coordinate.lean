import Submission.P2M.Sol_b08956714955436ca9ebda1a484aedc1
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Int.Init
import Mathlib.Tactic
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cyclic_action_scaling_coordinate {X K : Type*} [AddAction ℤ X] [Field K]
    (s : X → K) (μ : K) (hμ : μ ≠ 0)
    (hs : ∀ x, s ((1 : ℤ) +ᵥ x) = μ * s x) :
    ∀ (n : ℤ) (x : X), s (n +ᵥ x) = μ ^ n * s x := by
  first
    | (revert X K s μ hμ hs; exact @_root_.P2M_Sol_b08956714955436ca9ebda1a484aedc1.solution)
    | (revert X K s μ hμ hs; exact no_implicit_lambda% _root_.P2M_Sol_b08956714955436ca9ebda1a484aedc1.solution)
    | (revert X K s μ hμ hs; exact _root_.P2M_Sol_b08956714955436ca9ebda1a484aedc1.solution)
    | (apply _root_.P2M_Sol_b08956714955436ca9ebda1a484aedc1.solution <;> assumption)
    | exact _root_.P2M_Sol_b08956714955436ca9ebda1a484aedc1.solution
    | (intros; apply _root_.P2M_Sol_b08956714955436ca9ebda1a484aedc1.solution <;> assumption)
