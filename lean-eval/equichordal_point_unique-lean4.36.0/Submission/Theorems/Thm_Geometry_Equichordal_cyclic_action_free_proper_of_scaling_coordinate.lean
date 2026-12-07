import Submission.P2M.Sol_368fb76a3fbc4d88b9647c56217c6869
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cyclic_action_free_proper_of_scaling_coordinate {X : Type*} [TopologicalSpace X] [AddAction ℤ X]
    (r : X → ℝ) (hr : Continuous r) (hrpos : ∀ x, 0 < r x)
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hscale : ∀ x, r ((1 : ℤ) +ᵥ x) = μ * r x) :
    (∀ (n : ℤ) (x : X), n +ᵥ x = x → n = 0) ∧
      ProperlyDiscontinuousVAdd ℤ X := by
  first
    | (revert X r hr hrpos μ hμ0 hμ1 hscale; exact @_root_.P2M_Sol_368fb76a3fbc4d88b9647c56217c6869.solution)
    | (revert X r hr hrpos μ hμ0 hμ1 hscale; exact no_implicit_lambda% _root_.P2M_Sol_368fb76a3fbc4d88b9647c56217c6869.solution)
    | (revert X r hr hrpos μ hμ0 hμ1 hscale; exact _root_.P2M_Sol_368fb76a3fbc4d88b9647c56217c6869.solution)
    | (apply _root_.P2M_Sol_368fb76a3fbc4d88b9647c56217c6869.solution <;> assumption)
    | exact _root_.P2M_Sol_368fb76a3fbc4d88b9647c56217c6869.solution
    | (intros; apply _root_.P2M_Sol_368fb76a3fbc4d88b9647c56217c6869.solution <;> assumption)
