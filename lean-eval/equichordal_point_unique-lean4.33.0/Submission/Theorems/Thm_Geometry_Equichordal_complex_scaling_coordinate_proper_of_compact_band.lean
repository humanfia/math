import Submission.P2M.Sol_d013b9c6d5c54aa0afb481d6ff0575b2
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Analysis.Complex.Basic

open Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_scaling_coordinate_proper_of_compact_band {X : Type*} [TopologicalSpace X] [AddAction ℤ X]
    (s : X → ℂ) (hs : Continuous s) (hs0 : ∀ x, s x ≠ 0)
    (μ a : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (ha : 0 < a)
    (hscale : ∀ x, s ((1 : ℤ) +ᵥ x) = (μ : ℂ) * s x)
    (hact : ∀ n : ℤ, Continuous (fun x : X => n +ᵥ x))
    (hband : IsCompact {x | a ≤ ‖s x‖ ∧ ‖s x‖ ≤ a / μ}) :
    IsProperMap (fun x => (⟨s x, hs0 x⟩ : {z : ℂ // z ≠ 0})) := by
  first
    | (revert X s hs hs0 μ a hμ0 hμ1 ha hscale hact hband; exact @_root_.P2M_Sol_d013b9c6d5c54aa0afb481d6ff0575b2.solution)
    | (revert X s hs hs0 μ a hμ0 hμ1 ha hscale hact hband; exact no_implicit_lambda% _root_.P2M_Sol_d013b9c6d5c54aa0afb481d6ff0575b2.solution)
    | (revert X s hs hs0 μ a hμ0 hμ1 ha hscale hact hband; exact _root_.P2M_Sol_d013b9c6d5c54aa0afb481d6ff0575b2.solution)
    | (apply _root_.P2M_Sol_d013b9c6d5c54aa0afb481d6ff0575b2.solution <;> assumption)
    | exact _root_.P2M_Sol_d013b9c6d5c54aa0afb481d6ff0575b2.solution
    | (intros; apply _root_.P2M_Sol_d013b9c6d5c54aa0afb481d6ff0575b2.solution <;> assumption)
