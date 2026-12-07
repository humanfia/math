import Submission.P2M.Sol_02b743e9fb68413f8fab0c040daae48f
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Data.Real.Basic

open Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.compact_cyclic_quotient_of_scaling_band {X : Type*} [TopologicalSpace X] [AddAction ℤ X]
    (r : X → ℝ) (hrpos : ∀ x, 0 < r x)
    (μ a : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (ha : 0 < a)
    (hscale : ∀ x, r ((1 : ℤ) +ᵥ x) = μ * r x)
    (hband : IsCompact {x | a ≤ r x ∧ r x ≤ a / μ}) :
    (∀ x, ∃! n : ℤ, r (n +ᵥ x) ∈ Ico a (a / μ)) ∧
      CompactSpace (AddAction.orbitRel.Quotient ℤ X) := by
  first
    | (revert X r hrpos μ a hμ0 hμ1 ha hscale hband; exact @_root_.P2M_Sol_02b743e9fb68413f8fab0c040daae48f.solution)
    | (revert X r hrpos μ a hμ0 hμ1 ha hscale hband; exact no_implicit_lambda% _root_.P2M_Sol_02b743e9fb68413f8fab0c040daae48f.solution)
    | (revert X r hrpos μ a hμ0 hμ1 ha hscale hband; exact _root_.P2M_Sol_02b743e9fb68413f8fab0c040daae48f.solution)
    | (apply _root_.P2M_Sol_02b743e9fb68413f8fab0c040daae48f.solution <;> assumption)
    | exact _root_.P2M_Sol_02b743e9fb68413f8fab0c040daae48f.solution
    | (intros; apply _root_.P2M_Sol_02b743e9fb68413f8fab0c040daae48f.solution <;> assumption)
