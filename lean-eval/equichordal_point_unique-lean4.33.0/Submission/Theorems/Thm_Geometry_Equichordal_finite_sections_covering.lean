import Submission.P2M.Sol_aebfba975d20460aa9d39d2735efdf77
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.finite_sections_covering {ι B X : Type*} [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace B] [TopologicalSpace X] [T2Space X]
    (p : X → B) (hp : Continuous p) (s : ι → B → X)
    (hs : ∀ i, Continuous (s i)) (hsection : ∀ i z, p (s i z) = z)
    (hinj : ∀ z, Function.Injective (fun i => s i z))
    (hfull : ∀ x, ∃ i, s i (p x) = x) :
    (∃ e : (ι × B) ≃ₜ X, ∀ i z, e (i, z) = s i z) ∧
      IsProperMap p ∧ IsCoveringMap p := by
  first
    | (revert ι B X p hp s hs hsection hinj hfull; exact @_root_.P2M_Sol_aebfba975d20460aa9d39d2735efdf77.solution)
    | (revert ι B X p hp s hs hsection hinj hfull; exact no_implicit_lambda% _root_.P2M_Sol_aebfba975d20460aa9d39d2735efdf77.solution)
    | (revert ι B X p hp s hs hsection hinj hfull; exact _root_.P2M_Sol_aebfba975d20460aa9d39d2735efdf77.solution)
    | (apply _root_.P2M_Sol_aebfba975d20460aa9d39d2735efdf77.solution <;> assumption)
    | exact _root_.P2M_Sol_aebfba975d20460aa9d39d2735efdf77.solution
    | (intros; apply _root_.P2M_Sol_aebfba975d20460aa9d39d2735efdf77.solution <;> assumption)
