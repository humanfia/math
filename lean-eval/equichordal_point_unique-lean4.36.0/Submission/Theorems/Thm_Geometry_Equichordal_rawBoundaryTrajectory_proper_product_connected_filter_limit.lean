import Submission.P2M.Sol_9398ab7ba6ce4d4c93554b1e4bf0d015
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.DiscreteSubset

open Geometry.Equichordal Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_proper_product_connected_filter_limit (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {ι X : Type*} [Finite ι] [TopologicalSpace X] [T3Space X]
    (P : X → (ι → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P) (l : Filter X) [l.NeBot]
    (hconnected : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected V)
    (v : ι → ℂ)
    (hfiber : IsDiscrete {x | ∀ i, T.parameter (P x i) = v i})
    (hlimit : ∀ i, Tendsto (fun x => T.parameter (P x i)) l (𝓝 (v i))) :
    ∃! x : X, (∀ i, T.parameter (P x i) = v i) ∧ l ≤ 𝓝 x := by
  first
    | (revert cfg D T ι X P hP l hconnected v hfiber hlimit; exact @_root_.P2M_Sol_9398ab7ba6ce4d4c93554b1e4bf0d015.solution)
    | (revert cfg D T ι X P hP l hconnected v hfiber hlimit; exact no_implicit_lambda% _root_.P2M_Sol_9398ab7ba6ce4d4c93554b1e4bf0d015.solution)
    | (revert cfg D T ι X P hP l hconnected v hfiber hlimit; exact _root_.P2M_Sol_9398ab7ba6ce4d4c93554b1e4bf0d015.solution)
    | (apply _root_.P2M_Sol_9398ab7ba6ce4d4c93554b1e4bf0d015.solution <;> assumption)
    | exact _root_.P2M_Sol_9398ab7ba6ce4d4c93554b1e4bf0d015.solution
    | (intros; apply _root_.P2M_Sol_9398ab7ba6ce4d4c93554b1e4bf0d015.solution <;> assumption)
