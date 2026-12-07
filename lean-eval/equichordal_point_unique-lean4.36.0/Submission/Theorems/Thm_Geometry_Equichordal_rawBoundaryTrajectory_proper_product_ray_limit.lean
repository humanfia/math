import Submission.P2M.Sol_5f907e992d434bd383f4053876e24892
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.IntermediateValue

open Geometry.Equichordal Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_proper_product_ray_limit (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {ι X : Type*} [Finite ι] [TopologicalSpace X] [T3Space X]
    (P : X → (ι → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P) (F : ℝ → X)
    (hF : ∀ᶠ t in atTop, ContinuousAt F t) (v : ι → ℂ)
    (hfiber : IsDiscrete {x | ∀ i, T.parameter (P x i) = v i})
    (hlimit : ∀ i, Tendsto (fun t => T.parameter (P (F t) i)) atTop (𝓝 (v i))) :
    ∃! x : X, (∀ i, T.parameter (P x i) = v i) ∧ Tendsto F atTop (𝓝 x) := by
  first
    | (revert cfg D T ι X P hP F hF v hfiber hlimit; exact @_root_.P2M_Sol_5f907e992d434bd383f4053876e24892.solution)
    | (revert cfg D T ι X P hP F hF v hfiber hlimit; exact no_implicit_lambda% _root_.P2M_Sol_5f907e992d434bd383f4053876e24892.solution)
    | (revert cfg D T ι X P hP F hF v hfiber hlimit; exact _root_.P2M_Sol_5f907e992d434bd383f4053876e24892.solution)
    | (apply _root_.P2M_Sol_5f907e992d434bd383f4053876e24892.solution <;> assumption)
    | exact _root_.P2M_Sol_5f907e992d434bd383f4053876e24892.solution
    | (intros; apply _root_.P2M_Sol_5f907e992d434bd383f4053876e24892.solution <;> assumption)
