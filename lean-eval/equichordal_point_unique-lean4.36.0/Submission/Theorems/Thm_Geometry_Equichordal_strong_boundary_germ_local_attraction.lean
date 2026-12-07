import Submission.P2M.Sol_d8645d5c7ce34c928fa39ccb4ac18cde
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

open Geometry.Equichordal LeanEval.Geometry.Equichordal Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.strong_boundary_germ_local_attraction (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (p : C) (x : ℂ) (T : C → C)
    (hgerm : StrongBoundaryGermAt D R C p.1 x)
    (hagrees : ∀ q : C, complexifyPoint q.1 ∈ R.horn →
      D.T (complexifyPoint q.1) = complexifyPoint (T q).1) :
    ∀ᶠ q : C in 𝓝 p,
      Tendsto (fun n : ℕ ↦ (T^[n]) q) atTop (𝓝 p) := by
  first
    | (revert D R C p x T hgerm hagrees; exact @_root_.P2M_Sol_d8645d5c7ce34c928fa39ccb4ac18cde.solution)
    | (revert D R C p x T hgerm hagrees; exact no_implicit_lambda% _root_.P2M_Sol_d8645d5c7ce34c928fa39ccb4ac18cde.solution)
    | (revert D R C p x T hgerm hagrees; exact _root_.P2M_Sol_d8645d5c7ce34c928fa39ccb4ac18cde.solution)
    | (apply _root_.P2M_Sol_d8645d5c7ce34c928fa39ccb4ac18cde.solution <;> assumption)
    | exact _root_.P2M_Sol_d8645d5c7ce34c928fa39ccb4ac18cde.solution
    | (intros; apply _root_.P2M_Sol_d8645d5c7ce34c928fa39ccb4ac18cde.solution <;> assumption)
