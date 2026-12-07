import Submission.P2M.Sol_d17092704d1a4b5e8502ef70c03b00a8
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Mathlib.Topology.Covering.Basic

open Geometry.Equichordal Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.closed_open_map_covering_off_branchLocus {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (f : X → Y) (hf : Continuous f) (hopen : IsOpenMap f) (hclosed : IsClosedMap f)
    (hfinite : ∀ y, (f ⁻¹' {y}).Finite) :
    IsClosed (ramificationLocus f) ∧ IsClosed (branchLocus f) ∧
      IsCoveringMapOn f (branchLocus f)ᶜ := by
  first
    | (revert X Y f hf hopen hclosed hfinite; exact @_root_.P2M_Sol_d17092704d1a4b5e8502ef70c03b00a8.solution)
    | (revert X Y f hf hopen hclosed hfinite; exact no_implicit_lambda% _root_.P2M_Sol_d17092704d1a4b5e8502ef70c03b00a8.solution)
    | (revert X Y f hf hopen hclosed hfinite; exact _root_.P2M_Sol_d17092704d1a4b5e8502ef70c03b00a8.solution)
    | (apply _root_.P2M_Sol_d17092704d1a4b5e8502ef70c03b00a8.solution <;> assumption)
    | exact _root_.P2M_Sol_d17092704d1a4b5e8502ef70c03b00a8.solution
    | (intros; apply _root_.P2M_Sol_d17092704d1a4b5e8502ef70c03b00a8.solution <;> assumption)
