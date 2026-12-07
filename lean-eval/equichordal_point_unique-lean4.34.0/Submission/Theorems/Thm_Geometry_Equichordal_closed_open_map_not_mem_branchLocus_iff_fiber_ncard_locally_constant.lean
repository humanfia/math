import Submission.P2M.Sol_e30ccf71ee114df2a28c90f1452aa5e3
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Mathlib.Topology.Covering.Basic
import Mathlib.Data.Set.Card

open Geometry.Equichordal Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.closed_open_map_not_mem_branchLocus_iff_fiber_ncard_locally_constant {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    (f : E → X) (hf : Continuous f) (hopen : IsOpenMap f) (hclosed : IsClosedMap f)
    (hfinite : ∀ y : X, (f ⁻¹' {y}).Finite) (y : X) :
    y ∉ branchLocus f ↔ ∀ᶠ z in 𝓝 y, (f ⁻¹' {z}).ncard = (f ⁻¹' {y}).ncard := by
  first
    | (revert E X f hf hopen hclosed hfinite y; exact @_root_.P2M_Sol_e30ccf71ee114df2a28c90f1452aa5e3.solution)
    | (revert E X f hf hopen hclosed hfinite y; exact no_implicit_lambda% _root_.P2M_Sol_e30ccf71ee114df2a28c90f1452aa5e3.solution)
    | (revert E X f hf hopen hclosed hfinite y; exact _root_.P2M_Sol_e30ccf71ee114df2a28c90f1452aa5e3.solution)
    | (apply _root_.P2M_Sol_e30ccf71ee114df2a28c90f1452aa5e3.solution <;> assumption)
    | exact _root_.P2M_Sol_e30ccf71ee114df2a28c90f1452aa5e3.solution
    | (intros; apply _root_.P2M_Sol_e30ccf71ee114df2a28c90f1452aa5e3.solution <;> assumption)
