import Submission.P2M.Sol_5b56d1e5dbe34f538f09c3852d0f55cb
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Group.Bounded

open Geometry.Equichordal Set Topology Filter Metric Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_proper_product_precompact_iff (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {ι X : Type*} [TopologicalSpace X]
    (P : X → (ι → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P) (A : Set X) (hA : IsPreconnected A) :
    IsCompact (closure A) ↔
      ∀ i, Bornology.IsBounded ((fun x => T.parameter (P x i)) '' A) := by
  first
    | (revert cfg D T ι X P hP A hA; exact @_root_.P2M_Sol_5b56d1e5dbe34f538f09c3852d0f55cb.solution)
    | (revert cfg D T ι X P hP A hA; exact no_implicit_lambda% _root_.P2M_Sol_5b56d1e5dbe34f538f09c3852d0f55cb.solution)
    | (revert cfg D T ι X P hP A hA; exact _root_.P2M_Sol_5b56d1e5dbe34f538f09c3852d0f55cb.solution)
    | (apply _root_.P2M_Sol_5b56d1e5dbe34f538f09c3852d0f55cb.solution <;> assumption)
    | exact _root_.P2M_Sol_5b56d1e5dbe34f538f09c3852d0f55cb.solution
    | (intros; apply _root_.P2M_Sol_5b56d1e5dbe34f538f09c3852d0f55cb.solution <;> assumption)
