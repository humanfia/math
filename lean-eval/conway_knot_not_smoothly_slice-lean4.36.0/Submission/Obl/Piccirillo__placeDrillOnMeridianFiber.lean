import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Lib.MeridianModels
import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Travel
import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Placement

open Set LeanEval.KnotTheory Submission.Lib.KnotTrace Submission.Lib.MeridianModels
open Submission.Lib.MarkedHandles (tubeImage redCircle)
open Submission.Obl.Piccirillo__placeDrillOnMeridianFiber

theorem Submission.Piccirillo.placeDrillOnMeridianFiber : ∀ (J : Bool → LeanEval.KnotTheory.Knot) (t : Bool → Submission.Lib.MeridianModels.Tube), Submission.Lib.MeridianModels.AxialPassage J → (∀ i, Submission.Lib.KnotTrace.IsZeroFraming (J i) (t i)) → ∃ (k : ℝ) (u : Submission.Lib.KnotTrace.Plane), k ∈ Set.Ioc 0 1 ∧ u ∈ LeanEval.KnotTheory.circle1 ∧ Nonempty (Submission.Lib.MeridianModels.Placement (fun i => Submission.Lib.MeridianModels.narrow k (t i)) u) := by
  intro J t ax fr
  obtain ⟨u,hu,center⟩ := exists_center ax (fr false)
  obtain ⟨D⟩ := prepare_approach ax (fr false) hu center
  have blue : Disjoint (Set.range (J false).curve) D.track :=
    disjoint_right.mpr fun _ hx => off_core ax (D.track_location hx).1 (D.track_location hx).2
  obtain ⟨k,hk,ks,apart,clear,green⟩ := choose_scale ax fr D.track_compact.isClosed blue
    (fun _ hx => (D.track_location hx).1) (half_pos D.pos)
  have small : 7/4*k ≤ D.b := by linarith [hk.1]
  have closed : IsClosed (obstacles t k) :=
    (tubeImage_compact (fr false) hk).isClosed.union (tubeImage_compact (fr true) hk).isClosed
  have red : ∀ i, Disjoint (tubeImage (narrow k (t i))) redCircle := by
    intro i
    apply clear.mono _ D.red_subset
    cases i
    · exact subset_union_left
    · exact subset_union_right
  exact ⟨k,u,hk,hu,placement_of_moves _ u D.Q D.injective_Q D.radius_Q apart red
    (D.travel (fr false) hu hk small closed clear green)⟩
