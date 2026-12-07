import Submission.Obl.hs304_simply_connected_cw_comparison.M1CW
import Submission.Obl.hs304_simply_connected_cw_comparison.CellularApproximation
import Submission.Obl.hs304_simply_connected_cw_comparison.HomotopyPart

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Metric Set Topology
open Submission.Lib.HS304HomotopyMaps

namespace Submission.Obl.hs304_simply_connected_cw_comparison.M1

theorem model_cellularModel (Y : TopCat.{0}) :
    CellularModel (evaluation Y).hom (skeleton Y) := by
  letI := modelCWComplex Y
  letI := model_t2Space Y
  apply cellularModel_of_approx
  intro k g _
  simpa only [skeleton_eq_CW_skeletonLT Y, Nat.cast_add, Nat.cast_one]
    using cellular_approximation_univ k g

theorem vertex_mem_skeleton_one (Y : TopCat.{0}) (y : Y) : vertex Y y ∈ skeleton Y 1 :=
  ⟨characteristic 0 (vertexProblem Y y) (diskZero 0), rfl⟩

theorem model_pathConnectedSpace (Y : TopCat.{0}) [PathConnectedSpace Y] :
    PathConnectedSpace (model Y) :=
  (model_cellularModel Y).pathConnectedSpace

theorem model_simplyConnectedSpace (Y : TopCat.{0}) [SimplyConnectedSpace Y] :
    SimplyConnectedSpace (model Y) :=
  (model_cellularModel Y).simplyConnectedSpace

theorem model_pi_bijective_at_vertex (Y : TopCat.{0}) (n : ℕ) (y : Y) :
    Function.Bijective (inducedMapHom n (vertex Y y) (evaluation Y).hom) :=
  (model_cellularModel Y).pi_bijective n (vertex_mem_skeleton_one Y y)

theorem model_higher_homotopy_comparison (Y : TopCat.{0}) (r : ℕ) (y : Y) :
    ∃ w : model Y,
      Nonempty (HomotopyGroup.Pi (r + 2) (model Y) w ≃* HomotopyGroup.Pi (r + 2) Y y) := by
  refine ⟨vertex Y y, ?_⟩
  have h : Nonempty (HomotopyGroup.Pi ((r + 1) + 1) (model Y) (vertex Y y) ≃*
      HomotopyGroup.Pi ((r + 1) + 1) Y (evaluation Y (vertex Y y))) :=
    ⟨MulEquiv.ofBijective (inducedMapHom (r + 1) (vertex Y y) (evaluation Y).hom)
      (model_pi_bijective_at_vertex Y (r + 1) y)⟩
  change Nonempty (HomotopyGroup.Pi (r + 2) (model Y) (vertex Y y) ≃*
    HomotopyGroup.Pi (r + 2) Y (evaluation Y (vertex Y y))) at h
  rw [evaluation_vertex Y y] at h
  exact h

end Submission.Obl.hs304_simply_connected_cw_comparison.M1
