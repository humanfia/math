-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TriangleTile.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TriangleSheets
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileSides

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TriangleSheet

open Set LeanEval.KnotTheory TileExchange
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

variable {v : Finset R3} (T : TriangleSheet v)

/-- The Jordan disk in the physical affine plane of a coarse triangle. -/
noncomputable def jordanTile (J : Set Plane) (jordan : IsJordanCurve J) : Tile :=
  ⟨T.frame.toContinuousAffineEquiv.toHomeomorph,J,jordan⟩

/-- A straight seam whose closed interval lies on the physical rim supplies
the two boundary arcs for the tile exchange with its actual open interval. -/
theorem jordanTile_side {J : Set Plane} (hj : IsJordanCurve J) (L : ℝ →ᵃ[ℝ] R3)
    (inj : Function.Injective L) {l r : ℝ} (lr : l < r)
    (on : L '' Icc l r ⊆ (T.jordanTile J hj).rim) :
    (T.jordanTile J hj).HasSide (L '' Icc l r) (L '' Ioo l r) := by
  let M := T.project.comp L
  have values (t : ℝ) (ht : t ∈ Icc l r) : M t ∈ J ∧ T.place (M t) = L t := by
    obtain ⟨z,hz,eq⟩ := on (mem_image_of_mem L ht)
    change T.place z = L t at eq
    change T.project (L t) ∈ J ∧ T.place (T.project (L t)) = L t
    rw [← eq,T.project_place]
    exact ⟨hz,rfl⟩
  have left := (values l (left_mem_Icc.mpr lr.le)).2
  have right := (values r (right_mem_Icc.mpr lr.le)).2
  have sep : M l ≠ M r := fun eq => lr.ne (inj (left.symm.trans ((congrArg T.place eq).trans right)))
  have planar : M '' Icc l r = segment ℝ (M l) (M r) := by
    rw [← segment_eq_Icc lr.le,image_segment]
  refine ⟨M '' Icc l r,M l,M r,planar.symm ▸ _root_.Schoenflies.isArcBetween_segment sep,?_,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (values t ht).1
  · change L '' Icc l r = T.place '' (M '' Icc l r)
    rw [Set.image_image]
    exact Set.image_congr (fun t ht => (values t ht).2.symm)
  · change L '' Ioo l r = L '' Icc l r \ {T.place (M l),T.place (M r)}
    rw [left,right,← Set.image_pair,← Set.image_sdiff inj]
    congr 1
    ext t
    simp only [mem_Ioo,mem_sdiff,mem_Icc,mem_insert_iff,mem_singleton_iff]
    grind

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TriangleSheet
