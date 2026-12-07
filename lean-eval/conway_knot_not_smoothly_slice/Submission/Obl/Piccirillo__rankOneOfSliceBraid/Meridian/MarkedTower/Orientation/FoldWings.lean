-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/FoldWings.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/FoldWings.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/FoldWings.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.PlanarOrientation
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.ChordOrientation

/-! The two triangles on one embedded sheet cannot have coincident inward
half-planes along their common edge. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Matrix LeanEval.KnotTheory
open scoped Matrix

noncomputable section

theorem separated_wings (a b c d : R3)
    (normal : (physicalCoordinates b - physicalCoordinates a) ⨯₃
      (physicalCoordinates c - physicalCoordinates a) ≠ 0)
    (overlap : convexHull ℝ ({a,b,c} : Set R3) ∩ convexHull ℝ ({a,b,d} : Set R3) ⊆ segment ℝ a b) :
    ¬ ∃ s t : ℝ, 0 < t ∧ physicalCoordinates d - physicalCoordinates a =
      s • (physicalCoordinates b - physicalCoordinates a) + t • (physicalCoordinates c - physicalCoordinates a) := by
  rintro ⟨s,t,pos,eq⟩
  have expansion : d = trianglePoint a b c s t := by
    apply physicalCoordinates.injective
    simp only [trianglePoint,map_add,map_sub,map_smul]
    abel_nf at eq ⊢
    linear_combination (norm := module) eq
  obtain ⟨k,good,mem⟩ := same_side_overlap a b c d pos expansion
  obtain ⟨u,v,_,_,sum,base⟩ := overlap mem
  let e := physicalCoordinates b - physicalCoordinates a
  let w := physicalCoordinates c - physicalCoordinates a
  have baseEq : physicalCoordinates (trianglePoint a b d ((1-k)/2) k) - physicalCoordinates a = v • e := by
    have hu : u = 1-v := by linarith
    rw [← base]
    simp only [map_add,map_smul,e,hu]
    module
  have ev : physicalCoordinates (trianglePoint a b d ((1-k)/2) k) - physicalCoordinates a =
      ((1-k)/2+k*s) • e + (k*t) • w := by
    simp only [trianglePoint,map_add,map_smul,map_sub,eq,← show physicalCoordinates b - physicalCoordinates a = e from rfl,
      e,w]
    module
  have line : e ⨯₃ (v • e) = e ⨯₃ (((1-k)/2+k*s) • e + (k*t) • w) := congrArg (fun z => e ⨯₃ z) (baseEq.symm.trans ev)
  simp only [map_smul,map_add,cross_self,smul_zero,zero_add] at line
  exact (smul_ne_zero (mul_pos good pos).ne' normal) line.symm

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
