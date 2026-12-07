import Submission.P2M.Context_5478077b52364c86bbcfa36be56074fd
import Submission.Theorems.Thm_Geometry_Equichordal_projectiveCoordinateRatio_eq
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveAffineCharts
                                                                     
                                                                                  
                                                               
                                                                  

open Filter Topology Set Geometry.Equichordal
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_94ec361e26d540b7bcfe4457ff05ec28.solution : (∀ z : ℂ × ℂ,
      projectiveCoordinateRatio 2 0 2 (affineToCP2 z) = z.1 ∧
      projectiveCoordinateRatio 2 1 2 (affineToCP2 z) = z.2 ∧
      affineToCP2 z ∈ projectiveAffineSource 2 2) ∧
    (∀ p ∈ range affineToCP2,
      affineToCP2 (projectiveCoordinateRatio 2 0 2 p,
        projectiveCoordinateRatio 2 1 2 p) = p) := by
  have heq (z : ℂ × ℂ) :
      projectiveCoordinateRatio 2 0 2 (affineToCP2 z) = z.1 ∧
      projectiveCoordinateRatio 2 1 2 (affineToCP2 z) = z.2 := by
    unfold affineToCP2
    simp [projectiveCoordinateRatio_eq]
  refine ⟨?_, ?_⟩
  · intro p
    refine ⟨(heq p).1, (heq p).2, ?_⟩
    intro w hw
    have hwne : w.val ≠ 0 := norm_ne_zero_iff.mp (by rw [w.property]; norm_num)
    have hnorm : unitNormalize 2 w.val hwne = w := by
      apply Subtype.ext
      simp [unitNormalize, w.property]
    have hp : projectivizeVector 2 w.val hwne = affineToCP2 p := by
      rw [projectivizeVector, hnorm]
      exact hw
    obtain ⟨c, hc, heq⟩ :=
      (complexProjective_homogeneous_coordinates 2).2.2 _ w.val _ hwne |>.mp hp.symm
    have hi : w.val 2 = c := by simpa using congrFun heq 2
    exact hi.trans_ne hc
  · intro p hp
    obtain ⟨z, rfl⟩ := hp
    rw [(heq z).1, (heq z).2]

