import Submission.P2M.Context_894c117ae3f2412c97ce5320a4c58bdf
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
                                                                      
                                                                                  

open Filter Topology Set Geometry.Equichordal
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_29c3d5ba977d4a948fd2a2d739920f4b.solution (n : ℕ) (i j : Fin (n + 1))
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    projectiveCoordinateRatio n i j (projectivizeVector n v hv) = v i / v j := by
  let p := projectivizeVector n v hv
  let w : UnitVector n := p.out
  have hw : w.val ≠ 0 := norm_ne_zero_iff.mp (by rw [w.property]; norm_num)
  have hnorm : unitNormalize n w.val hw = w := by
    apply Subtype.ext
    simp [unitNormalize, w.property]
  have hproj : projectivizeVector n w.val hw = p := by
    rw [projectivizeVector, hnorm]
    exact Quotient.out_eq p
  obtain ⟨c, hc, hcv⟩ :=
    (complexProjective_homogeneous_coordinates n).2.2 v w.val hv hw |>.mp hproj.symm
  change w.val i / w.val j = v i / v j
  rw [hcv]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left (v i) (v j) hc

