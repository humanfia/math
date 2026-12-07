-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/SphereExterior.lean.
import Mathlib

/-! Connectedness of the exterior of a round ball in three-space. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.Bicollar

open Set Metric Topology

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.unitDir, obligation o004, Submission/Obl/hs_build_Z/SphereMaps.lean:24-25, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Metric | section UnitDir | variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Radial normalization onto the unit sphere. -/
noncomputable def unitDir (v : F) : F := ‖v‖⁻¹ • v

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.norm_unitDir, obligation o004, Submission/Obl/hs_build_Z/SphereMaps.lean:27-29, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Metric | section UnitDir | variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem norm_unitDir {v : F} (hv : v ≠ 0) : ‖unitDir v‖ = 1 := by
  unfold unitDir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

end

section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.rank_euclideanSpace_three, obligation o004, Submission/Obl/hs_build_Z/Janiszewski.lean:32-33, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Metric
theorem rank_euclideanSpace_three : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_build_Z.isConnected_compl_closedBall_origin_three, obligation o004, Submission/Obl/hs_build_Z/Janiszewski.lean:35-60, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_build_Z | open Set Metric
/-- The complement of a closed ball in three-space is connected. -/
theorem isConnected_compl_closedBall_origin_three (R : ℝ) :
    IsConnected (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [closedBall_eq_empty.mpr hR, compl_empty]
    exact isConnected_univ
  · have hconn : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ Ioi R) :=
      (isConnected_sphere rank_euclideanSpace_three 0 zero_le_one).prod isConnected_Ioi
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.2 • p.1) ''
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ Ioi R) = (closedBall 0 R)ᶜ := by
      ext x
      simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioi, Prod.exists,
        mem_compl_iff, mem_closedBall_zero_iff, not_le]
      constructor
      · rintro ⟨u, r, ⟨hu, hr⟩, rfl⟩
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (hR.trans hr.le)]
        exact hr
      · intro hx
        have hx0 : x ≠ 0 := by
          intro h
          rw [h, norm_zero] at hx
          linarith
        exact ⟨unitDir x, ‖x‖, ⟨norm_unitDir hx0, hx⟩, by
          simp [unitDir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
    rw [← heq]
    exact hconn.image _ (continuous_snd.smul continuous_fst).continuousOn

end

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.Bicollar
