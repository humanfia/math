import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_pi1_endomorphism_map
open Metric
section
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:27-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
private def diskRadial :
    ContinuousMap (unitInterval × sphere (0 : E) 1) (closedBall (0 : E) 1) where
  toFun p := ⟨(p.1 : ℝ) • (p.2 : E), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg p.1.property.1,
      mem_sphere_zero_iff_norm.mp p.2.property, mul_one]
    exact p.1.property.2)⟩
  continuous_toFun := by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_norm, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:35-39, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
private theorem diskRadial_norm (p : unitInterval × sphere (0 : E) 1) :
    ‖(diskRadial p : E)‖ = (p.1 : ℝ) := by
  change ‖(p.1 : ℝ) • (p.2 : E)‖ = (p.1 : ℝ)
  rw [norm_smul, Real.norm_of_nonneg p.1.property.1,
    mem_sphere_zero_iff_norm.mp p.2.property, mul_one]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_zero, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:41-43, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
private theorem diskRadial_zero (s : sphere (0 : E) 1) :
    diskRadial (0, s) = (⟨0, by simp⟩ : closedBall (0 : E) 1) :=
  Subtype.ext (zero_smul ℝ s.val)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_one, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:45-48, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
private theorem diskRadial_one (s : sphere (0 : E) 1) :
    diskRadial (1, s) =
      (⟨s, sphere_subset_closedBall s.property⟩ : closedBall (0 : E) 1) :=
  Subtype.ext (one_smul ℝ s.val)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_surjective, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:50-58, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
private theorem diskRadial_surjective (s₀ : sphere (0 : E) 1) :
    Function.Surjective (diskRadial (E := E)) := by
  intro z
  by_cases hz : z.val = 0
  · exact ⟨(0, s₀), (diskRadial_zero s₀).trans (Subtype.ext hz.symm)⟩
  · let t : unitInterval := ⟨‖z.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩
    let s : sphere (0 : E) 1 :=
      ⟨NormedSpace.normalize z.val, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩
    exact ⟨(t, s), Subtype.ext (NormedSpace.norm_smul_normalize z.val)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_eq_iff, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:60-78, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
private theorem diskRadial_eq_iff (p q : unitInterval × sphere (0 : E) 1) :
    diskRadial p = diskRadial q ↔ p = q ∨ p.1 = 0 ∧ q.1 = 0 := by
  constructor
  · intro h
    have ht : p.1 = q.1 := Subtype.ext ((diskRadial_norm p).symm.trans
      ((congrArg (fun z : closedBall (0 : E) 1 => ‖(z : E)‖) h).trans (diskRadial_norm q)))
    by_cases hp : p.1 = 0
    · exact Or.inr ⟨hp, ht.symm.trans hp⟩
    · apply Or.inl
      apply Prod.ext ht
      apply Subtype.ext
      have hn : (p.1 : ℝ) ≠ 0 := fun he => hp (Subtype.ext he)
      have hv : (p.1 : ℝ) • (p.2 : E) = (q.1 : ℝ) • (q.2 : E) := congrArg Subtype.val h
      rw [← ht] at hv
      exact (smul_right_inj hn).mp hv
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · change diskRadial (p.1, p.2) = diskRadial (q.1, q.2)
      rw [hp, hq, diskRadial_zero, diskRadial_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_isQuotientMap, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:80-82, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
private theorem diskRadial_isQuotientMap [FiniteDimensional ℝ E]
    (s₀ : sphere (0 : E) 1) : Topology.IsQuotientMap (diskRadial (E := E)) :=
  .of_surjective_continuous (diskRadial_surjective s₀) diskRadial.continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.exists_disk_extension_of_nullhomotopic, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:84-109, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
/-- A nullhomotopy of the boundary gives an extension over the closed unit ball,
with the center sent to the constant endpoint of the homotopy. -/
theorem exists_disk_extension_of_nullhomotopic [FiniteDimensional ℝ E]
    (s₀ : sphere (0 : E) 1) (f : ContinuousMap (sphere (0 : E) 1) Y) (y : Y)
    (hf : (ContinuousMap.const _ y).Homotopic f) :
    ∃ F : ContinuousMap (closedBall (0 : E) 1) Y,
      (∀ s : sphere (0 : E) 1, F ⟨s, sphere_subset_closedBall s.property⟩ = f s) ∧
        F ⟨0, by simp⟩ = y := by
  obtain ⟨H⟩ := hf
  have hrespect : ∀ p q : unitInterval × sphere (0 : E) 1,
      diskRadial p = diskRadial q → H p = H q := by
    intro p q hpq
    rcases (diskRadial_eq_iff p q).mp hpq with rfl | ⟨hp, hq⟩
    · rfl
    · change H (p.1, p.2) = H (q.1, q.2)
      rw [hp, hq, H.apply_zero, H.apply_zero]
      rfl
  let F := (diskRadial_isQuotientMap s₀).lift H.toContinuousMap hrespect
  have hF (t : unitInterval) (s : sphere (0 : E) 1) : F (diskRadial (t, s)) = H (t, s) :=
    ContinuousMap.congr_fun ((diskRadial_isQuotientMap s₀).lift_comp H.toContinuousMap hrespect) (t, s)
  refine ⟨F, ?_, ?_⟩
  · intro s
    rw [← diskRadial_one s, hF]
    exact H.apply_one s
  · rw [← diskRadial_zero s₀, hF]
    exact H.apply_zero s₀

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.nullhomotopic_of_disk_extension, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:111-128, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
/-- A disk extension contracts the boundary map by radial restriction. -/
theorem nullhomotopic_of_disk_extension
    (f : ContinuousMap (sphere (0 : E) 1) Y)
    (F : ContinuousMap (closedBall (0 : E) 1) Y)
    (hF : ∀ s : sphere (0 : E) 1, F ⟨s, sphere_subset_closedBall s.property⟩ = f s) :
    (ContinuousMap.const _ (F ⟨0, by simp⟩)).Homotopic f := by
  refine ⟨{
    toContinuousMap := F.comp diskRadial
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro s
    change F (diskRadial (0, s)) = _
    rw [diskRadial_zero]
    rfl
  · intro s
    change F (diskRadial (1, s)) = f s
    rw [diskRadial_one]
    exact hF s

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_pi1_endomorphism_map
end

end
