
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic

noncomputable section

section
open Set Metric
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskHeight, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:15-16, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
/-- Height of the upper unit semicircle above the real coordinate `x`. -/
def diskHeight (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.disk_coordinates, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:18-32, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
private theorem disk_coordinates (z : Disk) :
    (z : ℂ).re ^ 2 ≤ 1 ∧
      -(diskHeight (z : ℂ).re) ≤ (z : ℂ).im ∧
      (z : ℂ).im ≤ diskHeight (z : ℂ).re := by
  have hn := mem_closedBall_zero_iff.mp z.property
  have hs : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
    have heq := Complex.sq_norm (z : ℂ)
    simp only [Complex.normSq_apply, ← sq] at heq
    nlinarith [norm_nonneg (z : ℂ)]
  have hx : (z : ℂ).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).im]
  have hh : diskHeight (z : ℂ).re ^ 2 = 1 - (z : ℂ).re ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hx)
  have hpos := Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)
  change 0 ≤ diskHeight (z : ℂ).re at hpos
  refine ⟨hx, ?_, ?_⟩ <;> nlinarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.mem_disk_of_height_bounds, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:34-43, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
private theorem mem_disk_of_height_bounds {x y : ℝ} (hx : x ^ 2 ≤ 1)
    (hlo : -diskHeight x ≤ y) (hhi : y ≤ diskHeight x) :
    (⟨x, y⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  have hh : diskHeight x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hy : y ^ 2 ≤ diskHeight x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
  have heq := Complex.sq_norm (⟨x, y⟩ : ℂ)
  simp only [Complex.normSq_mk, ← sq] at heq
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.upperDisk, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:45-63, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
/-- A disk parametrization of the closed upper half disk, fixing its outer arc.
Each vertical interval is compressed onto its upper half. -/
def upperDisk : C(Disk, Disk) where
  toFun z := ⟨⟨(z : ℂ).re, (diskHeight (z : ℂ).re + (z : ℂ).im) / 2⟩,
    mem_disk_of_height_bounds (disk_coordinates z).1 (by
      have := (disk_coordinates z).2.1
      have := Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)
      change 0 ≤ diskHeight (z : ℂ).re at this
      linarith) (by have := (disk_coordinates z).2.2; linarith)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : Continuous (fun z : Disk =>
        ((z : ℂ).re : ℂ) + (((diskHeight (z : ℂ).re + (z : ℂ).im) / 2 : ℝ) : ℂ) *
          Complex.I) := by
      dsimp [diskHeight]
      fun_prop
    convert h using 1
    funext z
    apply Complex.ext <;> simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.upperDisk_im, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:68-69, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
@[simp] theorem upperDisk_im (z : Disk) :
    ((upperDisk z : Disk) : ℂ).im = (diskHeight (z : ℂ).re + (z : ℂ).im) / 2 := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.upperDisk_im_nonneg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:71-74, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
theorem upperDisk_im_nonneg (z : Disk) : 0 ≤ ((upperDisk z : Disk) : ℂ).im := by
  rw [upperDisk_im]
  have := (disk_coordinates z).2.1
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.range_upperDisk, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:86-102, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
theorem range_upperDisk : range upperDisk = {z : Disk | 0 ≤ (z : ℂ).im} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact upperDisk_im_nonneg w
  · intro hz
    change 0 ≤ (z : ℂ).im at hz
    let w : Disk := ⟨⟨(z : ℂ).re, 2 * (z : ℂ).im - diskHeight (z : ℂ).re⟩,
      mem_disk_of_height_bounds (disk_coordinates z).1 (by linarith)
        (by have := (disk_coordinates z).2.2; linarith)⟩
    refine ⟨w, ?_⟩
    apply Subtype.ext
    apply Complex.ext
    · rfl
    · change (diskHeight (z : ℂ).re +
        (2 * (z : ℂ).im - diskHeight (z : ℂ).re)) / 2 = (z : ℂ).im
      ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskReflect, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:104-111, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
/-- Reflection of the parameter disk across its real diameter. -/
def diskReflect : Disk ≃ₜ Disk where
  toFun z := ⟨star (z : ℂ), by simpa only [mem_closedBall_zero_iff, norm_star] using z.property⟩
  invFun z := ⟨star (z : ℂ), by simpa only [mem_closedBall_zero_iff, norm_star] using z.property⟩
  left_inv z := Subtype.ext (star_star (z : ℂ))
  right_inv z := Subtype.ext (star_star (z : ℂ))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskReflect_re, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:113-113, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
@[simp] theorem diskReflect_re (z : Disk) : (diskReflect z : ℂ).re = (z : ℂ).re := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskReflect_im, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:114-114, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
@[simp] theorem diskReflect_im (z : Disk) : (diskReflect z : ℂ).im = -(z : ℂ).im := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskReflect_norm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:115-115, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
@[simp] theorem diskReflect_norm (z : Disk) : ‖(diskReflect z : ℂ)‖ = ‖(z : ℂ)‖ := norm_star _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskReflect_involutive, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:116-117, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
@[simp] theorem diskReflect_involutive (z : Disk) : diskReflect (diskReflect z) = z :=
  Subtype.ext (star_star (z : ℂ))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.lowerDisk, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:119-120, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
/-- The corresponding parametrization of the closed lower half disk. -/
def lowerDisk : C(Disk, Disk) := (diskReflect : C(Disk, Disk)).comp upperDisk

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.lowerDisk_apply, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:122-122, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
@[simp] theorem lowerDisk_apply (z : Disk) : lowerDisk z = diskReflect (upperDisk z) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.range_lowerDisk, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/HalfDisk.lean:127-138, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/HalfDisk.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/HalfDisk.lean.
theorem range_lowerDisk : range lowerDisk = {z : Disk | (z : ℂ).im ≤ 0} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    simpa using upperDisk_im_nonneg w
  · intro hz
    have hm : diskReflect z ∈ range upperDisk := by
      rw [range_upperDisk]
      simpa using hz
    obtain ⟨w, hw⟩ := hm
    refine ⟨w, ?_⟩
    rw [lowerDisk_apply, hw, diskReflect_involutive]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
