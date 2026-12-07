-- Adapted from o123 `hs304_cw_integral_em_homotopy_equiv` (this tree), branch x0445,
-- file Submission/Obl/hs304_cw_integral_em_homotopy_equiv/ClassicalDisks.lean at commit d39704d
-- (session x0445's adaptation; where it adapts LeanPool.WhiteheadTheorem, its own comments say so).
import Submission.Obl.hs304_simply_connected_cw_whitehead.WhiteheadDiskHomeoCube

namespace Submission.Obl.hs304_simply_connected_cw_whitehead
namespace ClassicalCW

open Metric
open scoped ENNReal
universe u

/-- The disk for the maximum norm, with its ordinary function-space coordinates. -/
def maxDiskHomeo (n : ℕ) : TopCat.pDisk.{u} n ∞ ≃ₜ closedBall (0 : Fin n → ℝ) 1 where
  toFun x := ⟨x.down.val.ofLp, by
    simpa only [mem_closedBall_zero_iff, PiLp.norm_ofLp] using x.down.property⟩
  invFun x := ⟨WithLp.toLp ∞ x.val, by
    simpa only [mem_closedBall_zero_iff, PiLp.norm_toLp] using x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := (((PiLp.continuous_ofLp ∞ _).comp
    continuous_uliftDown.subtype_val).subtype_mk _)
  continuous_invFun := continuous_uliftUp.comp
    (((PiLp.continuous_toLp ∞ _).comp continuous_subtype_val).subtype_mk _)

/-- The analogous coordinate homeomorphism on the boundary. -/
def maxBoundaryHomeo (n : ℕ) :
    TopCat.pDiskBoundary.{u} n ∞ ≃ₜ sphere (0 : Fin n → ℝ) 1 where
  toFun x := ⟨x.down.val.ofLp, by
    simpa only [mem_sphere_zero_iff_norm, PiLp.norm_ofLp] using x.down.property⟩
  invFun x := ⟨WithLp.toLp ∞ x.val, by
    simpa only [mem_sphere_zero_iff_norm, PiLp.norm_toLp] using x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := (((PiLp.continuous_ofLp ∞ _).comp
    continuous_uliftDown.subtype_val).subtype_mk _)
  continuous_invFun := continuous_uliftUp.comp
    (((PiLp.continuous_toLp ∞ _).comp continuous_subtype_val).subtype_mk _)

/-- Identify the Euclidean disk with the disk used by a classical CW characteristic map. -/
noncomputable def diskCoordinates (n : ℕ) :
    _root_.TopCat.disk.{u} n ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
  (TopCat.pDisk.homeoQDisk n 2 ∞).trans (maxDiskHomeo n)

/-- The same identification preserves the characteristic boundary. -/
noncomputable def boundaryCoordinates (n : ℕ) :
    _root_.TopCat.diskBoundary.{u} n ≃ₜ sphere (0 : Fin n → ℝ) 1 :=
  (TopCat.pDiskBoundary.homeoQDiskBoundary n 2 ∞).trans (maxBoundaryHomeo n)

@[simp] theorem diskCoordinates_boundary (n : ℕ) (x : _root_.TopCat.diskBoundary.{u} n) :
    diskCoordinates n (TopCat.diskBoundaryIncl n x) =
      ⟨boundaryCoordinates n x, sphere_subset_closedBall (boundaryCoordinates n x).property⟩ := rfl

end ClassicalCW
end Submission.Obl.hs304_simply_connected_cw_whitehead
