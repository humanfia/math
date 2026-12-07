/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/PacketBaseDiameter.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.CoarsePlaneAssignments
import Submission.Lib.K4PotentialStripAtlas.Narrowing.Frames

namespace Submission.Lib.K4PotentialStripAtlas.PacketBaseDiameter
open Submission.Lib.K4PotentialPlaneMenus

open Set
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4XInterface
open scoped BigOperators

noncomputable section

def baseAt (F : Frame) (l : Line) (t : ℝ) : Fin 3 → ℝ :=
  ![(t - F.t₀) / F.q, Narrowing.packetPosition F.D F.c F.u l t 0,
    Narrowing.packetPosition F.D F.c F.u l t 1]

theorem nativeBase_eq_baseAt (F : Frame) (hq : F.q ≠ 0) (l : Line) (t : ℝ) :
    TrajectoryPlaneTemplates.nativeBase F l ((t - F.t₀) / F.q) = baseAt F l t := by
  have hh := TrajectoryPlaneTemplates.nativeBase_observed F hq 1 1 (l, t)
  funext i
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) hh
  fin_cases i <;> simpa [baseAt, Frame.obsBase, Narrowing.packetPosition, point, gy, gx,
    Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail] using hi

theorem packetPosition_same_time_sub (F : Frame) (l l0 : Line) (t : ℝ) :
    Narrowing.packetPosition F.D F.c F.u l t - Narrowing.packetPosition F.D F.c F.u l0 t =
      Matrix.toEuclideanLin F.D⁻¹ (horizontal l t - horizontal l0 t) := by
  unfold Narrowing.packetPosition
  rw [← map_sub]
  congr 1
  abel

theorem packetPosition_time_sub (F : Frame) (hq : F.q ≠ 0) (l : Line) (s t : ℝ) :
    Narrowing.packetPosition F.D F.c F.u l t - Narrowing.packetPosition F.D F.c F.u l s =
      ((t - s) / F.q) • Narrowing.packetVelocity F.q F.D F.u l := by
  have hh := Narrowing.packetPosition_affine F.D F.c F.u l s F.q ((t - s) / F.q)
  have ht : s + F.q * ((t - s) / F.q) = t := by field_simp; ring
  rw [ht] at hh
  rw [hh, add_sub_cancel_left]

/-- Two fine-chart trajectories at the same time are physically close.
This is a whole-assignment fact; no velocity shrinkage is asserted. -/
theorem fine_horizontal_difference (F : Frame) {κ : ℝ}
    (hq : 0 < F.q) (hκ : 0 ≤ κ) (hD : F.D.det ≠ 0)
    (hsize : (∑ i, ∑ j, |F.D i j|) ≤ κ * F.q)
    (l l0 : Line) (t : ℝ)
    (hl : ‖Narrowing.packetPosition F.D F.c F.u l t‖ ≤ κ)
    (hl0 : ‖Narrowing.packetPosition F.D F.c F.u l0 t‖ ≤ κ) :
    ‖horizontal l t - horizontal l0 t‖ ≤ 4 * κ ^ 2 * F.q := by
  have hnorm : ‖Matrix.toEuclideanLin F.D⁻¹ (horizontal l t - horizontal l0 t)‖ ≤ 2 * κ := by
    rw [← packetPosition_same_time_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hh := Narrowing.physical_error_le_of_frame hD (by positivity : 0 ≤ 2 * κ) hq
    (hsize.trans (by nlinarith : κ * F.q ≤ 2 * κ * F.q)) hnorm
  exact hh.trans_eq (by ring)

/-- An original fine packet occupies a small base box in the current
parent's native coordinates. The inverse-frame cost is the determinant
saving a, not the ambient polynomial format exponent. -/
theorem native_base_diameter (F Ffine : Frame) {κ κfine a : ℝ}
    (hq : 0 < F.q) (hqfine : 0 < Ffine.q) (hκ : 0 ≤ κ) (hκfine : 0 ≤ κfine) (ha : 0 < a)
    (hsize : (∑ i, ∑ j, |F.D i j|) ≤ κ * F.q) (hdet : a * F.q ^ 2 ≤ |F.D.det|)
    (hDfine : Ffine.D.det ≠ 0) (hsizefine : (∑ i, ∑ j, |Ffine.D i j|) ≤ κfine * Ffine.q)
    (l l0 : Line) (t s : ℝ) (ht : t ∈ Icc Ffine.t₀ (Ffine.t₀ + Ffine.q))
    (hs : s ∈ Icc Ffine.t₀ (Ffine.t₀ + Ffine.q))
    (hvel : ‖Narrowing.packetVelocity F.q F.D F.u l0‖ ≤ 2 * κ)
    (hl : ‖Narrowing.packetPosition Ffine.D Ffine.c Ffine.u l t‖ ≤ κfine)
    (hl0 : ‖Narrowing.packetPosition Ffine.D Ffine.c Ffine.u l0 t‖ ≤ κfine) :
    ∀ i, |baseAt F l t i - baseAt F l0 s i| ≤
      (1 + 2 * κ + 4 * κ * κfine ^ 2 / a) * (Ffine.q / F.q) := by
  have htime : |t - s| ≤ Ffine.q := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hratio : |(t - s) / F.q| ≤ Ffine.q / F.q := by
    rw [abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right htime hq.le
  have hphysical := fine_horizontal_difference Ffine hqfine hκfine hDfine hsizefine l l0 t hl hl0
  have hinv := Narrowing.normalized_inverse_frame_bound hq hκ ha hsize hdet
  have hinv' : (∑ i, ∑ j, |F.D⁻¹ i j|) ≤ (κ / a) / F.q :=
    (le_div_iff₀ hq).mpr (by simpa only [mul_comm] using hinv)
  have hpos : ‖Narrowing.packetPosition F.D F.c F.u l t -
      Narrowing.packetPosition F.D F.c F.u l0 s‖ ≤
      (2 * κ + 4 * κ * κfine ^ 2 / a) * (Ffine.q / F.q) := by
    calc
      _ ≤ ‖Narrowing.packetPosition F.D F.c F.u l t - Narrowing.packetPosition F.D F.c F.u l0 t‖ +
          ‖Narrowing.packetPosition F.D F.c F.u l0 t - Narrowing.packetPosition F.D F.c F.u l0 s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ((κ / a) / F.q) * (4 * κfine ^ 2 * Ffine.q) + (Ffine.q / F.q) * (2 * κ) := by
        apply add_le_add
        · rw [packetPosition_same_time_sub]
          exact (Narrowing.matrix_action_norm_le_entry_sum _ _).trans
            (mul_le_mul hinv' hphysical (norm_nonneg _) (by positivity))
        · rw [packetPosition_time_sub F hq.ne', norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hratio hvel (norm_nonneg _) (by positivity)
      _ = _ := by ring
  intro i
  fin_cases i
  · have he : (t - F.t₀) / F.q - (s - F.t₀) / F.q = (t - s) / F.q := by ring
    change |(t - F.t₀) / F.q - (s - F.t₀) / F.q| ≤ _
    rw [he]
    apply hratio.trans
    have hnonneg : 0 ≤ 2 * κ + 4 * κ * κfine ^ 2 / a := by positivity
    have hh : 1 ≤ 1 + 2 * κ + 4 * κ * κfine ^ 2 / a := by linarith
    exact le_mul_of_one_le_left (by positivity) hh
  · have hh := PiLp.norm_apply_le
      (Narrowing.packetPosition F.D F.c F.u l t - Narrowing.packetPosition F.D F.c F.u l0 s) (0 : Fin 2)
    change |Narrowing.packetPosition F.D F.c F.u l t 0 - Narrowing.packetPosition F.D F.c F.u l0 s 0| ≤ _
    exact hh.trans (hpos.trans (by nlinarith [div_nonneg hqfine.le hq.le]))
  · have hh := PiLp.norm_apply_le
      (Narrowing.packetPosition F.D F.c F.u l t - Narrowing.packetPosition F.D F.c F.u l0 s) (1 : Fin 2)
    change |Narrowing.packetPosition F.D F.c F.u l t 1 - Narrowing.packetPosition F.D F.c F.u l0 s 1| ≤ _
    exact hh.trans (hpos.trans (by nlinarith [div_nonneg hqfine.le hq.le]))

end

end Submission.Lib.K4PotentialStripAtlas.PacketBaseDiameter
