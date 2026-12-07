/-
Adapted from: here:o062
Original proof: o062/x0212, 71f65b82, Submission/Obl/k4_scalar_mesh_projection/CartesianFrameDrift.lean.
Original law, observed physical palettes and witness rows remain unnormalized.
-/

import Submission.Lib.K4ScalarCoreAssembly.CartesianFrame
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly

open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

private theorem frame_division_bound (K δ a d : ℝ) (hK : 0 < K)
    (hsep : 1/K ≤ |d|) (ha : |a| ≤ δ) : |a/d| ≤ K*δ := by
  have hδ : 0 ≤ δ := (abs_nonneg a).trans ha
  have hd : 0 < |d| := (one_div_pos.mpr hK).trans_le hsep
  have hprod : 1 ≤ |d| * K := (div_le_iff₀ hK).mp hsep
  rw [abs_div]
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ δ := ha
    _ = δ*1 := by ring
    _ ≤ δ*(|d| * K) := mul_le_mul_of_nonneg_left hprod hδ
    _ = _ := by ring

/-- Rounding a velocity to the row direction changes its transverse
Cartesian coordinate by only the separation loss times the rounding. -/
theorem cartesianFrame_row_drift (t0 y0 vr vc b v s t K δ : ℝ)
    (hK : 0 < K) (hsep : 1/K ≤ |vc-vr|)
    (hvelocity : |v-vr| ≤ δ) (htime : |s-t| ≤ 1) :
    |cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 1-
      cartesianFrameCoordinates t0 y0 vr vc t (b+t*v) 1| ≤ K*δ := by
  have heq : cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 1-
      cartesianFrameCoordinates t0 y0 vr vc t (b+t*v) 1=(v-vr)*(s-t)/(vc-vr) := by
    change (b+s*v-y0-vr*(s-t0))/(vc-vr)-
      (b+t*v-y0-vr*(t-t0))/(vc-vr)=(v-vr)*(s-t)/(vc-vr)
    ring
  rw [heq]
  apply frame_division_bound K δ _ _ hK hsep
  rw [abs_mul]
  exact (mul_le_mul hvelocity htime (abs_nonneg _) ((abs_nonneg _).trans hvelocity))
    |>.trans_eq (mul_one δ)

theorem cartesianFrame_column_drift (t0 y0 vr vc b v s t K δ : ℝ)
    (hK : 0 < K) (hsep : 1/K ≤ |vc-vr|)
    (hvelocity : |v-vc| ≤ δ) (htime : |s-t| ≤ 1) :
    |cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 0-
      cartesianFrameCoordinates t0 y0 vr vc t (b+t*v) 0| ≤ K*δ := by
  have heq : cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 0-
      cartesianFrameCoordinates t0 y0 vr vc t (b+t*v) 0=(vc-v)*(s-t)/(vc-vr) := by
    change (vc*(s-t0)-(b+s*v-y0))/(vc-vr)-
      (vc*(t-t0)-(b+t*v-y0))/(vc-vr)=(vc-v)*(s-t)/(vc-vr)
    ring
  rw [heq]
  apply frame_division_bound K δ _ _ hK hsep
  rw [abs_mul,abs_sub_comm vc v]
  exact (mul_le_mul hvelocity htime (abs_nonneg _) ((abs_nonneg _).trans hvelocity))
    |>.trans_eq (mul_one δ)

/-- A whole original trajectory row stays near the same rounded
Cartesian row, including its correct original time coordinate. -/
theorem cartesianFrame_rounded_row_distance (t0 y0 vr vc b v s t K δ ξ yCenter : ℝ)
    (hK : 0 < K) (hsep : 1/K ≤ |vc-vr|)
    (hvelocity : |v-vr| ≤ δ) (htime : |s-t| ≤ 1)
    (hcurrent : |cartesianFrameCoordinates t0 y0 vr vc t (b+t*v) 1-yCenter| ≤ ξ) :
    |cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 0-(s-t0-yCenter)|+
      |cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 1-yCenter| ≤ 2*(K*δ+ξ) := by
  have hpos : 0 < |vc-vr| := (one_div_pos.mpr hK).trans_le hsep
  have hne : vc ≠ vr := sub_ne_zero.mp (abs_pos.mp hpos)
  have hdrift := cartesianFrame_row_drift t0 y0 vr vc b v s t K δ hK hsep hvelocity htime
  have htransverse :=
    (abs_sub_le (cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 1)
      (cartesianFrameCoordinates t0 y0 vr vc t (b+t*v) 1) yCenter).trans
      (add_le_add hdrift hcurrent)
  have hrec := cartesianFrame_time_reconstruction t0 y0 vr vc s (b+s*v) hne
  have heq : cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 0-(s-t0-yCenter)=
      -(cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 1-yCenter) := by linarith
  rw [heq,abs_neg]
  linarith

theorem cartesianFrame_rounded_column_distance (t0 y0 vr vc b v s t K δ ξ xCenter : ℝ)
    (hK : 0 < K) (hsep : 1/K ≤ |vc-vr|)
    (hvelocity : |v-vc| ≤ δ) (htime : |s-t| ≤ 1)
    (hcurrent : |cartesianFrameCoordinates t0 y0 vr vc t (b+t*v) 0-xCenter| ≤ ξ) :
    |cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 0-xCenter|+
      |cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 1-(s-t0-xCenter)| ≤ 2*(K*δ+ξ) := by
  have hpos : 0 < |vc-vr| := (one_div_pos.mpr hK).trans_le hsep
  have hne : vc ≠ vr := sub_ne_zero.mp (abs_pos.mp hpos)
  have hdrift := cartesianFrame_column_drift t0 y0 vr vc b v s t K δ hK hsep hvelocity htime
  have htransverse :=
    (abs_sub_le (cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 0)
      (cartesianFrameCoordinates t0 y0 vr vc t (b+t*v) 0) xCenter).trans
      (add_le_add hdrift hcurrent)
  have hrec := cartesianFrame_time_reconstruction t0 y0 vr vc s (b+s*v) hne
  have heq : cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 1-(s-t0-xCenter)=
      -(cartesianFrameCoordinates t0 y0 vr vc s (b+s*v) 0-xCenter) := by linarith
  rw [heq,abs_neg]
  linarith

end Submission.Lib.K4ScalarCoreAssembly
