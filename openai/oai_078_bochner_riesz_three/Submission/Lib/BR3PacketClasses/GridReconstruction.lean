/-
Adapted from: here:o016

Native finite grid comparisons developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/GridReconstruction.lean.
Accepted grid entropy and numerical-tag precision are imported.
-/

import Submission.Lib.BR3PacketFinite.Prediction

namespace Submission.Lib.BR3PacketClasses

/-- Lower-corner reconstruction for the actual translated floor grid. -/
noncomputable def gridReference (width shift : ℝ) (cell : ℤ) : ℝ :=
  width*((cell : ℝ)+shift)

theorem gridReference_error {width shift x : ℝ} (hw : 0 < width) :
    |x-gridReference width shift ⌊x/width-shift⌋| ≤ width := by
  have hlo := mul_le_mul_of_nonneg_right (Int.floor_le (x/width-shift)) hw.le
  have hhi := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x/width-shift)) hw
  rw [sub_mul,div_mul_cancel₀ _ hw.ne'] at hlo
  rw [add_mul,sub_mul,div_mul_cancel₀ _ hw.ne'] at hhi
  apply abs_le.mpr
  dsimp only [gridReference]
  constructor <;> nlinarith

/-- An actual reconstruction error gives an integer localizer predictor. -/
theorem index_prediction_of_reference {s x ref R L : ℝ} {j : ℤ}
    (hs : 0 < s) (hnear : |x-s*(j : ℝ)| ≤ R*s) (hgrid : |x-ref| ≤ L*s) :
    |j-⌊ref/s⌋| ≤ ((⌈R+L⌉₊+1 : ℕ) : ℤ) := by
  have hnear' : |s*(j : ℝ)-x| ≤ R*s := by simpa only [abs_sub_comm] using hnear
  have htriangle : |s*(j : ℝ)-ref| ≤ (R+L)*s := by
    calc
      _ ≤ |s*(j : ℝ)-x|+|x-ref| := abs_sub_le _ _ _
      _ ≤ R*s+L*s := add_le_add hnear' hgrid
      _ = (R+L)*s := by ring
  have hceil : R+L ≤ (⌈R+L⌉₊ : ℝ) := Nat.le_ceil _
  have hh := Submission.Lib.BR3PacketFinite.scaled_floor_prediction_error hs
    (htriangle.trans (mul_le_mul_of_nonneg_right hceil hs.le))
  have hj : ⌊s*(j : ℝ)/s⌋=j := by
    rw [show s*(j : ℝ)/s=(j : ℝ) by field_simp]
    exact Int.floor_intCast j
  simpa only [hj,Nat.cast_add,Nat.cast_one] using hh

/-- A literal new coarse cell predicts the old localizer lattice index.
The new mesh may be any smaller fixed multiple of the old mesh. -/
theorem lattice_index_prediction {s width shift x R L : ℝ} {j cell : ℤ}
    (hs : 0 < s) (hw : 0 < width) (hwHi : width ≤ L*s)
    (hcell : cell=⌊x/width-shift⌋) (hnear : |x-s*(j : ℝ)| ≤ R*s) :
    |j-⌊gridReference width shift cell/s⌋| ≤ ((⌈R+L⌉₊+1 : ℕ) : ℤ) := by
  apply index_prediction_of_reference hs hnear
  rw [hcell]
  exact (gridReference_error hw).trans hwHi

end Submission.Lib.BR3PacketClasses
