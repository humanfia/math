/-
Adapted from: here:o016

Finite coefficient/class preparation developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/Quantization.lean.
Accepted greedy, fiber subdivision, winner, and precision lemmas are imported.
-/

import Mathlib

namespace Submission.Lib.BR3PacketClasses

/-- A numerical upper-bin tag in a fixed alphabet. Clipping only supplies
a value outside the stated depth range. -/
noncomputable def ceilTag (H xi x : ℝ) : Fin (⌈H/xi⌉₊+1) :=
  ⟨min ⌈x/xi⌉₊ ⌈H/xi⌉₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem ceilTag_val {H xi x : ℝ} (hxi : 0 < xi) (hx : x ≤ H) :
    (ceilTag H xi x).val=⌈x/xi⌉₊ := by
  exact min_eq_left (Nat.ceil_mono (div_le_div_of_nonneg_right hx hxi.le))

theorem ceilTag_bounds {H xi x : ℝ} (hxi : 0 < xi) (hx0 : 0 ≤ x) (hx : x ≤ H) :
    ((ceilTag H xi x).val : ℝ)*xi-xi < x ∧
      x ≤ ((ceilTag H xi x).val : ℝ)*xi := by
  rw [ceilTag_val hxi hx]
  have hlow := Nat.le_ceil (x/xi)
  have hhigh := Nat.ceil_lt_add_one (div_nonneg hx0 hxi.le)
  constructor
  · have hh := (mul_lt_mul_iff_of_pos_right hxi).mpr hhigh
    rw [add_mul, div_mul_cancel₀ _ hxi.ne'] at hh
    linarith
  · exact (div_le_iff₀ hxi).mp hlow

/-- Within the allowed range the numerical tag is exactly the half-open
maximum bin, including the bin at depth zero. -/
theorem ceilTag_eq_iff {H xi x : ℝ} (hxi : 0 < xi) (hx0 : 0 ≤ x) (hx : x ≤ H)
    (j : Fin (⌈H/xi⌉₊+1)) :
    ceilTag H xi x=j ↔ (j.val : ℝ)*xi-xi < x ∧ x ≤ (j.val : ℝ)*xi := by
  constructor
  · intro h
    simpa only [h] using ceilTag_bounds hxi hx0 hx
  · rintro ⟨hlo,hhi⟩
    apply Fin.ext
    rw [ceilTag_val hxi hx]
    apply le_antisymm
    · exact Nat.ceil_le.mpr ((div_le_iff₀ hxi).mpr hhi)
    · by_contra hnot
      have hj : ⌈x/xi⌉₊+1 ≤ j.val := by omega
      have hceil := Nat.le_ceil (x/xi)
      have hcast : (⌈x/xi⌉₊ : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast hj
      have hmul := mul_le_mul_of_nonneg_right hcast hxi.le
      have hxceil := (div_le_iff₀ hxi).mp hceil
      nlinarith

end Submission.Lib.BR3PacketClasses
