/-
Adapted from: here:o016

Finite coefficient/class preparation developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/MassBins.lean.
Accepted greedy, fiber subdivision, winner, and precision lemmas are imported.
-/

import Submission.Lib.BR3PacketClasses.Quantization

namespace Submission.Lib.BR3PacketClasses

/-- Coefficient depth relative to one positive reference energy. -/
noncomputable def massDepth (e E a : ℝ) : ℝ :=
  (Real.log E-Real.log a)/Real.log (1/e)

theorem massDepth_bounds {e E F a : ℝ} (he : 0 < e) (he1 : e < 1)
    (hE : 0 < E) (hlow : e^F*E ≤ a) (hhigh : a ≤ E) :
    0 < a ∧ 0 ≤ massDepth e E a ∧ massDepth e E a ≤ F := by
  have ha : 0 < a := (mul_pos (Real.rpow_pos_of_pos he _) hE).trans_le hlow
  have hell : 0 < Real.log (1/e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hlo := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos he _) hE) hlow
  have hhi := Real.log_le_log ha hhigh
  have hloge : Real.log e = -Real.log (1/e) := by simp [one_div]
  rw [Real.log_mul (Real.rpow_pos_of_pos he _).ne' hE.ne', Real.log_rpow he, hloge] at hlo
  exact ⟨ha, div_nonneg (by linarith) hell.le, (div_le_iff₀ hell).mpr (by linarith)⟩

/-- The actual coefficient mass bin uses a fixed finite numerical alphabet. -/
noncomputable def massTag (F xi e E a : ℝ) : Fin (⌈F/xi⌉₊+1) :=
  ceilTag F xi (massDepth e E a)

noncomputable def binMass (e E xi : ℝ) {L : ℕ} (k : Fin L) : ℝ :=
  E*e^((k.val : ℝ)*xi)

theorem binMass_pos {e E xi : ℝ} {L : ℕ} (he : 0 < e) (hE : 0 < E) (k : Fin L) :
    0 < binMass e E xi k := mul_pos hE (Real.rpow_pos_of_pos he _)

/-- Every occupied coefficient lies between its bin mass and that mass
times `e^(-xi)`; the endpoints at depth zero are included. -/
theorem massTag_bounds {e E F xi a : ℝ} (he : 0 < e) (he1 : e < 1)
    (hE : 0 < E) (hxi : 0 < xi) (hlow : e^F*E ≤ a) (hhigh : a ≤ E) :
    binMass e E xi (massTag F xi e E a) ≤ a ∧
      a ≤ e^(-xi)*binMass e E xi (massTag F xi e E a) := by
  obtain ⟨ha,hd0,hdF⟩ := massDepth_bounds he he1 hE hlow hhigh
  have hb := ceilTag_bounds hxi hd0 hdF
  have hell : 0 < Real.log (1/e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hdepth : massDepth e E a*Real.log (1/e)=Real.log E-Real.log a := by
    exact div_mul_cancel₀ _ hell.ne'
  have hloge : Real.log e = -Real.log (1/e) := by simp [one_div]
  have hm := binMass_pos (xi:=xi) he hE (massTag F xi e E a)
  have hlogm : Real.log (binMass e E xi (massTag F xi e E a)) =
      Real.log E-((massTag F xi e E a).val : ℝ)*xi*Real.log (1/e) := by
    rw [binMass, Real.log_mul hE.ne' (Real.rpow_pos_of_pos he _).ne',
      Real.log_rpow he, hloge]
    ring
  change ((massTag F xi e E a).val : ℝ)*xi-xi < massDepth e E a ∧
    massDepth e E a ≤ ((massTag F xi e E a).val : ℝ)*xi at hb
  constructor
  · apply (Real.log_le_log_iff hm ha).mp
    rw [hlogm]
    nlinarith [mul_le_mul_of_nonneg_right hb.2 hell.le]
  · apply (Real.log_le_log_iff ha (mul_pos (Real.rpow_pos_of_pos he _) hm)).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos he _).ne' hm.ne', Real.log_rpow he, hloge, hlogm]
    nlinarith [mul_lt_mul_of_pos_right hb.1 hell]

end Submission.Lib.BR3PacketClasses
