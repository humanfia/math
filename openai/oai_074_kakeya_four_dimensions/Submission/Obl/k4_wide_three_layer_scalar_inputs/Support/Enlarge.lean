import Submission.Obl.k4_wide_three_layer_scalar_inputs.Support.Input

namespace Submission.Obl.k4_wide_three_layer_scalar_inputs.Support

open MeasureTheory Set Filter
open Submission.Obl.k4_critical_conditional_row_preparation

noncomputable section

namespace ComparedBlock

variable {α : Type} [MeasurableSpace α] {cfg : Data α} {k : ℕ} {s u v χ H H' : ℝ}

/-- Enlarge only the common loss budget, keeping the original block, law, labels,
predictions, offsets, and all reference measures. -/
def enlarge (C : ComparedBlock cfg k s u v χ H) (hN : 0 ≤ cfg.N k) (hHH : H ≤ H') :
    ComparedBlock cfg k s u v χ H' where
  i := C.i
  L := C.L
  hL := C.hL
  L_bd := fun e => (C.L_bd e).trans
    (mul_le_mul_of_nonneg_right hHH (Real.rpow_nonneg hN _))
  H_one := C.H_one.trans hHH
  lam := C.lam
  lam_le := C.lam_le
  lam_supp := C.lam_supp
  lam_mass := (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (inv_anti₀ (zero_lt_one.trans_le C.H_one) hHH)) le_rfl).trans C.lam_mass
  Γ := C.Γ
  instΓ := C.instΓ
  Λ := C.Λ
  instΛ := C.instΛ
  lab := C.lab
  lab_meas := C.lab_meas
  crs := C.crs
  chartOf := C.chartOf
  chart_ae := C.chart_ae
  tc := C.tc
  pc := C.pc
  D1 := C.D1
  D2 := C.D2
  tc_bd := fun γ e => (C.tc_bd γ e).trans hHH
  pc_bd := fun γ e => (C.pc_bd γ e).trans hHH
  fit1 := C.fit1.mono fun p hp => hp.trans
    (mul_le_mul_of_nonneg_right hHH (Real.rpow_nonneg hN _))
  fit2 := C.fit2.mono fun p hp => hp.trans
    (mul_le_mul_of_nonneg_right hHH (Real.rpow_nonneg hN _))
  coarse_list := by
    intro z3 z0
    obtain ⟨G, hcard, hmem⟩ := C.coarse_list z3 z0
    exact ⟨G, hcard.trans hHH, hmem⟩
  offset1_list := by
    intro z3 z0 γ
    obtain ⟨F, hcard, hmem⟩ := C.offset1_list z3 z0 γ
    exact ⟨F, hcard.trans (mul_le_mul_of_nonneg_right hHH (Real.rpow_nonneg hN _)), hmem⟩
  offset2_list := by
    intro z3 z0 γ
    obtain ⟨F, hcard, hmem⟩ := C.offset2_list z3 z0 γ
    exact ⟨F, hcard.trans (mul_le_mul_of_nonneg_right hHH (Real.rpow_nonneg hN _)), hmem⟩

end ComparedBlock

end

end Submission.Obl.k4_wide_three_layer_scalar_inputs.Support
