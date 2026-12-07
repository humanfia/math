-- Adapted from this LOT tree, obligation o139, session x0595, commit 80f43d279b65212ec0426bee00268e9c54e404ad
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/LineTransportTime.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Model
import Submission.Lib.BR3PacketAssembly.TimeBoxes

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

namespace PacketSystem

/-- The literal duration at which all dyadic box centers are separated. -/
noncomputable def lineTransportDuration (S : PacketSystem) : ℝ := S.t + Real.log 2 / S.ℓ

theorem rpow_lineTransportDuration {S : PacketSystem} (hε : 0 < S.ε) (hε1 : S.ε < 1) :
    S.ε ^ lineTransportDuration S = S.ε ^ S.t / 2 := by
  have hne : Real.log S.ε ≠ 0 := (Real.log_neg hε hε1).ne
  have hhalf : S.ε ^ (Real.log 2 / S.ℓ) = 1 / 2 := by
    rw [Real.rpow_def_of_pos hε]
    have hid : Real.log S.ε * (Real.log 2 / S.ℓ) = -Real.log 2 := by
      dsimp only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ℓ]
      rw [one_div, Real.log_inv]
      field_simp
    rw [hid, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  dsimp only [lineTransportDuration]
  rw [Real.rpow_add hε, hhalf]
  ring

theorem rpow_add_lineTransportDuration {S : PacketSystem} (hε : 0 < S.ε) (hε1 : S.ε < 1)
    (a : ℝ) : S.ε ^ (a + lineTransportDuration S) = S.ε ^ (a + S.t) / 2 := by
  rw [Real.rpow_add hε, rpow_lineTransportDuration hε hε1, Real.rpow_add hε]
  ring

/-- Every pair of distinct actual box centers has the separation
required at the slightly increased duration. No parity restriction. -/
theorem lineTransportDuration_separated {S : PacketSystem}
    (hε : 0 < S.ε) (hε1 : S.ε < 1) (ht : 0 ≤ S.t) {k l : ℤ} (hne : k ≠ l) :
    S.ε ^ lineTransportDuration S ≤ |S.boxCenter k - S.boxCenter l| := by
  have hN : (0 : ℝ) < 2 ^ S.nt := by positivity
  have hcount : (2 : ℝ) ^ S.nt ≤ 2 * S.ε ^ (-S.t) :=
    Submission.Lib.BR3PacketAssembly.TimeBoxes.box_count_bound hε hε1.le ht
  have hprod := mul_le_mul_of_nonneg_right hcount (Real.rpow_pos_of_pos hε S.t).le
  have hcancel : S.ε ^ (-S.t) * S.ε ^ S.t = 1 := by
    rw [← Real.rpow_add hε]
    simp
  have hmul : S.ε ^ S.t * (2 : ℝ) ^ S.nt ≤ 2 := by nlinarith
  have hhalf : S.ε ^ S.t / 2 ≤ 1 / (2 : ℝ) ^ S.nt := by
    apply (div_le_div_iff₀ (by norm_num) hN).mpr
    simpa only [one_mul] using hmul
  have hdiff : |S.boxCenter k - S.boxCenter l| = |(k : ℝ) - l| / (2 : ℝ) ^ S.nt :=
    Submission.Lib.BR3PacketAssembly.TimeBoxes.abs_center_sub S.nt k l
  have hint : (1 : ℤ) ≤ |k - l| := Int.one_le_abs (sub_ne_zero.mpr hne)
  have hreal : (1 : ℝ) ≤ |(k : ℝ) - l| := by exact_mod_cast hint
  rw [rpow_lineTransportDuration hε hε1, hdiff]
  exact hhalf.trans (div_le_div_of_nonneg_right hreal hN.le)

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
