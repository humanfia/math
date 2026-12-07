-- Adapted from this LOT tree, obligation o139, session x0595, commit 5879264545b2fa3c1ddb6e481bcb056deb17112d
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SourcePrecision.lean
-- Earlier attributions retained; general tail absorption imported from accepted lib.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Model
import Submission.Lib.BR3RootAlignment.TailAbsorption
import Submission.Obl.br3_packet_preliminary_rate.Scales
import Submission.Obl.br3_packet_preliminary_rate.Counting

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- A natural source scale expressed in precision-depth coordinates. -/
theorem rho0_eq_eps_rpow {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B) :
    S.ρ0 = S.ε ^ (S.HP / 2) := by
  have hlam := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.lam_pos hS
  have hs := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hell := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hHP : S.HP * S.ℓ = Real.log S.lam := div_mul_cancel₀ _ hell.ne'
  apply Real.log_injOn_pos hs (Real.rpow_pos_of_pos hS.1 _)
  rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_rho0_eq hS,
    Real.log_rpow hS.1, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
  ring

/-- A polynomial source count, using the actual colored root separation. -/
theorem card_source_polynomial {S : PacketSystem} {B : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) :
    (S.n : ℝ) ≤ (B.J * (10 * B.R) ^ 4) * S.ε ^ (-2 * B.Hhi) := by
  have hs := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hs1 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_one hS
  have hR := hB.2.2.2.2.1
  have hbase : 8 * (B.R / S.ρ0) + 2 ≤ 10 * B.R / S.ρ0 := by
    rw [le_div_iff₀ hs]
    have hh : (B.R / S.ρ0) * S.ρ0 = B.R := div_mul_cancel₀ _ hs.ne'
    nlinarith
  have hcount := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.card_atoms_le hB hS
  have hrough : (S.n : ℝ) ≤ B.J * (10 * B.R) ^ 4 / S.ρ0 ^ 4 := by
    calc
      _ ≤ B.J * ((10 * B.R / S.ρ0) ^ 2 * (10 * B.R / S.ρ0) ^ 2) := by
        refine hcount.trans ?_
        gcongr
      _ = _ := by ring
  have hpow : S.ρ0 ^ 4 = S.ε ^ (2 * S.HP) := by
    rw [rho0_eq_eps_rpow hS, ← Real.rpow_natCast, ← Real.rpow_mul hS.1.le]
    congr 1
    norm_num
    ring
  have heq : (S.ρ0 ^ 4)⁻¹ = S.ε ^ (-2 * S.HP) := by
    rw [hpow, ← Real.rpow_neg hS.1.le]
    congr 1
    ring
  have hexp : S.ε ^ (-2 * S.HP) ≤ S.ε ^ (-2 * B.Hhi) :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith [hS.2.2.2.2.1])
  calc
    _ ≤ B.J * (10 * B.R) ^ 4 / S.ρ0 ^ 4 := hrough
    _ = (B.J * (10 * B.R) ^ 4) * S.ε ^ (-2 * S.HP) := by rw [div_eq_mul_inv, heq]
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
