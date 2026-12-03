/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootScale.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootScale.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Growth

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace PacketSystem

/-- The coefficient root's literal natural scale equals the precision to
half its Planck depth. -/
theorem ρ0_eq_rpow_HP_half (S : PacketSystem)
    (he : 0 < S.ε) (he1 : S.ε < 1) (hlam : 0 < S.lam) :
    S.ρ0 = S.ε ^ (S.HP / 2) := by
  have hell : 0 < S.ℓ := Real.log_pos ((one_lt_div he).mpr he1)
  have hlog : Real.log S.ε = -S.ℓ := by
    simp only [ℓ, one_div, Real.log_inv, neg_neg]
  rw [ρ0, Real.rpow_def_of_pos hlam, Real.rpow_def_of_pos he]
  congr 1
  rw [hlog]
  unfold HP
  field_simp [hell.ne']
  <;> ring

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
