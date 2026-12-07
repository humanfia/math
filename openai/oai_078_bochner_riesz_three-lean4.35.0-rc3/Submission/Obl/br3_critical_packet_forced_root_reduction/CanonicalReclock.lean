/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/CanonicalReclock.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/CanonicalReclock.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.CanonicalRoot
import Submission.Obl.br3_critical_packet_forced_root_reduction.Reclock

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace PacketSystem

theorem reclock_inverse (S : PacketSystem) {d : ℝ} (he : 0 < S.ε) (hd : d ≠ 0) :
    (PacketSystem.reclock ((PacketSystem.reclock S) d)) d⁻¹ = S := by
  have hpow : (S.ε ^ d) ^ d⁻¹ = S.ε := by
    rw [← Real.rpow_mul he.le, mul_inv_cancel₀ hd, Real.rpow_one]
  have ht : (S.t / d) / d⁻¹ = S.t := by field_simp
  change { S with ε := (S.ε ^ d) ^ d⁻¹, t := (S.t / d) / d⁻¹ } = S
  simp only [hpow, ht]

/-- The change of depth units transports the whole family of root
certificates in both directions. -/
theorem rootBoundedS_reclock_iff (S : PacketSystem) {d γ K : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) :
    ((PacketSystem.reclock S) d).RootBoundedS γ (K / d) ↔ S.RootBoundedS γ K := by
  constructor
  · intro hK
    have hback := rootBoundedS_reclock ((PacketSystem.reclock S) d)
      (Real.rpow_pos_of_pos he d) (inv_pos.mpr hd) hK
    rw [reclock_inverse S he hd.ne'] at hback
    simpa only [div_inv_eq_mul, div_mul_cancel₀ _ hd.ne'] using hback
  · exact rootBoundedS_reclock S he hd

/-- The least coefficient-root certificate transforms exactly under
duration normalization. It remains the least certificate after rescaling. -/
theorem rootLevel_reclock (S : PacketSystem) {d γ : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) (hγ : 0 ≤ γ) (hell : 0 < S.ℓ) :
    (PacketSystem.rootLevel ((PacketSystem.reclock S) d)) γ = (PacketSystem.rootLevel S) γ / d := by
  have hell' : 0 < ((PacketSystem.reclock S) d).ℓ := by
    rw [ℓ_reclock S he]
    exact mul_pos hd hell
  apply le_antisymm
  · apply rootLevel_le hell'
    exact rootBoundedS_reclock S he hd (rootLevel_bounded S hγ hell)
  · apply (div_le_iff₀ hd).mpr
    apply rootLevel_le hell
    apply (rootBoundedS_reclock_iff S he hd).mp
    simpa only [mul_div_cancel_right₀ _ hd.ne'] using
      rootLevel_bounded ((PacketSystem.reclock S) d) hγ hell'

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
