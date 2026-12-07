/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootTestReclock.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootTestReclock.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.RootTest
import Submission.Obl.br3_critical_packet_forced_root_reduction.Reclock

/-! Exact transport of stochastic coefficient-root tests under a change of depth units. -/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace CoefficientRootTest

noncomputable abbrev reclock {S : PacketSystem} (T : CoefficientRootTest S) (d : ℝ) :
    CoefficientRootTest ((PacketSystem.reclock S) d) :=
  { T with b := fun j => T.b j / d, a := fun j => T.a j / d }

theorem valid_reclock {S : PacketSystem} {T : CoefficientRootTest S}
    (hT : T.Valid) {d : ℝ} (he : 0 < S.ε) (hd : 0 < d) :
    (T.reclock d).Valid := by
  refine ⟨hT.1, hT.2.1, ?_, ?_⟩
  · intro j
    refine ⟨div_nonneg (hT.2.2.1 j).1 hd.le,
      div_le_div_of_nonneg_right (hT.2.2.1 j).2.1 hd.le, ?_⟩
    change T.a j / d ≤ ((PacketSystem.reclock S) d).HP / 2
    rw [PacketSystem.HP_reclock S he]
    convert div_le_div_of_nonneg_right (hT.2.2.1 j).2.2 hd.le using 1 <;> ring
  · intro i j hij
    have hh := hT.2.2.2 i j hij
    simpa only [reclock, PacketSystem.depth_reclock S he hd.ne'] using hh

theorem wide_reclock {S : PacketSystem} {T : CoefficientRootTest S}
    {α d : ℝ} (hT : T.Wide α) (he : 0 < S.ε) (hd : 0 < d) :
    (T.reclock d).Wide (α / d) := by
  intro j
  change ((PacketSystem.reclock S) d).HP / 2 - α / d ≤ T.b j / d
  rw [PacketSystem.HP_reclock S he]
  convert div_le_div_of_nonneg_right (hT j) hd.le using 1 <;> ring

theorem score_reclock {S : PacketSystem} (T : CoefficientRootTest S)
    (γ : ℝ) {d : ℝ} (he : 0 < S.ε) (hd : d ≠ 0) :
    (T.reclock d).score γ = T.score γ / d := by
  have hw (j : Fin T.labels) : apWeight γ (T.b j / d) (T.a j / d) =
      apWeight γ (T.b j) (T.a j) / d := by
    unfold apWeight
    ring
  unfold score rootScoreNat
  simp only [PacketSystem.ℓ_reclock S he, reclock]
  simp_rw [hw, ← mul_div_assoc, ← Finset.sum_div]
  field_simp

end CoefficientRootTest

end Submission.Obl.br3_critical_packet_forced_root_reduction
