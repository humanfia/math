import Submission.Obl.br3_critical_packet_forced_root_reduction.Systems

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace ClassBounds

/-- The analytic bounds of a class restricted to one exact positive time. -/
def atFixedTime (B : ClassBounds) (t : ℝ) : ClassBounds :=
  { B with tlo := t, Hlo := max B.Hlo t }

theorem valid_atFixedTime {B : ClassBounds} (hB : B.Valid) {t : ℝ}
    (ht : 0 < t) (hthi : t ≤ B.Hhi) : (atFixedTime B t).Valid := by
  exact ⟨hB.1, ht, le_max_right _ _, max_le hB.2.2.2.1 hthi,
    hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2⟩

end ClassBounds

theorem PacketSystem.inClass_atFixedTime {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {t : ℝ} (ht : S.t = t) : S.InClass (ClassBounds.atFixedTime B t) := by
  refine ⟨hS.1, hS.2.1, hS.2.2.1, max_le hS.2.2.2.1 ?_, hS.2.2.2.2.1,
    ?_, hS.2.2.2.2.2.2⟩
  · rw [← ht]
    exact hS.2.2.2.2.2.2.1
  · change t ≤ S.t
    exact ht.ge

end Submission.Obl.br3_critical_packet_forced_root_reduction
