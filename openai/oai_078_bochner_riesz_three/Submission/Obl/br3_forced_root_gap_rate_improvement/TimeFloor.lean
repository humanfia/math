-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/TimeFloor.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Model

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

namespace ClassBounds

/-- Reuse the analytic bounds at a prescribed positive duration floor. -/
noncomputable def atTimeFloor (B : ClassBounds) (τ : ℝ) : ClassBounds :=
  { B with tlo := τ, Hlo := τ, Hhi := max B.Hhi τ }

theorem valid_atTimeFloor {B : ClassBounds} (hB : B.Valid) {τ : ℝ} (hτ : 0 < τ) :
    (atTimeFloor B τ).Valid :=
  ⟨hB.1, hτ, le_rfl, le_max_right _ _, hB.2.2.2.2.1, hB.2.2.2.2.2.1,
    hB.2.2.2.2.2.2⟩

end ClassBounds

namespace PacketSystem

theorem inClass_atTimeFloor {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {τ : ℝ} (ht : τ ≤ S.t) : S.InClass (ClassBounds.atTimeFloor B τ) := by
  obtain ⟨he, he1, hlam, _, hHhi, _, htHP, hphase, hcol, hsep, hroot, hscol, hssep, hsite⟩ := hS
  exact ⟨he, he1, hlam, ht.trans htHP, hHhi.trans (le_max_left _ _), ht, htHP,
    hphase, hcol, hsep, hroot, hscol, hssep, hsite⟩

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
