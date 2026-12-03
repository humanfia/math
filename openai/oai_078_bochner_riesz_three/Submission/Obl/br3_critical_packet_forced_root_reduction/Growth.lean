/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Growth.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/Growth.lean.
The earlier provenance in the source is preserved below.
-/

/-
Adapted from this LOT tree, o084, session x0326, branch x0326 at 9fd7d1a6bd71.
Source: Submission/Obl/br3_gevrey_unit_population_moment/Packet/Growth.lean
The earlier provenance recorded below is preserved. Only names/imports were
changed and declarations unrelated to the critical cut were omitted.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Systems

-- Adapted from this tree's obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- branch x0229, commit 6748492, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Growth.lean
-- (session x0229). Only the namespace and the module paths were changed.

/-!
# The growth rate as an infimum

`PacketGrowth γ β` is monotone in `β` and closed under limits from above.  Hence, if
the preliminary rate `1` is valid (paper, Proposition 9.6) and every valid rate above
`γ/2` can be improved (the contradiction argument of Sections 10-11, with the
saturating systems supplied by the failure of every smaller rate), then the rate `γ/2`
is valid.  This replaces the supremum `β_q` of the paper by the infimum of the valid
rates; the two arguments are the same.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

theorem t_pos_of_inClass (hB : B.Valid) (hS : S.InClass B) : 0 < S.t :=
  lt_of_lt_of_le hB.2.1 hS.2.2.2.2.2.1

theorem ℓ_pos_of_inClass (hS : S.InClass B) : 0 < S.ℓ := by
  have h0 := hS.1
  have h1 := hS.2.1
  unfold ℓ
  apply Real.log_pos
  rw [lt_div_iff₀ h0]
  linarith

end PacketSystem

/-- Monotonicity of the valid rates. -/
theorem PacketGrowth.mono {γ β β' : ℝ} (h : PacketGrowth γ β) (hle : β ≤ β') :
    PacketGrowth γ β' := by
  intro B hB ν hν
  obtain ⟨ε₀, hε₀, H⟩ := h B hB ν hν
  refine ⟨ε₀, hε₀, fun S hS hε K hK k π D hπ => ?_⟩
  have h1 := H S hS hε K hK k π D hπ
  have ht := PacketSystem.t_pos_of_inClass hB hS
  have hℓ := PacketSystem.ℓ_pos_of_inClass hS
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ hℓ.le
  nlinarith

/-- A rate is valid if every larger rate is. -/
theorem PacketGrowth.of_forall_gt {γ β : ℝ} (h : ∀ β', β < β' → PacketGrowth γ β') :
    PacketGrowth γ β := by
  intro B hB ν hν
  obtain ⟨ε₀, hε₀, H⟩ := h (β + ν / 2) (by linarith) B hB (ν / 2) (by linarith)
  refine ⟨ε₀, hε₀, fun S hS hε K hK k π D hπ => ?_⟩
  have h1 := H S hS hε K hK k π D hπ
  have : β + ν / 2 + ν / 2 = β + ν := by ring
  rwa [this] at h1

end Submission.Obl.br3_critical_packet_forced_root_reduction
