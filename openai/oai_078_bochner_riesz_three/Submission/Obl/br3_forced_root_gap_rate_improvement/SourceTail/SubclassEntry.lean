-- Adapted from this LOT tree, obligation o139, session x0595, commit 5879264545b2fa3c1ddb6e481bcb056deb17112d
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SubclassEntry.lean
-- Earlier attributions retained; general tail absorption imported from accepted lib.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketCoherence
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.Cap.MixedEntry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Actual transported-position decay for an original source atom. The
source support radius is the class radius, with no special unit-window
normalization and no lower frequency cutoff. -/
theorem exists_source_displacement_entry_bound (B : ClassBounds) (hB : B.Valid) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (O : Fin S.m) (i : Fin S.n) (T : ℝ), 1 ≤ T →
      T * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖ →
      ‖S.pairing O (S.atom i)‖ ≤ C / T ^ (N + 3) := by
  have hR : 0 ≤ B.R := zero_le_one.trans hB.2.2.2.2.1
  obtain ⟨A₀, hA₀, hAgevrey⟩ := hB.2.2.2.2.2.2
  obtain ⟨C, hC, hentry⟩ := SourceTail.Cap.MixedEntry.exists_kernel_bound B.R B.R
    B.a₀ B.a₁ A₀ hR hR hB.1 hA₀ B.M B.M N
  refine ⟨C, hC, ?_⟩
  intro S hS O i T hT hd
  have hs := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have ht : 0 ≤ S.t := hB.2.1.le.trans hS.2.2.2.2.2.1
  have hsρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS ht
  have hs1 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_one hS
  have hlam := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.lam_pos hS
  have hp := inClass_phase hS
  have hphase : br3_restricted_root_packet_bounds.IsRootPhase
      B.a₀ B.a₁ A₀ S.σ S.ζ S.Φ :=
    ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      fun j q => (hp.2.2.2.2.2.1 j q).trans (hAgevrey j), hp.2.2.2.2.2.2⟩
  have hscale : S.lam * S.ρ0 ^ 2 = 1 := by
    rw [rho0_sq hS, mul_inv_cancel₀ hlam.ne']
  have ha := inClass_atomWindow hS i
  have ho := inClass_siteWindow hS O
  have h := hentry S.lam hlam S.σ hp.1 S.ζ S.Φ hphase (1 / 2) (S.c O)
    (by constructor <;> norm_num) ho.1 S.ρ0 S.ρt hs hs1 hsρ hscale
    (S.V i) (S.X i) (S.W O) (S.Y O) (S.η i) (S.ψ O)
    ha.1 ha.2.1 ho.2.2.1 ⟨ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩
    ⟨ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2⟩
  have hpair : SourceTail.Cap.MixedEntry.pairing S.Φ S.lam (1 / 2) (S.c O)
      S.ρ0 S.ρt (S.V i) (S.X i) (S.W O) (S.Y O) (S.η i) (S.ψ O) =
      S.pairing O (S.atom i) := by
    simp only [SourceTail.Cap.MixedEntry.pairing,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.atom, modelAtom,
      Complex.ofReal_inv]
  rw [hpair] at h
  by_cases hn : ‖S.V i - S.W O‖ ≤ 2 * B.R * S.ρt
  · rw [ite_eq_left hn] at h
    have hden : T ≤ 1 + ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖ / S.ρ0 := by
      have hh := (le_div_iff₀ hs).mpr hd
      linarith
    have hq : S.ρ0 / S.ρt ≤ 1 := (div_le_one hρ).mpr hsρ
    have hCq : C * (S.ρ0 / S.ρt) ≤ C := by nlinarith
    exact h.trans (div_le_div₀ (by positivity) hCq (by positivity)
      (pow_le_pow_left₀ (by linarith : 0 ≤ T) hden _))
  · rw [ite_eq_right hn] at h
    exact h.trans (by positivity)

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
