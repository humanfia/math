-- Adapted from this LOT tree, obligation o139, session x0595, commit 5879264545b2fa3c1ddb6e481bcb056deb17112d
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/TransportPrecision.lean
-- Earlier attributions retained; general tail absorption imported from accepted lib.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SourcePrecision

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Fix the tail order before its analytic constant. The actual source
count is absorbed into the polynomial enlargement, uniformly over systems. -/
theorem exists_transport_tail_order (B : ClassBounds) (hB : B.Valid)
    {δ A : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ C : ℝ, 0 ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
        C / (S.ε ^ (-δ)) ^ (2 * (N + 3)) * S.n ≤ S.ε ^ A / 4 := by
  obtain ⟨N, hN⟩ := Submission.Lib.BR3RootAlignment.exists_root_tail_order (A := A + 2 * B.Hhi) hδ
  refine ⟨N, ?_⟩
  intro C hC
  let K := B.J * (10 * B.R) ^ 4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨ε₀, hε₀, htail⟩ := hN (2 * C * K + 1) (by positivity)
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hε
  let T := S.ε ^ (-δ)
  have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le (by linarith)
  have hsmall := htail S.ε hS.1 hε
  have hcount := card_source_polynomial hB hS
  have hden : T ^ (2 * (N + 1)) ≤ T ^ (2 * (N + 3)) :=
    pow_le_pow_right₀ hT (by omega)
  have hdiv : C / T ^ (2 * (N + 3)) ≤ C / T ^ (2 * (N + 1)) :=
    div_le_div_of_nonneg_left hC (by positivity) hden
  have hconst : C * K / T ^ (2 * (N + 1)) ≤ S.ε ^ (A + 2 * B.Hhi) / 4 := by
    have hnum := (div_le_iff₀ (by positivity : 0 < T ^ (2 * (N + 1)))).mp hsmall
    apply (div_le_iff₀ (by positivity : 0 < T ^ (2 * (N + 1)))).mpr
    nlinarith
  calc
    _ ≤ (C / T ^ (2 * (N + 3))) * (K * S.ε ^ (-2 * B.Hhi)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ (C / T ^ (2 * (N + 1))) * (K * S.ε ^ (-2 * B.Hhi)) :=
      mul_le_mul_of_nonneg_right hdiv (mul_nonneg hK (Real.rpow_pos_of_pos hS.1 _).le)
    _ = (C * K / T ^ (2 * (N + 1))) * S.ε ^ (-2 * B.Hhi) := by ring
    _ ≤ (S.ε ^ (A + 2 * B.Hhi) / 4) * S.ε ^ (-2 * B.Hhi) :=
      mul_le_mul_of_nonneg_right hconst (Real.rpow_pos_of_pos hS.1 _).le
    _ = S.ε ^ A / 4 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hS.1]
      congr 2
      ring

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
