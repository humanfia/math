-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/TransverseEntropy.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.PredictedTransversality
import Submission.Lib.BR3PacketScore.ListBound

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem

/-- The source-intersection ENTROPY required by alignment, directly from
actual normal strips, prediction, misalignment and literal root-cap counts.
The sample space may keep every old stochastic incoming label. No supplied
intersection list, intersection count or entropy estimate is assumed. -/
theorem exists_predicted_transverse_entropy_precision {h η Cstrip Cpredict : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hstrip : 0 < Cstrip) (hpredict : 0 ≤ Cpredict) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, 0 < S.ε → S.ε < min ε₀ 1 →
      ∀ γ g e : ℝ, 0 ≤ e - 2 * h - η → e - 2 * h - η ≤ S.HP / 2 →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((activeRootCap S U z w (e - 2 * h - η) (e - 2 * h - η)).card : ℝ) ≤
          (1 / S.ε) ^ (g - apWeight γ (e - 2 * h - η) (e - 2 * h - η))) →
      ∀ {Ω Q : Type} [Fintype Ω] [Fintype Q]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [MeasurableSpace Q] [MeasurableSingletonClass Q]
        (p : Ω → ℝ) (atom : Ω → Fin S.n) (query : Ω → Q)
        (actual assigned zvD zvE zxD zxE : Q → ℂ) (predict : Ω → ℂ),
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
        (∀ q, ‖actual q‖ = 1 ∧ ‖assigned q‖ = 1) →
        (∀ ω, 0 < p ω → ‖predict ω‖ = 1) →
        (∀ ω, 0 < p ω → S.co (atom ω) ≠ 0) →
        (∀ ω, 0 < p ω →
          |((planeComplex (S.V (atom ω)) - zvD (query ω)) * actual (query ω)).im| ≤ Cstrip * S.ε ^ e ∧
          |((planeComplex (S.V (atom ω)) - zvE (query ω)) * assigned (query ω)).im| ≤ Cstrip * S.ε ^ e ∧
          |((planeComplex (S.X (atom ω)) - zxD (query ω)) * actual (query ω)).im| ≤ Cstrip * S.ε ^ e ∧
          |((planeComplex (S.X (atom ω)) - zxE (query ω)) * assigned (query ω)).im| ≤ Cstrip * S.ε ^ e) →
        (∀ ω, 0 < p ω → S.ε ^ h ≤ |(assigned (query ω) / predict ω).im|) →
        (∀ ω, 0 < p ω → |(actual (query ω) / predict ω).im| ≤ Cpredict * S.ε ^ (4 * h)) →
        conditional (tableMeasure p) atom query ≤ (g - 2 * e + 4 * h + 2 * η) * S.ℓ := by
  classical
  obtain ⟨ε₀, hε₀, hcount⟩ := exists_predicted_transverse_root_count_precision hh hη hstrip hpredict
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hε hsmall γ g e hdepth hHP hcounts Ω Q _ _ _ _ _ _ p atom query
    actual assigned zvD zvE zxD zxE predict hp hsum hframes hpredictNorm hsource hstrips hfar hclose
  let list (q : Q) := transverseRootSources S e Cstrip (actual q) (assigned q)
    (zvD q) (zvE q) (zxD q) (zxE q)
  have hmem (ω : Ω) (hω : 0 < p ω) : atom ω ∈ list (query ω) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsource ω hω, hstrips ω hω⟩
  have hlist := Submission.Lib.BR3PacketScore.conditional_le_mean_log_lists
    p hp hsum atom query list hmem
  have hlog (ω : Ω) (hω : 0 < p ω) :
      Real.log ((list (query ω)).card : ℝ) ≤ (g - 2 * e + 4 * h + 2 * η) * S.ℓ := by
    have hc := hcount S hε hsmall γ g e hdepth hHP hcounts
      (assigned (query ω)) (actual (query ω)) (predict ω)
      (zvD (query ω)) (zvE (query ω)) (zxD (query ω)) (zxE (query ω))
      (hframes _).2 (hframes _).1 (hpredictNorm ω hω) (hfar ω hω) (hclose ω hω)
    have hpos : (0 : ℝ) < (list (query ω)).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨atom ω, hmem ω hω⟩)
    have hl := Real.log_le_log hpos hc
    rw [Real.log_rpow (one_div_pos.mpr hε)] at hl
    exact hl
  refine hlist.trans ?_
  calc
    _ ≤ ∑ ω, p ω * ((g - 2 * e + 4 * h + 2 * η) * S.ℓ) := by
      apply Finset.sum_le_sum
      intro ω _
      rcases (hp ω).eq_or_lt with hzero | hω
      · simp only [← hzero, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hlog ω hω) hω.le
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
