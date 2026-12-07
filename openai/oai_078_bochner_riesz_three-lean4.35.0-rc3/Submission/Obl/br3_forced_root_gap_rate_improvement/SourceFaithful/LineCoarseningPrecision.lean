-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/LineCoarseningPrecision.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.FaithfulLineCoarsening

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

namespace Cut

/-- Uniformly absorb the actual four-coordinate coarsening alphabet.
The small transport power may be chosen after this precision, provided
it is at most eta/8; all populations and laws come later. -/
theorem exists_line_coarsening_entropy_precision {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 →
      ∀ θ C : ℝ, 0 ≤ θ → θ ≤ η / 8 → 0 ≤ C → C ≤ K * ε ^ (-θ) →
        4 * Real.log (2 * ⌈C + 3⌉₊ + 1 : ℕ) ≤ η * Real.log (1 / ε) := by
  obtain ⟨ε₀, hε₀, hcost⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := 4 * Real.log (2 * K + 9)) (show 0 < η / 2 by positivity)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hsmall θ C hθ hθη hC hCK
  have hε1 : ε < 1 := hsmall.trans_le (min_le_right _ _)
  have hell : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε hε1)
  let T := ε ^ (-θ)
  have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by linarith)
  have hceil : (⌈C + 3⌉₊ : ℝ) ≤ C + 4 := by
    have hh := (Nat.ceil_lt_add_one (by linarith : 0 ≤ C + 3)).le
    linarith
  have hcount : ((2 * ⌈C + 3⌉₊ + 1 : ℕ) : ℝ) ≤ (2 * K + 9) * T := by
    push_cast
    change C ≤ K * T at hCK
    nlinarith
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 * ⌈C + 3⌉₊ + 1 : ℕ)) hcount
  have hlogT : Real.log T = θ * Real.log (1 / ε) := by
    dsimp only [T]
    rw [Real.log_rpow hε, one_div, Real.log_inv]
    ring
  rw [Real.log_mul (by positivity : 2 * K + 9 ≠ 0)
    (Real.rpow_pos_of_pos hε (-θ)).ne', hlogT] at hlog
  have hconst : 4 * Real.log (2 * K + 9) ≤ (η / 2) * Real.log (1 / ε) :=
    (div_le_iff₀ hell).mp (hcost ε hε hsmall).le
  nlinarith

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
