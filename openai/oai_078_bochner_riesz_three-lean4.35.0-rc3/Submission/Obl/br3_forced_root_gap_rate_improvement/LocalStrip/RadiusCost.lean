import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.IncomingGeometric
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.CandidateNonempty
import Submission.Lib.BR3PacketCut.IntersectionEntropy

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped Classical

/-- The integer position-query radius used in the native entropy lists. -/
noncomputable def radiusCount (ε θ R : ℝ) : ℕ := ⌈ε ^ (-θ) + 2 * R + 3⌉₊

theorem radiusCount_log_le {ε θ R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : 0 ≤ θ) (hR : 0 ≤ R) :
    Real.log (2 * radiusCount ε θ R + 1 : ℕ) ≤
      Real.log (4 * R + 13) + θ * Real.log (1 / ε) := by
  have hT : 1 ≤ ε ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)
  have hn : radiusCount ε θ R ≤ ⌈(2 * R + 4) * ε ^ (-θ)⌉₊ :=
    Nat.ceil_mono (by nlinarith [mul_nonneg hR (sub_nonneg.mpr hT)])
  have hbound : 2 * radiusCount ε θ R + 1 ≤ 2 * (⌈(2 * R + 4) * ε ^ (-θ)⌉₊ + 1) + 1 := by omega
  calc
    _ ≤ Real.log (2 * (⌈(2 * R + 4) * ε ^ (-θ)⌉₊ + 1) + 1 : ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hbound)
    _ ≤ θ * Real.log (1 / ε) + Real.log (2 * (2 * R + 4) + 5) :=
      Submission.Lib.BR3PacketCut.Information.rounded_grid_log_bound hε hε1 hθ (by positivity)
    _ = _ := by
      rw [show 2 * (2 * R + 4) + 5 = 4 * R + 13 by ring]
      ring

/-- All fixed list, coherence and mass constants are absorbed after
the analytic class is fixed, uniformly over every truncation exponent. -/
theorem exists_radius_cost_precision {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (fixedCost : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε θ : ℝ, 0 < ε → ε < min ε₀ 1 → 0 ≤ θ →
      3 * Real.log (2 * radiusCount ε θ R + 1 : ℕ) + fixedCost ≤
        (3 * θ + η) * Real.log (1 / ε) := by
  obtain ⟨ε₀, hε₀, H⟩ := Chain.exists_const_le_log (c := 3 * Real.log (4 * R + 13) + fixedCost) hη
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε θ hε hsmall hθ
  have hf := H ε hε (hsmall.trans_le (min_le_left _ _))
  have hn := radiusCount_log_le hε (hsmall.trans_le (min_le_right _ _)).le hθ hR
  nlinarith only [hf, hn]

/-- The integer radius dominates the actual position-cell query bound. -/
theorem radiusCount_query_bound {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) (θ R : ℝ) :
    (((S.ε ^ (-θ) + 2 * R + 1) * S.ρ0 + S.ρ0) / S.ρ0 + 1) ≤
      radiusCount S.ε θ R := by
  have hp := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have he : (((S.ε ^ (-θ) + 2 * R + 1) * S.ρ0 + S.ρ0) / S.ρ0 + 1) =
      S.ε ^ (-θ) + 2 * R + 3 := by
    field_simp
    ring
  rw [he]
  exact Nat.le_ceil _

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
