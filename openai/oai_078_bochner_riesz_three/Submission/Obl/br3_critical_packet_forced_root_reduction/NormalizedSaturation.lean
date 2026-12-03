/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/NormalizedSaturation.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/NormalizedSaturation.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.ReclockClass
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
Saturation arrays with literal duration one. Each outer row has one fixed
analytic class, even though the durations of its original countertests vary.
The change of units preserves scores exactly and keeps the frequency fixed.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open Filter

namespace ScoreTest

theorem precision_tendsto_unitDuration {B : ClassBounds} {γ : ℝ}
    (hB : B.Valid) (tests : ℕ → ScoreTest)
    (hvalid : ∀ n, (tests n).Valid B γ)
    (hlim : Tendsto (fun n => (tests n).system.ε) atTop (nhds 0)) :
    Tendsto (fun n => (ScoreTest.unitDuration (tests n)).system.ε) atTop (nhds 0) := by
  have hpow : Tendsto (fun n => (tests n).system.ε ^ B.tlo) atTop (nhds 0) := by
    have h := (Real.continuous_rpow_const hB.2.1.le).continuousAt.tendsto.comp hlim
    simpa only [Real.zero_rpow hB.2.1.ne', Function.comp_def] using h
  apply squeeze_zero _ _ hpow
  · intro n
    exact (Real.rpow_pos_of_pos (hvalid n).1.1 _).le
  · intro n
    exact Real.rpow_le_rpow_of_exponent_ge (hvalid n).1.1 (hvalid n).1.2.1.le
      (hvalid n).1.2.2.2.2.2.1

end ScoreTest

/-- A valid rate with no improvement admits a duration-one saturation row
in one fixed enlarged class. The upper and lower comparisons are literal
scores of the original physical tests, expressed in the new depth units. -/
theorem exists_unit_saturation_row {γ β η : ℝ}
    (hgrowth : PacketGrowth γ β)
    (hfail : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ))
    (hη : 0 < η) :
    ∃ B : ClassBounds, B.Valid ∧ ∃ tests : ℕ → ScoreTest,
      Tendsto (fun n => (tests n).system.ε) atTop (nhds 0) ∧
      ∀ n : ℕ, (tests n).Valid B γ ∧ (tests n).system.t = 1 ∧
        ((tests n).rootBound + (β - η) * (tests n).system.t) *
          (tests n).system.ℓ < (tests n).score γ ∧
        (tests n).score γ ≤
          ((tests n).rootBound + (β + η) * (tests n).system.t) *
            (tests n).system.ℓ := by
  obtain ⟨B, hB, tests, htests⟩ := exists_saturation_row hgrowth hfail hη
  have hvalid (n : ℕ) := (htests n).1
  have hprec : Tendsto (fun n => (tests n).system.ε) atTop (nhds 0) :=
    squeeze_zero (fun n => (hvalid n).1.1.le) (fun n => (htests n).2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨(ClassBounds.unitDuration B), ClassBounds.valid_unitDuration hB,
    fun n => (ScoreTest.unitDuration (tests n)),
    ScoreTest.precision_tendsto_unitDuration hB tests hvalid hprec, ?_⟩
  intro n
  refine ⟨ScoreTest.valid_unitDuration hB (hvalid n),
    ScoreTest.duration_unitDuration hB (hvalid n), ?_, ?_⟩
  · rw [ScoreTest.comparison_unitDuration hB (hvalid n),
      ScoreTest.score_unitDuration hB (hvalid n)]
    exact (htests n).2.2.1
  · rw [ScoreTest.comparison_unitDuration hB (hvalid n),
      ScoreTest.score_unitDuration hB (hvalid n)]
    exact (htests n).2.2.2

/-- A prescribed outer error schedule admits rows normalized to duration one.
Uniformity is asserted inside each row, with no bound shared between rows. -/
theorem exists_unit_saturation_array {γ β : ℝ}
    (hgrowth : PacketGrowth γ β)
    (hfail : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ))
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) :
    ∃ (bounds : ℕ → ClassBounds) (tests : ℕ → ℕ → ScoreTest),
      (∀ j, (bounds j).Valid) ∧
      (∀ j, Tendsto (fun n => (tests j n).system.ε) atTop (nhds 0)) ∧
      ∀ j n, (tests j n).Valid (bounds j) γ ∧ (tests j n).system.t = 1 ∧
        ((tests j n).rootBound + (β - η j) * (tests j n).system.t) *
          (tests j n).system.ℓ < (tests j n).score γ ∧
        (tests j n).score γ ≤
          ((tests j n).rootBound + (β + η j) * (tests j n).system.t) *
            (tests j n).system.ℓ := by
  classical
  have hrow (j : ℕ) := exists_unit_saturation_row hgrowth hfail (hη j)
  choose bounds hbounds tests hprec htests using hrow
  exact ⟨bounds, tests, hbounds, hprec, htests⟩

end Submission.Obl.br3_critical_packet_forced_root_reduction
