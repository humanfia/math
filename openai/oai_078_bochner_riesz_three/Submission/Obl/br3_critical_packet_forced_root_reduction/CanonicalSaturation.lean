/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/CanonicalSaturation.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/CanonicalSaturation.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.CanonicalReclock
import Submission.Obl.br3_critical_packet_forced_root_reduction.NormalizedSaturation

/-!
Saturated rows whose displayed root bound is the actual least coefficient
certificate. Replacing an arbitrary certificate by the least one preserves
the lower comparison; the uniform growth hypothesis supplies the upper one
for this new certificate. Duration normalization preserves leastness.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open Filter

theorem exists_canonical_saturation_row {γ β η : ℝ}
    (hγ : 0 ≤ γ) (hgrowth : PacketGrowth γ β)
    (hfail : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ))
    (hη : 0 < η) :
    ∃ B : ClassBounds, B.Valid ∧ ∃ tests : ℕ → ScoreTest,
      ∀ n : ℕ, (tests n).Valid B γ ∧
        (tests n).system.ε < 1 / ((n : ℝ) + 1) ∧
        (tests n).rootBound = (PacketSystem.rootLevel (tests n).system) γ ∧
        ((tests n).rootBound + (β - η) * (tests n).system.t) *
          (tests n).system.ℓ < (tests n).score γ ∧
        (tests n).score γ ≤
          ((tests n).rootBound + (β + η) * (tests n).system.t) *
            (tests n).system.ℓ := by
  classical
  obtain ⟨B, hB, ν, hν, htests⟩ :=
    exists_countertests_of_not_packetGrowth (hfail (η / 2) (by linarith))
  obtain ⟨ε0, hε0, hupper⟩ := hgrowth B hB η hη
  have hex (n : ℕ) : ∃ T : ScoreTest,
      T.Valid B γ ∧ T.system.ε < 1 / ((n : ℝ) + 1) ∧
      T.rootBound = (PacketSystem.rootLevel T.system) γ ∧
      (T.rootBound + (β - η) * T.system.t) * T.system.ℓ < T.score γ ∧
      T.score γ ≤ (T.rootBound + (β + η) * T.system.t) * T.system.ℓ := by
    obtain ⟨T, hT, hprec, hlower⟩ :=
      htests (min ε0 (1 / ((n : ℝ) + 1))) (lt_min hε0 (by positivity))
    have hTc := ScoreTest.valid_canonicalRoot hγ hT
    refine ⟨T.canonicalRoot γ, hTc, hprec.trans_le (min_le_right _ _), rfl, ?_, ?_⟩
    · have ht := PacketSystem.t_pos_of_inClass hB hT.1
      have hell := PacketSystem.ℓ_pos_of_inClass hT.1
      have hroot := ScoreTest.canonicalRoot_le hT
      have hgap : 0 ≤ (η / 2 + ν) * T.system.t :=
        mul_nonneg (by linarith) ht.le
      apply lt_of_le_of_lt ?_ hlower
      apply mul_le_mul_of_nonneg_right _ hell.le
      change (T.canonicalRoot γ).rootBound + (β - η) * T.system.t ≤ _
      nlinarith
    · exact hupper T.system hT.1 (hprec.trans_le (min_le_left _ _))
        (T.canonicalRoot γ).rootBound hTc.2.1 T.labels T.law T.aperture hT.2.2
  choose tests htests using hex
  exact ⟨B, hB, tests, htests⟩

/-- The unit-duration rows may be taken with their exact least root level,
uniformly in one class for each row. -/
theorem exists_canonical_unit_saturation_row {γ β η : ℝ}
    (hγ : 0 ≤ γ) (hgrowth : PacketGrowth γ β)
    (hfail : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ))
    (hη : 0 < η) :
    ∃ B : ClassBounds, B.Valid ∧ ∃ tests : ℕ → ScoreTest,
      Tendsto (fun n => (tests n).system.ε) atTop (nhds 0) ∧
      ∀ n : ℕ, (tests n).Valid B γ ∧ (tests n).system.t = 1 ∧
        (tests n).rootBound = (PacketSystem.rootLevel (tests n).system) γ ∧
        ((tests n).rootBound + (β - η) * (tests n).system.t) *
          (tests n).system.ℓ < (tests n).score γ ∧
        (tests n).score γ ≤
          ((tests n).rootBound + (β + η) * (tests n).system.t) *
            (tests n).system.ℓ := by
  obtain ⟨B, hB, tests, htests⟩ := exists_canonical_saturation_row hγ hgrowth hfail hη
  have hvalid (n : ℕ) := (htests n).1
  have hprec : Tendsto (fun n => (tests n).system.ε) atTop (nhds 0) :=
    squeeze_zero (fun n => (hvalid n).1.1.le) (fun n => (htests n).2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨(ClassBounds.unitDuration B), ClassBounds.valid_unitDuration hB,
    fun n => (ScoreTest.unitDuration (tests n)),
    ScoreTest.precision_tendsto_unitDuration hB tests hvalid hprec, ?_⟩
  intro n
  refine ⟨ScoreTest.valid_unitDuration hB (hvalid n),
    ScoreTest.duration_unitDuration hB (hvalid n), ?_, ?_, ?_⟩
  · change (tests n).rootBound / (tests n).system.t =
      (PacketSystem.rootLevel ((PacketSystem.reclock (tests n).system) (tests n).system.t)) γ
    rw [(htests n).2.2.1]
    exact (PacketSystem.rootLevel_reclock (tests n).system (hvalid n).1.1
      (PacketSystem.t_pos_of_inClass hB (hvalid n).1) hγ
      (PacketSystem.ℓ_pos_of_inClass (hvalid n).1)).symm
  · rw [ScoreTest.comparison_unitDuration hB (hvalid n),
      ScoreTest.score_unitDuration hB (hvalid n)]
    exact (htests n).2.2.2.1
  · rw [ScoreTest.comparison_unitDuration hB (hvalid n),
      ScoreTest.score_unitDuration hB (hvalid n)]
    exact (htests n).2.2.2.2

/-- All prescribed positive outer accuracies can be realized with exact
least root bounds and duration one. Bounds are fixed within each row. -/
theorem exists_canonical_unit_saturation_array {γ β : ℝ}
    (hγ : 0 ≤ γ) (hgrowth : PacketGrowth γ β)
    (hfail : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ))
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) :
    ∃ (bounds : ℕ → ClassBounds) (tests : ℕ → ℕ → ScoreTest),
      (∀ j, (bounds j).Valid) ∧
      (∀ j, Tendsto (fun n => (tests j n).system.ε) atTop (nhds 0)) ∧
      ∀ j n, (tests j n).Valid (bounds j) γ ∧ (tests j n).system.t = 1 ∧
        (tests j n).rootBound = (PacketSystem.rootLevel (tests j n).system) γ ∧
        ((tests j n).rootBound + (β - η j) * (tests j n).system.t) *
          (tests j n).system.ℓ < (tests j n).score γ ∧
        (tests j n).score γ ≤
          ((tests j n).rootBound + (β + η j) * (tests j n).system.t) *
            (tests j n).system.ℓ := by
  classical
  have hrow (j : ℕ) := exists_canonical_unit_saturation_row hγ hgrowth hfail (hη j)
  choose bounds hbounds tests hprec htests using hrow
  exact ⟨bounds, tests, hbounds, hprec, htests⟩

end Submission.Obl.br3_critical_packet_forced_root_reduction
