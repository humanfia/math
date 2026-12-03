/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Saturation.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/Saturation.lean.
The earlier provenance in the source is preserved below.
-/

/-
Adapted from this LOT tree, o084, session x0326, branch x0326 at 9fd7d1a6bd71.
Source: Submission/Obl/br3_gevrey_unit_population_moment/Packet/Saturation.lean
The earlier provenance recorded below is preserved. Only names/imports were
changed and declarations unrelated to the critical cut were omitted.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Growth

/-!
Failure of all improvements of a valid packet rate supplies saturation
arrays. Each row has one fixed analytic class and one common precision
threshold for its upper bound; its individual systems can vary with
precision. No uniformity across the outer rows is assumed.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

/-- A concrete finite test of a packet growth statement. -/
structure ScoreTest where
  system : PacketSystem
  rootBound : ℝ
  labels : ℕ
  law : Fin system.m → Fin labels → ℝ
  aperture : Fin labels → Aperture

namespace ScoreTest

/-- The data are an actual test in the specified fixed analytic class. -/
def Valid (T : ScoreTest) (B : ClassBounds) (γ : ℝ) : Prop :=
  T.system.InClass B ∧ T.system.RootBoundedS γ T.rootBound ∧
    T.system.EndpointLaw T.law T.aperture

/-- The tested score in natural logarithmic units. -/
noncomputable def score (T : ScoreTest) (γ : ℝ) : ℝ :=
  T.system.scoreNat γ T.law T.aperture

end ScoreTest

/-- A failed universal rate yields tests at arbitrarily small precisions
in one fixed class, with one fixed strictly positive excess rate. -/
theorem exists_countertests_of_not_packetGrowth {γ β : ℝ}
    (h : ¬ PacketGrowth γ β) :
    ∃ B : ClassBounds, B.Valid ∧ ∃ ν : ℝ, 0 < ν ∧
      ∀ ε0 : ℝ, 0 < ε0 → ∃ T : ScoreTest,
        T.Valid B γ ∧ T.system.ε < ε0 ∧
        (T.rootBound + (β + ν) * T.system.t) * T.system.ℓ < T.score γ := by
  unfold PacketGrowth at h
  push_neg at h
  obtain ⟨B, hB, ν, hν, hfail⟩ := h
  refine ⟨B, hB, ν, hν, ?_⟩
  intro ε0 hε0
  obtain ⟨S, hS, hε, K, hK, k, π, D, hπ, hscore⟩ := hfail ε0 hε0
  exact ⟨⟨S, K, k, π, D⟩, ⟨hS, hK, hπ⟩, hε, hscore⟩

/-- If every smaller rate fails, each prescribed error has a fixed-class
row of increasingly precise systems saturating the valid rate. -/
theorem exists_saturation_row {γ β η : ℝ}
    (hgrowth : PacketGrowth γ β)
    (hfail : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ))
    (hη : 0 < η) :
    ∃ B : ClassBounds, B.Valid ∧ ∃ tests : ℕ → ScoreTest,
      ∀ n : ℕ, (tests n).Valid B γ ∧
        (tests n).system.ε < 1 / ((n : ℝ) + 1) ∧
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
      (T.rootBound + (β - η) * T.system.t) * T.system.ℓ < T.score γ ∧
      T.score γ ≤ (T.rootBound + (β + η) * T.system.t) * T.system.ℓ := by
    obtain ⟨T, hT, hprec, hlower⟩ :=
      htests (min ε0 (1 / ((n : ℝ) + 1))) (lt_min hε0 (by positivity))
    refine ⟨T, hT, hprec.trans_le (min_le_right _ _), ?_, ?_⟩
    · have ht : 0 < T.system.t := PacketSystem.t_pos_of_inClass hB hT.1
      have hℓ : 0 < T.system.ℓ := PacketSystem.ℓ_pos_of_inClass hT.1
      apply lt_trans ?_ hlower
      apply mul_lt_mul_of_pos_right _ hℓ
      nlinarith
    · exact hupper T.system hT.1 (hprec.trans_le (min_le_left _ _))
        T.rootBound hT.2.1 T.labels T.law T.aperture hT.2.2
  choose tests htests using hex
  exact ⟨B, hB, tests, htests⟩

/-- The fixed-class rows can be chosen simultaneously for any prescribed
sequence of positive error tolerances. The analytic class may depend on the
outer row, and remains fixed throughout its inner sequence. -/
theorem exists_saturation_array {γ β : ℝ}
    (hgrowth : PacketGrowth γ β)
    (hfail : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ))
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) :
    ∃ (bounds : ℕ → ClassBounds) (tests : ℕ → ℕ → ScoreTest),
      (∀ j, (bounds j).Valid) ∧
      ∀ j n, (tests j n).Valid (bounds j) γ ∧
        (tests j n).system.ε < 1 / ((n : ℝ) + 1) ∧
        ((tests j n).rootBound + (β - η j) * (tests j n).system.t) *
            (tests j n).system.ℓ < (tests j n).score γ ∧
        (tests j n).score γ ≤
          ((tests j n).rootBound + (β + η j) * (tests j n).system.t) *
            (tests j n).system.ℓ := by
  classical
  have hrow (j : ℕ) := exists_saturation_row hgrowth hfail (hη j)
  choose bounds hbounds tests htests using hrow
  exact ⟨bounds, tests, hbounds, htests⟩

end Submission.Obl.br3_critical_packet_forced_root_reduction
