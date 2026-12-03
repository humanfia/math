/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/GapGrowth.lean.
Earlier source attribution, where present, is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Global.RootGapBridge

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open Filter

theorem PacketSystem.rootBound_least_iff {S : PacketSystem} {γ K : ℝ}
    (hγ : 0 ≤ γ) (hℓ : 0 < S.ℓ) (hK : S.RootBoundedS γ K) :
    K = PacketSystem.rootLevel S γ ↔
      ∀ K' : ℝ, S.RootBoundedS γ K' → K ≤ K' := by
  constructor
  · intro hcan K' hK'
    rw [hcan]
    exact PacketSystem.rootLevel_le hℓ hK'
  · intro hleast
    exact le_antisymm (hleast _ (PacketSystem.rootLevel_bounded S hγ hℓ))
      (PacketSystem.rootLevel_le hℓ hK)

/-- Valid growth restricted to canonical tests with one duration-scaled
positive root window and gap. All scores and tests remain the actual ones. -/
def GapRestrictedGrowth (γ β δ : ℝ) : Prop :=
  ∀ B : ClassBounds, B.Valid → ∀ ν : ℝ, 0 < ν → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      T.rootBound = PacketSystem.rootLevel T.system γ →
      PacketSystem.RootGap T.system γ (δ * T.system.t) (δ * T.system.t) →
      T.score γ ≤ (T.rootBound + (β + ν) * T.system.t) * T.system.ℓ

theorem PacketGrowth.restrict_root_gap {γ β : ℝ} (hG : PacketGrowth γ β) (δ : ℝ) :
    GapRestrictedGrowth γ β δ := by
  intro B hB ν hν
  obtain ⟨ε₀, hε₀, htests⟩ := hG B hB ν hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε _ _
  exact htests T.system hT.1 hε T.rootBound hT.2.1 T.labels T.law T.aperture hT.2.2

theorem PacketSystem.RootGap.mono {S : PacketSystem} {γ α κ α' κ' : ℝ}
    (hgap : PacketSystem.RootGap S γ α κ) (hα : α' ≤ α) (hκ : κ' ≤ κ)
    (hℓ : 0 ≤ S.ℓ) : PacketSystem.RootGap S γ α' κ' := by
  intro Q hQ hwide
  have h := hgap Q hQ (fun i j hij => by linarith [hwide i j hij])
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hℓ)

/-- Scaling both the window and gap by duration makes their normalized
values identical, without any ratio depending on the analytic class. -/
theorem ScoreTest.unitDuration_scaled_root_gap {T : ScoreTest} {B : ClassBounds}
    {γ δ : ℝ} (hB : B.Valid) (hT : T.Valid B γ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hgap : PacketSystem.RootGap T.system γ (δ * T.system.t) (δ * T.system.t)) :
    δ ≤ PacketSystem.rootLevel T.unitDuration.system γ -
      PacketSystem.rootWideLevel T.unitDuration.system γ δ := by
  have ht := PacketSystem.t_pos_of_inClass hB hT.1
  have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
  have hHP : 0 ≤ T.system.HP := ht.le.trans hT.1.2.2.2.2.2.2.1
  have hco := PacketSystem.nonzero_coeff_of_endpointLaw hT.2.2
  have hδt : 0 ≤ δ * T.system.t := mul_nonneg hδ ht.le
  have hactual := PacketSystem.wideLevel_gap_of_rootGap hT.1.1 hHP hδt hℓ hco hgap
  have hne := PacketSystem.rootWideValues_nonempty T.system γ hT.1.1 hHP hδt hco
  have hnorm := div_le_div_of_nonneg_right hactual ht.le
  rw [← PacketSystem.root_gap_reclock hT.1.1 ht hγ hℓ hne] at hnorm
  simpa only [mul_div_cancel_right₀ _ ht.ne'] using hnorm

/-- The compact persistent restricted-rate failure is exactly the forced
root saturation alternative. A single positive number may be used for both
the window and the gap by taking their minimum. -/
theorem forcedSaturation_iff_restricted_failure {γ β : ℝ} (hγ : 0 ≤ γ) :
    ForcedSaturation γ β ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ Δ : ℝ, 0 < Δ → ¬ GapRestrictedGrowth γ (β - Δ) δ := by
  classical
  constructor
  · intro hforced
    obtain ⟨α, κ, hα, hκ, hwitnesses⟩ :=
      (forcedSaturation_iff_finite_witnesses γ β).mp hforced
    let δ := min α κ
    have hδ : 0 < δ := lt_min hα hκ
    refine ⟨δ, hδ, ?_⟩
    intro Δ hΔ hrestricted
    obtain ⟨B, hB, htests⟩ := hwitnesses (Δ / 4) (by positivity)
    obtain ⟨ε₀, hε₀, hupper⟩ := hrestricted B hB (Δ / 2) (by positivity)
    obtain ⟨T, hT, hε, ht, hcan, hdef, hgap⟩ := htests ε₀ hε₀
    have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
    have hHP : 0 ≤ T.system.HP :=
      (PacketSystem.t_pos_of_inClass hB hT.1).le.trans hT.1.2.2.2.2.2.2.1
    have hraw := PacketSystem.rootGap_of_wideLevel_gap hγ hα.le hHP hℓ hgap
    have hrawδ := PacketSystem.RootGap.mono hraw (min_le_left α κ)
      (min_le_right α κ) hℓ.le
    have hscore := hupper T hT hε hcan (by simpa only [ht, mul_one] using hrawδ)
    have hnormalized := (div_le_iff₀ hℓ).mpr hscore
    unfold ScoreTest.deficit ScoreTest.nscore at hdef
    rw [ht] at hnormalized hdef
    linarith
  · rintro ⟨δ, hδ, hfail⟩
    refine ⟨δ, δ, hδ, hδ, ?_⟩
    intro η hη
    have hfailure := hfail (η / 2) (by positivity)
    unfold GapRestrictedGrowth at hfailure
    push Not at hfailure
    obtain ⟨B, hB, ν, hν, htests⟩ := hfailure
    have hex (n : ℕ) := htests (1 / ((n : ℝ) + 1)) (by positivity)
    choose tests htests using hex
    have hvalid (n : ℕ) := (htests n).1
    have hlim : Tendsto (fun n => (tests n).system.ε) atTop (nhds 0) :=
      squeeze_zero (fun n => (hvalid n).1.1.le) (fun n => (htests n).2.1.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨⟨ClassBounds.unitDuration B, ClassBounds.valid_unitDuration hB,
      fun n => (tests n).unitDuration,
      fun n => ScoreTest.valid_unitDuration hB (hvalid n),
      ScoreTest.precision_tendsto_unitDuration hB tests hvalid hlim,
      fun n => ScoreTest.duration_unitDuration hB (hvalid n), ?_, ?_⟩, ?_⟩
    · intro n
      change (tests n).rootBound / (tests n).system.t =
        PacketSystem.rootLevel (PacketSystem.reclock (tests n).system (tests n).system.t) γ
      rw [(htests n).2.2.1, PacketSystem.rootLevel_reclock (tests n).system (hvalid n).1.1
        (PacketSystem.t_pos_of_inClass hB (hvalid n).1) hγ
        (PacketSystem.ℓ_pos_of_inClass (hvalid n).1)]
    · intro n
      have ht := PacketSystem.t_pos_of_inClass hB (hvalid n).1
      have hℓ := PacketSystem.ℓ_pos_of_inClass (hvalid n).1
      have hscore := (htests n).2.2.2.2
      have hlow : ((tests n).rootBound + (β - η) * (tests n).system.t) *
          (tests n).system.ℓ < (tests n).score γ := by
        apply lt_of_le_of_lt ?_ hscore
        apply mul_le_mul_of_nonneg_right _ hℓ.le
        nlinarith
      have hdef := ScoreTest.deficit_lt_of_lt_score hℓ hlow
      rw [ScoreTest.deficit_unitDuration hB (hvalid n)]
      exact ((div_lt_iff₀ ht).mpr hdef).le
    · intro n
      exact ScoreTest.unitDuration_scaled_root_gap hB (hvalid n) hγ hδ.le (htests n).2.2.2.1

end Submission.Obl.br3_critical_packet_forced_root_reduction
