import Submission.Obl.br3_forced_root_gap_rate_improvement.Growth

/-!
Actual finite witnesses for failure of every restricted rate improvement.
The analytic class stays fixed along each precision sequence.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

-- Adapted from this LOT tree, obligation o139, session x0504, commit 1b27564,
-- file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Saturation.lean.
-- That file attributes o111 x0400 at 681a76dc, and o084 x0326 at 9fd7d1a6bd71.
/-- A finite physical system, its coefficient certificate, and an endpoint law. -/
structure ScoreTest where
  system : PacketSystem
  rootBound : ℝ
  labels : ℕ
  law : Fin system.m → Fin labels → ℝ
  aperture : Fin labels → Aperture

namespace ScoreTest

def Valid (T : ScoreTest) (B : ClassBounds) (γ : ℝ) : Prop :=
  T.system.InClass B ∧ T.system.RootBoundedS γ T.rootBound ∧
    T.system.EndpointLaw T.law T.aperture

noncomputable def score (T : ScoreTest) (γ : ℝ) : ℝ :=
  T.system.scoreNat γ T.law T.aperture

noncomputable def nscore (T : ScoreTest) (γ : ℝ) : ℝ := T.score γ / T.system.ℓ

noncomputable def deficit (T : ScoreTest) (γ β : ℝ) : ℝ :=
  T.rootBound + β * T.system.t - T.nscore γ

def InGap (T : ScoreTest) (κ γ : ℝ) : Prop :=
  PacketSystem.GapCondition T.system κ γ T.rootBound

theorem deficit_lt_of_score_gt {T : ScoreTest} {γ β η : ℝ}
    (hℓ : 0 < T.system.ℓ)
    (hscore : (T.rootBound + (β - η) * T.system.t) * T.system.ℓ < T.score γ) :
    T.deficit γ β < η * T.system.t := by
  have h := (lt_div_iff₀ hℓ).mpr hscore
  unfold deficit nscore
  linarith

theorem deficit_ge_of_score_le {T : ScoreTest} {γ β η : ℝ}
    (hℓ : 0 < T.system.ℓ)
    (hscore : T.score γ ≤ (T.rootBound + (β + η) * T.system.t) * T.system.ℓ) :
    -(η * T.system.t) ≤ T.deficit γ β := by
  have h := (div_le_iff₀ hℓ).mpr hscore
  unfold deficit nscore
  linarith

end ScoreTest

theorem countertests_of_not_restrictedGrowth {κ γ β : ℝ}
    (h : ¬ RestrictedGrowth κ γ β) :
    ∃ B : ClassBounds, B.Valid ∧ ∃ ν : ℝ, 0 < ν ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
        T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.InGap κ γ ∧
        (T.rootBound + (β + ν) * T.system.t) * T.system.ℓ < T.score γ := by
  unfold RestrictedGrowth at h
  push Not at h
  obtain ⟨B, hB, ν, hν, htests⟩ := h
  refine ⟨B, hB, ν, hν, ?_⟩
  intro ε₀ hε₀
  obtain ⟨S, hS, hε, K, hK, hgap, k, π, D, hπ, hscore⟩ := htests ε₀ hε₀
  exact ⟨⟨S, K, k, π, D⟩, ⟨hS, hK, hπ⟩, hε, hgap, hscore⟩

/-- Every outer accuracy has a fixed-class row of actual root-gap tests, with
both sides of the rate comparison at every inner precision. -/
theorem gap_saturation_row {κ γ β η : ℝ} (hG : PacketGrowth γ β)
    (hfail : ∀ Δ : ℝ, 0 < Δ → ¬ RestrictedGrowth κ γ (β - Δ))
    (hη : 0 < η) :
    ∃ B : ClassBounds, B.Valid ∧ ∃ tests : ℕ → ScoreTest,
      ∀ n, (tests n).Valid B γ ∧ (tests n).InGap κ γ ∧
        (tests n).system.ε < 1 / ((n : ℝ) + 1) ∧
        -η * (tests n).system.t ≤ (tests n).deficit γ β ∧
        (tests n).deficit γ β < η * (tests n).system.t := by
  classical
  obtain ⟨B, hB, ν, hν, hwitness⟩ :=
    countertests_of_not_restrictedGrowth (hfail (η / 2) (by positivity))
  obtain ⟨ε₀, hε₀, hupper⟩ := hG B hB η hη
  have hex (n : ℕ) : ∃ T : ScoreTest,
      T.Valid B γ ∧ T.InGap κ γ ∧ T.system.ε < 1 / ((n : ℝ) + 1) ∧
        -η * T.system.t ≤ T.deficit γ β ∧ T.deficit γ β < η * T.system.t := by
    obtain ⟨T, hT, hε, hgap, hlower⟩ :=
      hwitness (min ε₀ (1 / ((n : ℝ) + 1))) (lt_min hε₀ (by positivity))
    have hℓ := PacketSystem.logPrecision_pos hT.1
    have ht := PacketSystem.duration_pos hB hT.1
    refine ⟨T, hT, hgap, hε.trans_le (min_le_right _ _), ?_, ?_⟩
    · have hscore := hupper T.system hT.1 (hε.trans_le (min_le_left _ _))
        T.rootBound hT.2.1 T.labels T.law T.aperture hT.2.2
      simpa only [neg_mul] using ScoreTest.deficit_ge_of_score_le hℓ hscore
    · apply ScoreTest.deficit_lt_of_score_gt hℓ
      apply lt_trans ?_ hlower
      apply mul_lt_mul_of_pos_right _ hℓ
      nlinarith
  choose tests htests using hex
  exact ⟨B, hB, tests, htests⟩

/-- Saturation rows at every accuracy are exactly the failure of all strict
improvements, provided the original rate holds. -/
theorem restricted_failure_iff_rows {κ γ β : ℝ} (hG : PacketGrowth γ β) :
    (∀ Δ : ℝ, 0 < Δ → ¬ RestrictedGrowth κ γ (β - Δ)) ↔
      ∀ η : ℝ, 0 < η → ∃ B : ClassBounds, B.Valid ∧ ∃ tests : ℕ → ScoreTest,
        ∀ n, (tests n).Valid B γ ∧ (tests n).InGap κ γ ∧
          (tests n).system.ε < 1 / ((n : ℝ) + 1) ∧
          -η * (tests n).system.t ≤ (tests n).deficit γ β ∧
          (tests n).deficit γ β < η * (tests n).system.t := by
  constructor
  · exact fun h η hη => gap_saturation_row hG h hη
  · intro hrows Δ hΔ himprove
    obtain ⟨B, hB, tests, htests⟩ := hrows (Δ / 4) (by positivity)
    obtain ⟨ε₀, hε₀, hupper⟩ := himprove B hB (Δ / 2) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε₀
    have hT := (htests n).1
    have hgap := (htests n).2.1
    have he := (htests n).2.2.1.trans hn
    have hscore := hupper (tests n).system hT.1 he (tests n).rootBound hT.2.1 hgap
      (tests n).labels (tests n).law (tests n).aperture hT.2.2
    have hnorm := (div_le_iff₀ (PacketSystem.logPrecision_pos hT.1)).mpr hscore
    have hdef := (htests n).2.2.2.2
    have ht := PacketSystem.duration_pos hB hT.1
    unfold ScoreTest.deficit ScoreTest.nscore ScoreTest.score at hdef
    nlinarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
