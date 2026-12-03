/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootThin.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootThin.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.RootWitness
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootConditioning

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace CoefficientRootTest

noncomputable def wideTag {S : PacketSystem} (T : CoefficientRootTest S)
    (α : ℝ) : Fin S.n → Fin T.labels → Bool :=
  fun _ j => decide (S.HP / 2 - α ≤ T.b j)

theorem conditioned_wide_score_le {S : PacketSystem} {T : CoefficientRootTest S}
    (hT : T.Valid) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hHP : 0 ≤ S.HP) (hell : 0 < S.ℓ)
    (hv : 0 < Submission.Lib.BR3PacketScore.tagMass T.law (T.wideTag α) true) :
    (T.condition (T.wideTag α) true).score γ ≤ (PacketSystem.rootWideLevel S) γ α := by
  classical
  let U := T.condition (T.wideTag α) true
  have hU : U.Valid := condition_valid hT _ _ hv
  have hV := fillUnused_valid hU hHP
  have hVw : U.fillUnused.Wide α := by
    intro j
    by_cases hj : ∃ i, 0 < U.law i j
    · obtain ⟨i, hi⟩ := hj
      have htag := condition_tag_of_pos (T.wideTag α) true hi
      have hwide : S.HP / 2 - α ≤ T.b j := by
        simpa only [wideTag, decide_eq_true_eq] using htag
      have hactive : ∃ i, 0 < U.law i j := ⟨i, hi⟩
      simpa only [fillUnused, ite_eq_left hactive] using hwide
    · simp only [fillUnused, ite_eq_right hj]
      linarith
  have hle : U.fillUnused.score γ ≤ (PacketSystem.rootWideLevel S) γ α :=
    le_csSup (PacketSystem.rootWideValues_bddAbove S α hγ hell)
    (show U.fillUnused.score γ ∈ (PacketSystem.rootWideValues S) γ α from
      ⟨U.fillUnused, hV, hVw, rfl⟩)
  rw [fillUnused_score hU γ] at hle
  exact hle

/-- A root gap makes the literal thin-aperture event large in a near-optimal
root table. Conditioning on that event gives another actual root test with
controlled score loss, and every occupied aperture is thin. -/
theorem thin_restriction_of_root_gap
    {S : PacketSystem} {T : CoefficientRootTest S} {γ α η Δ : ℝ}
    (hT : T.Valid) (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hHP : 0 ≤ S.HP)
    (hell : 0 < S.ℓ) (hΔ : 0 < Δ)
    (hgap : Δ ≤ (PacketSystem.rootLevel S) γ - (PacketSystem.rootWideLevel S) γ α)
    (hnear : (PacketSystem.rootLevel S) γ - η ≤ T.score γ)
    (hsmall : η + (3 / 2 : ℝ) * Real.log 2 / S.ℓ ≤ Δ / 2) :
    (1 / 2 : ℝ) ≤ Submission.Lib.BR3PacketScore.tagMass T.law (T.wideTag α) false ∧
      (T.condition (T.wideTag α) false).Valid ∧
      (PacketSystem.rootLevel S) γ - 2 * (η + (3 / 2 : ℝ) * Real.log 2 / S.ℓ) ≤
        (T.condition (T.wideTag α) false).score γ ∧
      ∀ i j, 0 < (T.condition (T.wideTag α) false).law i j →
        T.b j < S.HP / 2 - α := by
  classical
  let p : Bool → ℝ := Submission.Lib.BR3PacketScore.tagMass T.law (T.wideTag α)
  let U (v : Bool) := T.condition (T.wideTag α) v
  let K := (PacketSystem.rootLevel S) γ
  let c := (3 / 2 : ℝ) * Real.log 2 / S.ℓ
  have hp (v) : 0 ≤ p v := Submission.Lib.BR3PacketScore.tagMass_nonneg hT.1 v
  have hsum : p false + p true = 1 := by
    have hh := Submission.Lib.BR3PacketScore.sum_tagMass
      (p := T.law) (B := T.wideTag α)
    simpa only [Fintype.sum_bool, hT.2.1, add_comm] using hh
  have havg : T.score γ ≤ c + p false * (U false).score γ + p true * (U true).score γ := by
    have hh := score_le_condition_average hT (T.wideTag α) γ hell
    simpa only [Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, add_assoc, add_comm,
      add_left_comm] using hh
  have htotal : p false * K + p true * K = K := by
    rw [← add_mul, hsum, one_mul]
  have htotalD : p false * Δ + p true * Δ = Δ := by
    rw [← add_mul, hsum, one_mul]
  have hbounds (v : Bool) : p v * (U v).score γ ≤ p v * K := by
    rcases (hp v).eq_or_lt with hv | hv
    · rw [← hv, zero_mul, zero_mul]
    · have hV := condition_valid hT (T.wideTag α) v hv
      exact mul_le_mul_of_nonneg_left
        (score_le hV hell (PacketSystem.rootLevel_bounded S hγ hell)) (hp v)
  have hw : p true * (U true).score γ ≤ p true * (K - Δ) := by
    rcases (hp true).eq_or_lt with hv | hv
    · rw [← hv, zero_mul, zero_mul]
    · have hh := conditioned_wide_score_le hT hγ hα hHP hell hv
      have hlevel : (PacketSystem.rootWideLevel S) γ α ≤ K - Δ := by dsimp only [K]; linarith
      exact mul_le_mul_of_nonneg_left (hh.trans hlevel) (hp true)
  have hbad : p true * Δ ≤ η + c := by
    have hf := hbounds false
    dsimp only [K, c] at *
    nlinarith
  have hlarge : (1 / 2 : ℝ) ≤ p false := by
    apply (mul_le_mul_iff_right₀ hΔ).mp
    dsimp only [c] at hbad
    nlinarith
  have hp0 : 0 < p false := by linarith
  have hU0 := condition_valid hT (T.wideTag α) false hp0
  have hs0 : (U false).score γ ≤ K :=
    score_le hU0 hell (PacketSystem.rootLevel_bounded S hγ hell)
  have hdef : p false * (K - (U false).score γ) ≤ η + c := by
    have ht := hbounds true
    dsimp only [K, c] at *
    nlinarith
  have hhalf := mul_le_mul_of_nonneg_right hlarge (sub_nonneg.mpr hs0)
  refine ⟨hlarge, hU0, ?_, ?_⟩
  · change K - 2 * (η + c) ≤ (U false).score γ
    nlinarith
  · intro i j hij
    have htag := condition_tag_of_pos (T.wideTag α) false hij
    have hnot : ¬S.HP / 2 - α ≤ T.b j := by
      simpa only [wideTag, decide_eq_false_iff_not] using htag
    exact lt_of_not_ge hnot

end CoefficientRootTest

end Submission.Obl.br3_critical_packet_forced_root_reduction
