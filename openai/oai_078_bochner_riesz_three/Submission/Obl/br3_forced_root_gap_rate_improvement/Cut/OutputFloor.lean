-- Adapted from this LOT tree, obligation o150, session x0544, commit efa73002897fdee513320b451e3705ffa95f814b
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/OutputFloor.lean
-- Earlier attributions retained; native o110 model unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/OutputFloor.lean.
The adapter definitions for the legacy model were removed: all data now use
the accepted o110 model directly.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LowOutput

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

namespace PacketSystem

theorem endpointLaw_condition_tag {S : PacketSystem} {k : ℕ}
    {π : Fin S.m → Fin k → ℝ} {D : Fin k → Aperture} (hπ : S.EndpointLaw π D)
    {I : Type*} [DecidableEq I] (tag : Fin S.m → Fin k → I) {i : I}
    (hi : 0 < tagMass π tag i) : S.EndpointLaw (tagTable π tag i) D := by
  have hpre : S.EndpointLaw π D := hπ
  exact Submission.Obl.br3_packet_preliminary_rate.PacketSystem.endpointLaw_tagTable
    hpre tag hi

theorem scoreNat_le_tag_average {S : PacketSystem} {γ : ℝ} {k : ℕ}
    {π : Fin S.m → Fin k → ℝ} {D : Fin k → Aperture}
    (hπ : S.EndpointLaw π D) {I : Type*} [Fintype I] [DecidableEq I]
    (tag : Fin S.m → Fin k → I) :
    S.scoreNat γ π D ≤ (3 / 2 : ℝ) * Real.log (Fintype.card I) +
      ∑ i, tagMass π tag i * S.scoreNat γ (tagTable π tag i) D := by
  have hs := packetScoreNat_le_tag_split (B := tag) hπ.1 hπ.2.1 S.mass
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ
  have hE := tagEntropy_le_log_card (B := tag) hπ.1 hπ.2.1
  have heq (p : Fin S.m → Fin k → ℝ) (hp : ∀ O j, 0 ≤ p O j) :
      packetScoreNat p S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ =
      S.scoreNat γ p D :=
    (Submission.Obl.br3_packet_preliminary_rate.frozenScore_eq_packetScoreNat
      p hp S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ).symm
  rw [heq π hπ.1] at hs
  have havg : (∑ i, tagMass π tag i *
      packetScoreNat (tagTable π tag i) S.mass
        (fun j => apWeight γ (D j).b (D j).a) S.ℓ) =
      ∑ i, tagMass π tag i * S.scoreNat γ (tagTable π tag i) D := by
    apply Finset.sum_congr rfl
    intro i _
    rw [heq _ (Submission.Obl.br3_packet_preliminary_rate.tagTable_nonneg' hπ.1 tag i)]
  rw [havg] at hs
  linarith

noncomputable def outputFloorTag (S : PacketSystem) (B : ClassBounds) (k : ℕ) :
    Fin S.m → Fin k → Bool := by
  classical
  exact fun O _ => decide (S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)

/-- Near saturation survives the ACTUAL output-floor restriction. At least
half the original law remains; its conditional law has the fixed mass floor
on every occupied pair. All bounds are relative to K, without K>=0. -/
theorem high_output_law_of_saturation {S : PacketSystem} {B : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) {γ K β ν δ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hroot : S.RootBoundedS γ K)
    (hδ : 0 < δ) (hgap : 8 * δ ≤ β * S.t)
    (hν : 0 ≤ ν * S.t) (hνδ : ν * S.t ≤ δ)
    (hℓ : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ S.ℓ)
    (hcost : (3 / 2 : ℝ) * Real.log 2 ≤ δ * S.ℓ)
    {k : ℕ} {π : Fin S.m → Fin k → ℝ} {D : Fin k → Aperture}
    (hπ : S.EndpointLaw π D)
    (hsat : (K + β * S.t - δ) * S.ℓ ≤ S.scoreNat γ π D)
    (hupper : ∀ q : Fin S.m → Fin k → ℝ, S.EndpointLaw q D →
      S.scoreNat γ q D ≤ (K + (β + ν) * S.t) * S.ℓ) :
    let tag := outputFloorTag S B k
    (1 / 2 : ℝ) ≤ tagMass π tag true ∧
    S.EndpointLaw (tagTable π tag true) D ∧
    (∀ O j, 0 < tagTable π tag true O j →
      S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) ∧
    (K + β * S.t - 4 * δ) * S.ℓ ≤ S.scoreNat γ (tagTable π tag true) D := by
  classical
  let tag := outputFloorTag S B k
  let p := tagMass π tag false
  let q := tagMass π tag true
  let low := S.scoreNat γ (tagTable π tag false) D
  let high := S.scoreNat γ (tagTable π tag true) D
  have hp : 0 ≤ p := tagMass_nonneg hπ.1 false
  have hq : 0 ≤ q := tagMass_nonneg hπ.1 true
  have hpq : p + q = 1 := by
    have h := sum_tagMass (p := π) (B := tag)
    simpa [add_comm, hπ.2.1, p, q] using h
  have hq1 : q ≤ 1 := by linarith
  have hlow : p * low ≤ p * (K * S.ℓ) := by
    rcases hp.eq_or_lt with hz | hpos
    · simp [← hz]
    have hcond := endpointLaw_condition_tag hπ tag hpos
    have hb := low_output_score_le hB hS hγ hγ1 hroot hℓ hcond ?_
    · exact mul_le_mul_of_nonneg_left hb hp
    · intro O j hentry
      have ht := Submission.Obl.br3_packet_preliminary_rate.tagTable_pos' hπ.1 hentry
      have hn : ¬ (S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) := by
        simpa [tag, outputFloorTag] using ht.1
      exact (lt_of_not_ge hn).le
  have hhigh : q * high ≤ q * ((K + (β + ν) * S.t) * S.ℓ) := by
    rcases hq.eq_or_lt with hz | hpos
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (hupper _ (endpointLaw_condition_tag hπ tag hpos)) hq
  have hsplit : S.scoreNat γ π D ≤
      (3 / 2 : ℝ) * Real.log 2 + p * low + q * high := by
    have h := scoreNat_le_tag_average (γ := γ) hπ tag
    simpa [Fintype.card_bool, p, q, low, high, add_comm, add_left_comm,
      add_assoc] using h
  have hell : 0 < S.ℓ :=
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos
      hS
  have hd : 0 < δ * S.ℓ := mul_pos hδ hell
  have hu : 8 * (δ * S.ℓ) ≤ β * S.t * S.ℓ := by
    nlinarith [mul_le_mul_of_nonneg_right hgap hell.le]
  have hv : 0 ≤ ν * S.t * S.ℓ := mul_nonneg hν hell.le
  have hvδ : ν * S.t * S.ℓ ≤ δ * S.ℓ := mul_le_mul_of_nonneg_right hνδ hell.le
  have hqv : q * (ν * S.t * S.ℓ) ≤ δ * S.ℓ := by
    exact (mul_le_of_le_one_left hv hq1).trans hvδ
  have hKsum : p * (K * S.ℓ) + q * (K * S.ℓ) = K * S.ℓ := by
    rw [← add_mul, hpq, one_mul]
  have hUsum : p * (β * S.t * S.ℓ) + q * (β * S.t * S.ℓ) = β * S.t * S.ℓ := by
    rw [← add_mul, hpq, one_mul]
  have hhalf : (1 / 2 : ℝ) ≤ q := by
    have hpu := mul_le_mul_of_nonneg_left hu hp
    nlinarith
  have hqpos : 0 < q := by linarith
  refine ⟨hhalf, endpointLaw_condition_tag hπ tag hqpos, ?_, ?_⟩
  · intro O j hentry
    have ht := Submission.Obl.br3_packet_preliminary_rate.tagTable_pos' hπ.1 hentry
    simpa [tag, outputFloorTag] using ht.1
  · have hβt : 0 ≤ β * S.t * S.ℓ := by linarith
    have hpu : 0 ≤ p * (β * S.t * S.ℓ) := mul_nonneg hp hβt
    by_cases hhighbase : (K + β * S.t) * S.ℓ ≤ high
    · dsimp [high] at hhighbase
      nlinarith
    · have hdiff : 0 ≤ (K + β * S.t) * S.ℓ - high := by linarith
      have hqdiff := mul_le_mul_of_nonneg_right hhalf hdiff
      dsimp [high] at *
      nlinarith

/-- One precision threshold, chosen before every system and endpoint law,
gives an actual floor-supported conditional law with near-maximal score.
The threshold uses the full growth theorem only at the given valid rate. -/
theorem uniform_high_output_law (B : ClassBounds) (hB : B.Valid)
    {γ β δ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β)
    (hgrowth : PacketGrowth γ β) (hδ : 0 < δ) (hgap : 8 * δ ≤ β * B.tlo) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
    ∀ K : ℝ, S.RootBoundedS γ K →
    ∀ (k : ℕ) (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture), S.EndpointLaw π D →
    (K + β * S.t - δ) * S.ℓ ≤ S.scoreNat γ π D →
    let tag := outputFloorTag S B k
    (1 / 2 : ℝ) ≤ tagMass π tag true ∧
    S.EndpointLaw (tagTable π tag true) D ∧
    (∀ O j, 0 < tagTable π tag true O j →
      S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) ∧
    (K + β * S.t - 4 * δ) * S.ℓ ≤ S.scoreNat γ (tagTable π tag true) D := by
  have hH : 0 < B.Hhi := hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  let ν := δ / (B.Hhi + 1)
  have hν : 0 < ν := div_pos hδ (by linarith)
  obtain ⟨eg, heg, hg⟩ := hgrowth B hB ν hν
  let L := max ((1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4))
    (((3 / 2 : ℝ) * Real.log 2) / δ)
  refine ⟨min eg (Real.exp (-L)), lt_min heg (Real.exp_pos _), ?_⟩
  intro S hS he K hroot k π D hπ hsat
  have hlog : Real.log S.ε < -L := by
    rw [← Real.log_exp (-L)]
    exact Real.log_lt_log hS.1 (he.trans_le (min_le_right _ _))
  have heq := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq
    hS
  change Real.log S.ε = -S.ℓ at heq
  rw [heq] at hlog
  have hL : L ≤ S.ℓ := by linarith
  have hcost : (3 / 2 : ℝ) * Real.log 2 ≤ δ * S.ℓ := by
    have hdiv := (le_max_right _ _).trans hL
    have hc := (div_le_iff₀ hδ).mp hdiv
    linarith
  have ht0 : 0 ≤ S.t := hB.2.1.le.trans hS.2.2.2.2.2.1
  have htH : S.t ≤ B.Hhi := hS.2.2.2.2.2.2.1.trans hS.2.2.2.2.1
  have hνδ : ν * S.t ≤ δ := by
    have hprod : ν * (B.Hhi + 1) = δ := by dsimp [ν]; field_simp
    have hmul := mul_le_mul_of_nonneg_left (by linarith : S.t ≤ B.Hhi + 1) hν.le
    linarith
  apply high_output_law_of_saturation hB hS hγ hγ1 hroot hδ
    (hgap.trans (mul_le_mul_of_nonneg_left hS.2.2.2.2.2.1 hβ))
    (mul_nonneg hν.le ht0) hνδ ((le_max_left _ _).trans hL) hcost hπ hsat
  intro q hq
  exact hg S hS (he.trans_le (min_le_left _ _)) K hroot k q D hq

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
