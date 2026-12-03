-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CurrentRelative.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentValues

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep) {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng) (K : ℝ)

theorem retained_value_formula (hS : S.InClass B)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j)) :
    entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) / S.ℓ +
      (∑ j, W.currentProb j * W.retainedEarlierValue M tag W.retained j) / S.ℓ =
        (W.composition M tag K).Kstar bstar - (3 / 2 : ℝ) *
          (∑ a, (W.composition M tag K).p a * (W.composition M tag K).d1 a) := by
  classical
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  apply W.composition_value_formula M tag K _ (3 / 2 : ℝ)
  intro a ha
  let j := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a
  have hret : 0 < ((W.retained j).card : ℝ) :=
    Nat.cast_pos.mpr (W.retained_nonempty j ha).card_pos
  have hwhole : 0 < (((M j.1).whole (tag j)).card : ℝ) :=
    hret.trans_le (by exact_mod_cast Finset.card_le_card (hsub j))
  unfold retainedEarlierValue CompositionData.Aall CompositionData.d1 CompositionData.A
  dsimp only [composition]
  change (_ / S.ℓ) =
    (Real.log ((M j.1).whole (tag j)).card / S.ℓ +
      (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
      (((tag j).2.val : ℝ) * ξ) / 2) -
      (3 / 2 : ℝ) * ((Real.log ((M j.1).whole (tag j)).card / S.ℓ +
      (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
      (((tag j).2.val : ℝ) * ξ) / 2) -
      (Real.log (W.retained j).card / S.ℓ +
      (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
      (((tag j).2.val : ℝ) * ξ) / 2)) + bstar
  rw [Real.log_div hwhole.ne' hret.ne']
  field_simp [hell.ne']
  <;> ring

theorem whole_value_formula (hS : S.InClass B)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j)) :
    entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) / S.ℓ +
      (∑ j, W.currentProb j * W.retainedEarlierValue M tag
        (fun j => (M j.1).whole (tag j)) j) / S.ℓ =
          (W.composition M tag K).Kstar bstar := by
  classical
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hid := W.composition_value_formula M tag K
    (W.retainedEarlierValue M tag (fun j => (M j.1).whole (tag j))) 0
  simp only [zero_mul, sub_zero] at hid
  apply hid
  intro a ha
  let j := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a
  have hret : 0 < ((W.retained j).card : ℝ) :=
    Nat.cast_pos.mpr (W.retained_nonempty j ha).card_pos
  have hwhole : 0 < (((M j.1).whole (tag j)).card : ℝ) :=
    hret.trans_le (by exact_mod_cast Finset.card_le_card (hsub j))
  unfold retainedEarlierValue CompositionData.Aall
  dsimp only [composition]
  change ((Real.log ((M j.1).whole (tag j)).card +
    (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) +
    (1 / 2 : ℝ) * (((tag j).2.val : ℝ) * ξ) * S.ℓ -
    (3 / 2 : ℝ) * Real.log ((((M j.1).whole (tag j)).card : ℝ) /
      ((M j.1).whole (tag j)).card) + bstar * S.ℓ) / S.ℓ) =
    Real.log ((M j.1).whole (tag j)).card / S.ℓ +
      (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
      (((tag j).2.val : ℝ) * ξ) / 2 + bstar
  rw [div_self hwhole.ne', Real.log_one]
  field_simp [hell.ne']
  <;> ring

theorem normalized_earlier_comparison (hS : S.InClass B)
    (f : GeometricIndex S r bstar × Fin q → ℝ)
    {U : ScoreTest} (hsame : PacketSystem.SameInput S U.system)
    {Z δ err : ℝ}
    (hnorm : entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) / S.ℓ +
      (∑ j, W.currentProb j * f j) / S.ℓ = Z)
    (hraw : entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
      (∑ j, W.currentProb j * f j) ≤ U.score γ + δ)
    (herror : δ / S.ℓ ≤ err) : Z - err ≤ U.nscore γ := by
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hd := div_le_div_of_nonneg_right hraw hell.le
  rw [add_div, add_div, hnorm] at hd
  unfold ScoreTest.nscore
  rw [PacketSystem.ℓ_of_sameInput hsame]
  linarith

/-- Both actual original-input earlier comparisons complete the
positive-cut composition record. This theorem constructs every earlier
test from current class laws; no composition contract is assumed. -/
theorem composition_isRel (hB' : B'.Valid) (hS : S.InClass B)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ : 0 < ξ) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hrt : r ≤ S.t) (hC : 0 < C) (hq : 0 < q)
    (hH : 0 ≤ (S.HP - r - 2 * bstar) / 2)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hearlier : (F.earlierSystem color).InClass Bₑ) (hroot : S.RootBoundedS γ K)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    (hbase : ∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b)
    {err : ℝ}
    (hrooterr : ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / S.ℓ ≤ err)
    (hscoreerr : scoreCost q / S.ℓ ≤ err)
    (hearliererr : (2 * ξ * S.ℓ + 3 * Real.log C +
      (1 / 2 : ℝ) * Real.log 4 + (3 / 2 : ℝ) * Real.log q) / S.ℓ ≤ err) :
    (W.composition M tag K).IsRel γ B' Bₑ (S.t - r) bstar err := by
  refine ⟨W.composition_isBase M tag K hB' hS hγ hγ1 hξ hr hrt hq hsub hbase
    hrooterr hscoreerr, ?_, ?_⟩
  · obtain ⟨U, hU, hsame, ht, hK, hs⟩ := W.exists_current_retained_earlier_test
      hS hC color hearlier hroot hξ hr hb hH hq M tag
      (fun j => (M j.1).whole (tag j)) (fun _ => Finset.Subset.refl _) (fun j hj => by
        obtain ⟨i, hi⟩ := W.retained_nonempty j hj
        exact ⟨i, hsub j hi⟩)
    refine ⟨U, hU, hsame, ?_, hK, ?_⟩
    · change U.system.t = S.t - (S.t - r)
      rw [ht]
      ring
    · exact W.normalized_earlier_comparison hS _ hsame (W.whole_value_formula M tag K hS hsub)
        (by linarith only [hs]) hearliererr
  · obtain ⟨U, hU, hsame, ht, hK, hs⟩ := W.exists_current_retained_earlier_test
      hS hC color hearlier hroot hξ hr hb hH hq M tag W.retained hsub
      (fun j hj => W.retained_nonempty j hj)
    refine ⟨U, hU, hsame, ?_, hK, ?_⟩
    · change U.system.t = S.t - (S.t - r)
      rw [ht]
      ring
    · exact W.normalized_earlier_comparison hS _ hsame (W.retained_value_formula M tag K hS hsub)
        (by linarith only [hs]) hearliererr

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
