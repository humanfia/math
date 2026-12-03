-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CurrentComposition.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentEarlier
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Composition

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}

/-- The existing finite composition record filled with ACTUAL current
winner data, selected systems and constructed root certificates. -/
noncomputable abbrev composition (W : F.CurrentWinnerData x R prep)
    {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)
    (K : ℝ) : CompositionData (x.toTest K) where
  nJ := Fintype.card (GeometricIndex S r bstar × Fin q)
  p a := W.currentProb ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a)
  loc a := W.localTest M tag ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a)
  Nall a := ((M ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a).1).whole
    (tag ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a))).card
  N a := (W.retained ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a)).card
  m a := (M ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a).1).mass
    (tag ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a)).1
  g a := ((tag ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a)).2.val : ℝ) * ξ

noncomputable def scoreCost (q : ℕ) : ℝ :=
  (3 / 2 : ℝ) * Real.log (16 * (q : ℝ) ^ 2) +
    (1 / 2 : ℝ) * (Real.log 102487 + Real.log q + Real.log 16)

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (W : F.CurrentWinnerData x R prep) {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng) (K : ℝ)

theorem composition_Hloc :
    (W.composition M tag K).Hloc =
      entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) / S.ℓ := by
  change (∑ a, Real.negMulLog (W.currentProb
    ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a))) / S.ℓ = _
  rw [(Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm.sum_comp
    (fun j => Real.negMulLog (W.currentProb j))]
  rw [Submission.Lib.BR3ApertureCoherence.entropy_table_eq_massEntropy
    x.probability x.nonneg x.total]
  rfl

theorem composition_sum_local_nscore :
    (∑ a, (W.composition M tag K).p a * ((W.composition M tag K).loc a).nscore γ) =
      (∑ j, W.currentProb j * (W.localTest M tag j).score γ) / S.ℓ := by
  change (∑ a, W.currentProb ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a) *
    ((W.localTest M tag ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a)).score γ / S.ℓ)) = _
  rw [(Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm.sum_comp
    (fun j => W.currentProb j * ((W.localTest M tag j).score γ / S.ℓ)), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The common composition facts are DERIVED from the physical family,
current winners and greedy classes. The displayed guards are solely the
explicit numerical losses, to be absorbed uniformly before precision. -/
theorem composition_isBase (hB' : B'.Valid) (hS : S.InClass B)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ : 0 < ξ) (hr : 0 ≤ r) (hrt : r ≤ S.t)
    (hq : 0 < q)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    (hbase : ∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b)
    {err : ℝ}
    (hrooterr : ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / S.ℓ ≤ err)
    (hscoreerr : scoreCost q / S.ℓ ≤ err) :
    (W.composition M tag K).IsBase γ B' (S.t - r) bstar err := by
  classical
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  let e := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    change 0 ≤ W.currentProb (e a)
    unfold currentProb fiberMass
    exact Finset.sum_nonneg (fun ω _ => by split_ifs; exact x.nonneg ω; exact le_rfl)
  · change (∑ a, W.currentProb (e a)) = 1
    rw [e.sum_comp]
    simpa only [mul_one, x.total] using
      fiber_sum_mul x.probability (F.jointWinnerTag x W.win) (fun _ => (1 : ℝ))
  · intro a ha
    have hne := W.retained_nonempty (e a) ha
    refine ⟨W.localTest_valid hB' hγ hγ1 hξ M tag hsub (e a) ha, rfl, rfl,
      ?_, ?_, (M (e a).1).mass_pos (tag (e a)).1, ?_⟩
    · change (1 : ℝ) ≤ (W.retained (e a)).card
      exact_mod_cast (Nat.succ_le_iff.mpr hne.card_pos)
    · change ((W.retained (e a)).card : ℝ) ≤ ((M (e a).1).whole (tag (e a))).card
      exact_mod_cast Finset.card_le_card (hsub (e a))
    · have hid : (W.localTest M tag (e a)).rootBound -
          (W.composition M tag K).A a =
          ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / S.ℓ := by
        unfold localTest certificate CompositionData.A composition
        dsimp only
        change ((Real.log (W.retained (e a)).card +
          (3 / 2 : ℝ) * Real.log ((M (e a).1).mass (tag (e a)).1) +
          (1 / 2 : ℝ) * (((tag (e a)).2.val : ℝ) * ξ + 2 * ξ) * S.ℓ +
          (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4)) / S.ℓ) -
          (Real.log (W.retained (e a)).card / S.ℓ +
          (3 / 2 : ℝ) * (Real.log ((M (e a).1).mass (tag (e a)).1) / S.ℓ) +
          (((tag (e a)).2.val : ℝ) * ξ) / 2) = _
        field_simp [hell.ne']
        <;> ring
      change (W.localTest M tag (e a)).rootBound ≤ (W.composition M tag K).A a + err
      linarith
  · have hs := W.score_bound hS hr hrt hq hbase γ
    change x.score γ ≤ entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
      (∑ j, W.currentProb j * (W.localTest M tag j).score γ) +
      (3 / 2 : ℝ) * Real.log (16 * (q : ℝ) ^ 2) + bstar * S.ℓ +
      (1 / 2 : ℝ) * (Real.log 102487 + Real.log q + Real.log 16) at hs
    change x.score γ / S.ℓ ≤ (W.composition M tag K).Hloc + bstar +
      (∑ a, (W.composition M tag K).p a * ((W.composition M tag K).loc a).nscore γ) + err
    rw [W.composition_Hloc M tag K, W.composition_sum_local_nscore M tag K]
    apply (div_le_iff₀ hell).mpr
    have herr := (div_le_iff₀ hell).mp hscoreerr
    simp only [add_mul, div_mul_cancel₀ _ hell.ne']
    dsimp only [scoreCost] at herr
    linarith

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
