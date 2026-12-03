-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CurrentValues.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentComposition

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
  (W : F.CurrentWinnerData x R prep) {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng) (K : ℝ)

theorem composition_prob_nonneg (a : Fin (W.composition M tag K).nJ) :
    0 ≤ (W.composition M tag K).p a := by
  classical
  unfold composition currentProb fiberMass
  exact Finset.sum_nonneg (fun ω _ => by split_ifs; exact x.nonneg ω; exact le_rfl)

theorem composition_prob_total : (∑ a, (W.composition M tag K).p a) = 1 := by
  change (∑ a, W.currentProb ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a)) = 1
  rw [(Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm.sum_comp W.currentProb]
  simpa only [mul_one, x.total] using
    fiber_sum_mul x.probability (F.jointWinnerTag x W.win) (fun _ => (1 : ℝ))

theorem composition_weighted_value (f : GeometricIndex S r bstar × Fin q → ℝ) :
    (∑ a, (W.composition M tag K).p a *
      f ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a)) =
    ∑ j, W.currentProb j * f j := by
  exact (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm.sum_comp
    (fun j => W.currentProb j * f j)

theorem composition_normalized_value (f : GeometricIndex S r bstar × Fin q → ℝ) :
    (∑ j, W.currentProb j * f j) / S.ℓ =
      ∑ a, (W.composition M tag K).p a *
        (f ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a) / S.ℓ) := by
  rw [W.composition_weighted_value M tag K (fun j => f j / S.ℓ), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Normalize the actual earlier value without losing any current
localizer entropy. The retention coefficient is explicit. -/
theorem composition_value_formula [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (f : GeometricIndex S r bstar × Fin q → ℝ) (s : ℝ)
    (hpoint : ∀ a, 0 < (W.composition M tag K).p a →
      f ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a) / S.ℓ =
        (W.composition M tag K).Aall a - s * (W.composition M tag K).d1 a + bstar) :
    entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) / S.ℓ +
      (∑ j, W.currentProb j * f j) / S.ℓ =
        (W.composition M tag K).Kstar bstar -
          s * (∑ a, (W.composition M tag K).p a * (W.composition M tag K).d1 a) := by
  rw [← W.composition_Hloc M tag K, W.composition_normalized_value M tag K f]
  have hs :
      (∑ a, (W.composition M tag K).p a *
        (f ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a) / S.ℓ)) =
      ∑ a, (W.composition M tag K).p a *
        ((W.composition M tag K).Aall a - s * (W.composition M tag K).d1 a + bstar) := by
    apply Finset.sum_congr rfl
    intro a _
    rcases (W.composition_prob_nonneg M tag K a).eq_or_lt with hz | ha
    · change 0 = W.currentProb ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a) at hz
      simp only [← hz, zero_mul]
    · rw [hpoint a ha]
  rw [hs]
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_left_comm _ s, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [W.composition_prob_total M tag K]
  unfold CompositionData.Kstar
  ring

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
