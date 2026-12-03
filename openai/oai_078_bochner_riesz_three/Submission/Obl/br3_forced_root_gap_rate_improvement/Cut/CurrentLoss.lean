import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentBiasedScore
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Deficits

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData

open scoped BigOperators Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)
  {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)

set_option backward.isDefEq.respectTransparency false in
/-- The first deficit is exactly the raw whole/retained population loss
of the actual current numerical class. -/
theorem retained_loss_eq (K : ℝ)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    (a : Fin (Fintype.card (GeometricIndex S r bstar × Fin q))) :
    let j := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a
    0 < W.currentProb j →
    (W.composition M tag K).d1 a =
      Real.log ((((M j.1).whole (tag j)).card : ℝ) / (W.retained j).card) / S.ℓ := by
  dsimp only
  let j := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a
  intro hj
  have hr : 0 < ((W.retained j).card : ℝ) :=
    Nat.cast_pos.mpr (W.retained_nonempty j hj).card_pos
  have hw : 0 < (((M j.1).whole (tag j)).card : ℝ) := hr.trans_le
    (by exact_mod_cast Finset.card_le_card (hsub j))
  change (Real.log ((M j.1).whole (tag j)).card / S.ℓ +
    (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
    ((tag j).2.val : ℝ) * ξ / 2) -
    (Real.log (W.retained j).card / S.ℓ +
      (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
      ((tag j).2.val : ℝ) * ξ / 2) = _
  rw [Real.log_div hw.ne' hr.ne']
  ring

set_option backward.isDefEq.respectTransparency false in
theorem local_third_deficit_eq (K β err : ℝ)
    (a : Fin (Fintype.card (GeometricIndex S r bstar × Fin q))) :
    let j := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a
    (W.composition M tag K).d3 γ β (S.t - r) err a =
      (W.localTest M tag j).rootBound + β * (S.t - r) -
        (W.localTest M tag j).nscore γ + err := rfl

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
