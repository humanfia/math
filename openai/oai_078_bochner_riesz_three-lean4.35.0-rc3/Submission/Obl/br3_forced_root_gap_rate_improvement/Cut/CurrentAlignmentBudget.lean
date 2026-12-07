import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentLoss
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.AlignmentBudget

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData

open scoped BigOperators Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)
  {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)

set_option backward.isDefEq.respectTransparency false in
/-- Charge a native physical assigned-frame obstruction to the full
current four-deficit budget, with no deletion of localizer entropy. -/
theorem current_alignment_bad_mass_le (hS : S.InClass B) (K : ℝ)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    {β err α cost : ℝ}
    (hbase : (W.composition M tag K).IsBase γ B' (S.t - r) bstar err)
    (hbefore : (W.composition M tag K).Kstar bstar ≤ K + β * r + 2 * err)
    (hlocal : ∀ a, 0 < (W.composition M tag K).p a →
      ((W.composition M tag K).loc a).nscore γ ≤
        ((W.composition M tag K).loc a).rootBound + β * (S.t - r) + err)
    (hγ : 0 < γ) (hα : 0 < α) (hcost : cost ≤ γ * α / 4)
    (bad : GeometricIndex S r bstar × Fin q → Prop) [DecidablePred bad]
    (hpoint : ∀ j, 0 < W.currentProb j → bad j →
      γ * α / 2 ≤ Real.log ((((M j.1).whole (tag j)).card : ℝ) / (W.retained j).card) / S.ℓ +
        3 * ((W.localTest M tag j).rootBound + β * (S.t - r) -
          (W.localTest M tag j).nscore γ + err) + cost) :
    (∑ j, if bad j then W.currentProb j else 0) ≤
      24 * ((x.toTest K).deficit γ β + 5 * err) / (γ * α) := by
  let e := Fintype.equivFin (GeometricIndex S r bstar × Fin q)
  have H := (W.composition M tag K).alignment_bad_mass_le
    (PacketSystem.logPrecision_pos hS) hbase
    (by dsimp only [ExtendedLaw.toTest]; convert hbefore using 1 <;> ring) hlocal hγ hα hcost
    (fun a => bad (e.symm a)) (fun a ha hbad => by
      rw [W.retained_loss_eq M tag K hsub a ha, W.local_third_deficit_eq M tag K β err a]
      exact hpoint (e.symm a) ha hbad)
  change (∑ a, if bad (e.symm a) then W.currentProb (e.symm a) else 0) ≤ _ at H
  rw [e.symm.sum_comp (fun j => if bad j then W.currentProb j else 0)] at H
  exact H

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
