import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentComposition
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.ReweightCurrent

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace ExtendedLaw

variable {S : PacketSystem} {n : ℕ} {D : Fin n → Aperture}
  {Ω : Type*} [Fintype Ω] (x : ExtendedLaw S D Ω)

/-- The probability of a current-tag event is computed using its actual
current marginal, including after arbitrary full-sample conditioning. -/
theorem eventMass_tag {J : Type*} [Fintype J] (tag : Ω → J)
    (good : J → Prop) [DecidablePred good] :
    x.eventMass (fun ω => good (tag ω)) =
      ∑ j, if good j then fiberMass x.probability tag j else 0 := by
  classical
  have hh := fiber_sum_mul x.probability tag (fun j => if good j then (1 : ℝ) else 0)
  simpa only [mul_ite, mul_one, mul_zero, eventMass] using hh.symm

/-- Every positive tag fiber contains a positive sample. Thus a support
property of the full sample also holds on every positive current tag. -/
theorem tag_property_of_support {J : Type*} (tag : Ω → J) (good : J → Prop)
    (hsupport : ∀ ω, 0 < x.probability ω → good (tag ω))
    (j : J) (hj : 0 < fiberMass x.probability tag j) : good j := by
  classical
  unfold fiberMass at hj
  obtain ⟨ω, -, hω⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun ω _ => show 0 ≤ (if tag ω = j then x.probability ω else 0) by
      split_ifs <;> first | exact x.nonneg ω | exact le_rfl)).mp hj
  split_ifs at hω with htag
  · rw [← htag]
    exact hsupport ω hω
  · exact (lt_irrefl 0 hω).elim

end ExtendedLaw

namespace Cut.GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : Cut.GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : Cut.GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

/-- Transfer a constructed refinement and its physical winners along an
exact equality of full laws. The selected winner map is unchanged. -/
theorem exists_of_equal_law {y : ExtendedLaw S D Ω} (hy : y = x) :
    ∃ (R' : F.CurrentRefinement y) (W' : F.CurrentWinnerData y R' prep),
      W'.win = W.win := by
  subst y
  exact ⟨R, W, rfl⟩

/-- Joint current tags agree when the actual site and winner maps agree.
The dependent local-site index is changed together with its localizer. -/
theorem jointTag_eq {y : ExtendedLaw S D Ω} {Ry : F.CurrentRefinement y}
    (wy : F.CurrentWinnerData y Ry prep) (hsite : x.site = y.site)
    (hwin : W.win = wy.win) :
    F.jointWinnerTag x W.win = F.jointWinnerTag y wy.win := by
  rw [hwin]
  exact congrArg (fun f : Ω → Fin S.m => fun ω =>
    (Cut.geometricTag S r bstar (f ω),
      wy.win (Cut.geometricTag S r bstar (f ω))
        (Cut.geometricSite S r bstar (Cut.geometricTag S r bstar (f ω)) (f ω)))) hsite

/-- The encoded finite composition marginal is precisely the pushforward
of the current full law by its current geometric/winner tag. -/
theorem composition_tag_marginal
    {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : Cut.GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (Cut.GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng) (K : ℝ)
    (a : Fin (Fintype.card (Cut.GeometricIndex S r bstar × Fin q))) :
    fiberMass x.probability
      (fun ω => (Fintype.equivFin (Cut.GeometricIndex S r bstar × Fin q))
        (F.jointWinnerTag x W.win ω)) a = (W.composition M tag K).p a := by
  classical
  unfold fiberMass
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Equiv.apply_eq_iff_eq_symm_apply]
  split_ifs <;> rfl

end Cut.GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_critical_packet_forced_root_reduction
