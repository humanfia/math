import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentLocalLaw
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NormalizedSigma

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData

open scoped BigOperators Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

theorem currentProb_property
    (P : GeometricIndex S r bstar × Fin q → Prop)
    (hP : ∀ ω, 0 < x.probability ω → P (F.jointWinnerTag x W.win ω))
    (j : GeometricIndex S r bstar × Fin q) (hj : 0 < W.currentProb j) : P j := by
  obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun ω _ => W.nonneg j ω)).mp (show (0 : ℝ) < ∑ ω, W.laws j ω by rw [W.total]; norm_num)
  obtain ⟨hJ, hp⟩ := W.laws_support j hj ω hω
  exact hJ ▸ hP ω hp

/-- Removing two depth-bad events and the far part of their complement
leaves their actual complementary mass on the full original sample. -/
theorem good_current_event_mass
    (badA badB : GeometricIndex S r bstar × Fin q → Prop)
    [DecidablePred badA] [DecidablePred badB]
    (far : GeometricIndex S r bstar × Fin q → Bool)
    {ϑA ϑB ϑF : ℝ}
    (hA : (∑ j, if badA j then W.currentProb j else 0) ≤ ϑA)
    (hB : (∑ j, if badB j then W.currentProb j else 0) ≤ ϑB)
    (hF : (∑ j, if ¬ badA j ∧ ¬ badB j ∧ far j = true then W.currentProb j else 0) ≤ ϑF) :
    1 - (ϑA + ϑB + ϑF) ≤ x.eventMass (fun ω =>
      let j := F.jointWinnerTag x W.win ω
      ¬ badA j ∧ ¬ badB j ∧ far j = false) := by
  classical
  let good := fun j : GeometricIndex S r bstar × Fin q => ¬ badA j ∧ ¬ badB j ∧ far j = false
  have hp (j : GeometricIndex S r bstar × Fin q) :
      W.currentProb j ≤ (if badA j then W.currentProb j else 0) +
        (if badB j then W.currentProb j else 0) +
        (if ¬ badA j ∧ ¬ badB j ∧ far j = true then W.currentProb j else 0) +
        (if good j then W.currentProb j else 0) := by
    have hπ : 0 ≤ W.currentProb j := by
      unfold currentProb Submission.Lib.BR3PacketFinite.Information.fiberMass
      exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp [x.nonneg ω])
    rcases Bool.eq_false_or_eq_true (far j) with hf | hf <;>
      by_cases ha : badA j <;> by_cases hb : badB j <;>
      simp only [good, ha, hb, hf, not_true_eq_false, not_false_eq_true,
        Bool.false_eq_true, Bool.true_eq_false, and_true, true_and, and_false, false_and,
        if_true, if_false] <;> linarith only [hπ]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hp j
  simp only [Finset.sum_add_distrib] at hs
  rw [Chain.currentProb_total W] at hs
  have heq : x.eventMass (fun ω => good (F.jointWinnerTag x W.win ω)) =
      ∑ j, if good j then W.currentProb j else 0 := by
    have H := Submission.Lib.BR3PacketFinite.Information.fiber_sum_mul x.probability
      (F.jointWinnerTag x W.win) (fun j => if good j then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at H
    exact H.symm
  rw [heq]
  linarith only [hs, hA, hB, hF]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
