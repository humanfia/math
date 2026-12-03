-- Adapted from this LOT tree, obligation o150, session x0544, commit efa73002897fdee513320b451e3705ffa95f814b
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/ConditionCurrent.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentWinners

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω : Type*} [Fintype Ω] (x : ExtendedLaw S D Ω)

/-- Conditioning on an event known by a current tag preserves every
positive conditional tag law, with the exact new marginal displayed. -/
theorem condition_tag_fiberMass {J : Type*} (tag : Ω → J)
    (good : J → Prop) [DecidablePred good]
    (hg : 0 < x.eventMass (fun ω => good (tag ω))) (j : J) :
    fiberMass (x.condition (fun ω => good (tag ω)) hg).probability tag j =
      if good j then fiberMass x.probability tag j / x.eventMass (fun ω => good (tag ω)) else 0 := by
  classical
  by_cases hj : good j
  · simp only [if_pos hj, fiberMass]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases ht : tag ω = j <;> simp [condition, ht, hj]
  · simp only [if_neg hj, fiberMass]
    apply Finset.sum_eq_zero
    intro ω _
    by_cases ht : tag ω = j <;> simp [condition, ht, hj]

theorem positive_tag_condition {J : Type*} (tag : Ω → J)
    (good : J → Prop) [DecidablePred good]
    (hg : 0 < x.eventMass (fun ω => good (tag ω))) (j : J)
    (hj : 0 < fiberMass (x.condition (fun ω => good (tag ω)) hg).probability tag j) :
    good j ∧ 0 < fiberMass x.probability tag j := by
  rw [x.condition_tag_fiberMass tag good hg j] at hj
  split_ifs at hj with hgood
  · exact ⟨hgood, (div_pos_iff_of_pos_right hg).mp hj⟩
  · exact (lt_irrefl 0 hj).elim

end ExtendedLaw

namespace Cut.GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω}

/-- Restrict the original full sample without changing its actual
nominal aperture maps or its prechosen geometric/atom families. -/
noncomputable def CurrentRefinement.condition (R : F.CurrentRefinement x)
    (event : Ω → Prop) [DecidablePred event] (hg : 0 < x.eventMass event) :
    F.CurrentRefinement (x.condition event hg) where
  labels := R.labels
  aperture := R.aperture
  label := R.label
  equivalence := R.equivalence
  parent := R.parent
  shape := R.shape
  support ω hω := R.support ω (x.condition_support event hg hω).2

namespace CurrentWinnerData

variable {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

/-- A current-localizer event preserves every selected system and every
conditional local law EXACTLY. The original sample is conditioned first;
no physical sites or aperture labels are duplicated. -/
noncomputable def condition (good : (GeometricIndex S r bstar × Fin q) → Prop)
    [DecidablePred good]
    (hg : 0 < x.eventMass (fun ω => good (F.jointWinnerTag x W.win ω))) :
    F.CurrentWinnerData
      (x.condition (fun ω => good (F.jointWinnerTag x W.win ω)) hg)
      (R.condition (fun ω => good (F.jointWinnerTag x W.win ω)) hg) prep := by
  classical
  let t := F.jointWinnerTag x W.win
  let y := x.condition (fun ω => good (t ω)) hg
  have hf (j : GeometricIndex S r bstar × Fin q) :
      fiberMass y.probability t j =
        if good j then fiberMass x.probability t j / x.eventMass (fun ω => good (t ω)) else 0 :=
    x.condition_tag_fiberMass t good hg j
  refine {
    win := W.win
    laws := W.laws
    nonneg := W.nonneg
    total := W.total
    joint := ?_
    mass := fun ω hω => W.mass ω (x.condition_support _ hg hω).2
    endpoint := ?_ }
  · intro ω j
    change (if t ω = j then y.probability ω else 0) = fiberMass y.probability t j * W.laws j ω
    rw [hf]
    by_cases hj : good j
    · rw [if_pos hj]
      calc
        _ = (if t ω = j then x.probability ω else 0) /
            x.eventMass (fun ω => good (t ω)) := by
          by_cases ht : t ω = j <;> simp [y, ExtendedLaw.condition, ht, hj]
        _ = (fiberMass x.probability t j * W.laws j ω) /
            x.eventMass (fun ω => good (t ω)) := by
          congr 1
          by_cases ht : t ω = j
          · have ht' : F.jointWinnerTag x W.win ω = j := ht
            simpa only [t, if_pos ht'] using W.joint ω j
          · have ht' : F.jointWinnerTag x W.win ω ≠ j := ht
            simpa only [t, if_neg ht'] using W.joint ω j
        _ = _ := by ring
    · rw [if_neg hj, zero_mul]
      by_cases ht : t ω = j <;> simp [y, ExtendedLaw.condition, ht, hj]
  · intro j hj
    have hold := (x.positive_tag_condition t good hg j hj).2
    exact W.endpoint j hold

end CurrentWinnerData

end Cut.GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement
