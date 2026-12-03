-- Adapted from this LOT tree, obligation o150, session x0544, commit 43511db72865da7b7219e15c7661ebfd7c7abfcf
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/ReweightCurrent.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ConditionCurrent

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ApertureCoherence

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}

/-- Restrict any full-sample event while keeping the already selected
physical winners. Only their conditional laws are recomputed. This allows
incoming-credit fiber retention after a current cap or numerical event. -/
theorem exists_condition_on_event (W : F.CurrentWinnerData x R prep)
    (event : Ω → Prop) [DecidablePred event] (hevent : 0 < x.eventMass event) :
    ∃ W' : F.CurrentWinnerData (x.condition event hevent)
      (R.condition event hevent) prep, W'.win = W.win := by
  classical
  let y := x.condition event hevent
  let t := F.jointWinnerTag x W.win
  obtain ⟨laws, hnonneg, htotal, hjoint⟩ :=
    exists_normalized_partition_laws y.probability t y.nonneg y.total
  refine ⟨{
    win := W.win
    laws := laws
    nonneg := hnonneg
    total := htotal
    joint := ?_
    mass := fun ω hω => W.mass ω (x.condition_support event hevent hω).2
    endpoint := ?_ }, rfl⟩
  · intro ω j
    have hh := hjoint ω j
    simp only [t, y, jointWinnerTag, ExtendedLaw.condition] at hh ⊢
    convert hh using 1 <;> first | rfl | (split_ifs <;> rfl)
  · intro j hj
    have hsupp (ω : Ω) (hω : 0 < laws j ω) :
        (winningSystem (F.localSystem j.1) (prep j.1) j.2).Admissible
          (R.aperture j.1 (R.label j.1 ω)) ∧
        (winningSystem (F.localSystem j.1) (prep j.1) j.2).Compat
          (geometricSite S r bstar j.1 (x.site ω)) (R.aperture j.1 (R.label j.1 ω)) ∧
        0 < (winningSystem (F.localSystem j.1) (prep j.1) j.2).mass
          (geometricSite S r bstar j.1 (x.site ω)) := by
      obtain ⟨hJ, hyω⟩ := partition_positive_support y.probability t _ laws hjoint hj hω
      have hxω := (x.condition_support event hevent hyω).2
      have hJ' : F.jointWinnerTag x W.win ω = j := hJ
      have hg : geometricTag S r bstar (x.site ω) = j.1 := congrArg Prod.fst hJ'
      have hs := R.support ω hxω
      rw [hg] at hs
      refine ⟨hs.1, hs.2.1, ?_⟩
      have hm := W.mass ω hxω
      rw [hJ'] at hm
      have hp := (x.support ω hxω).2.2
      by_contra hn
      have hn' : (winningSystem (F.localSystem j.1) (prep j.1) j.2).mass
          (geometricSite S r bstar j.1 (x.site ω)) ≤ 0 := le_of_not_gt hn
      have hprod := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 16 * (q : ℝ) ^ 2 by positivity) hn'
      linarith
    exact ⟨⟨laws j, fun ω => geometricSite S r bstar j.1 (x.site ω), R.label j.1,
      hnonneg j, htotal j, hsupp⟩, rfl, rfl, rfl⟩

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
