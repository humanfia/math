import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NominalBuffer
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ReweightCurrent

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- Retain good incoming key fibers inside a high-mass prepared event,
keeping the actual current winners and every original sample coordinate. -/
theorem exists_retained_current {γ β : ℝ} (hG : PacketGrowth γ β)
    {S : PacketSystem} {B B' : ClassBounds} (hB : B.Valid) (hS : S.InClass B)
    {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
    {F : Cut.GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
    {ν K : ℝ} (hν : 0 < ν)
    (hsmall : S.ε < nominalBufferPrecision hG B hB ν hν)
    (hK : S.RootBoundedS γ K)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
    {prep : ∀ geo : Cut.GeometricIndex S r bstar, Fin (F.localSystem geo).n → Fin q}
    (W : F.CurrentWinnerData x R prep)
    {Key Wt : Type*} [DecidableEq Key] [DecidableEq Wt]
    (key : Ω → Key) (fine : Ω → Wt) {uc : ℝ} (huc : 0 ≤ uc)
    (hcredit : ∀ ω, 0 < x.probability ω →
      fiberMass x.probability (fun z => (fine z, key z)) (fine ω, key ω) ≤
        uc * fiberMass x.probability key (key ω))
    (A : Ω → Prop) [DecidablePred A] (hA : (3 / 4 : ℝ) ≤ x.eventMass A) :
    ∃ (event : Ω → Prop) (_ : DecidablePred event) (hE : 0 < x.eventMass event)
      (W' : F.CurrentWinnerData (x.condition event hE) (R.condition event hE) prep),
      W'.win = W.win ∧ (3 / 8 : ℝ) ≤ x.eventMass event ∧
      ((x.condition event hE).toTest K).deficit γ β ≤
        ((x.toTest K).deficit γ β + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) /
          x.eventMass event ∧
      (∀ ω, 0 < (x.condition event hE).probability ω → A ω ∧ 0 < x.probability ω) ∧
      (∀ ω, 0 < (x.condition event hE).probability ω →
        fiberMass (x.condition event hE).probability
            (fun z => (fine z, key z)) (fine ω, key ω) ≤
          ((8 / 3 : ℝ) * uc) * fiberMass (x.condition event hE).probability key (key ω)) := by
  have hApos : 0 < x.eventMass A := lt_of_lt_of_le (by norm_num) hA
  obtain ⟨good, hgooddec, hE, hmass, hpoint⟩ := exists_retained_condition x key fine huc
    hcredit A hApos (z := 1 / 2) (by norm_num) (by norm_num)
  letI : DecidablePred good := hgooddec
  let event := fun ω => A ω ∧ good (key ω)
  have hmass' : (3 / 8 : ℝ) ≤ x.eventMass event := by
    dsimp only [event]
    linarith only [hmass, hA]
  obtain ⟨W', hwin⟩ := W.exists_condition_on_event event hE
  refine ⟨event, inferInstance, hE, W', hwin, hmass', ?_, ?_, ?_⟩
  · exact (Classical.choose_spec (ExtendedLaw.condition_deficit_le hG hB hν)).2
      S hS hsmall K hK k D Ω x event hE
  · intro ω hω
    have hs := x.condition_support event hE hω
    exact ⟨hs.1.1, hs.2⟩
  · intro ω hω
    have hp := hpoint ω hω
    have hden : 0 < x.eventMass A * (1 / 2 : ℝ) := by positivity
    have hcoef : uc / (x.eventMass A * (1 / 2 : ℝ)) ≤ (8 / 3 : ℝ) * uc := by
      apply (div_le_iff₀ hden).mpr
      have hm := mul_le_mul_of_nonneg_left hA huc
      nlinarith only [hm]
    have hkey : 0 ≤ fiberMass (x.condition event hE).probability key (key ω) := by
      unfold fiberMass
      exact Finset.sum_nonneg (fun z _ => by
        split_ifs
        · exact (x.condition event hE).nonneg z
        · exact le_rfl)
    exact hp.trans (mul_le_mul_of_nonneg_right hcoef hkey)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
