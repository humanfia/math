import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.PreparedGuards
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.RetainedCurrent
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedNearEvent
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedBudget

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical
open Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy γ ξ η : ℝ} {H : ℕ → ℝ}

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Derive the near event from actual assigned earlier rows and native
alignment, then retain its good incoming key fibers on the original
sample with the actual current winners. -/
theorem exists_prepared_near_current {β α κ K ν rmin ϑ : ℝ}
    (hH : MovingCoherence) (hG : PacketGrowth γ β) (htransport : PositiveTransport)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : γ / 2 < β)
    (hα : 0 < α) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hν : 0 < ν)
    (L : PreparedBaseFamilies S B B' r floorPower C Q E Kenergy γ ξ η H)
    (n : PreparedBaseBin S η) (hS : S.InClass B) (hB : B.Valid) (hB' : B'.Valid) (hC : 0 < C)
    (hK : 0 ≤ Kenergy) {R' θ h Cb Hbar : ℝ} (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R') (hθ : 0 < θ)
    (hθh : θ ≤ h) (hCb : 256 * (2 * R' + 1) ≤ Cb) (ht : S.t = r + 2 * h)
    (hsmall : S.ε < currentCandidatePrecision B' hB' (C * Kenergy) (mul_nonneg hC.le hK)
      floorPower θ hθ)
    {jout : Fin 16}
    {shift : GeometricIndex S r ((n.val : ℝ) * η) → Fin 16}
    {off : GeometricIndex S r ((n.val : ℝ) * η) → Fin 4 → ℝ}
    (hHbar : ∀ j, ((L n).family.localSystem j).HP / 2 ≤ Hbar) (hξ : 0 < ξ)
    (coding : (L n).family.SourceCoding (2 * R' + 1) Cb ((S.HP - S.t) / 2) jout shift off)
    (predict : ℝ × (Fin 4 → ℤ) → ℂ)
    (bound : ∀ j, ((L n).family.localSystem j).n ≤ (L n).family.preparedPopulationBound)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
    {x : ExtendedLaw S D Ω} {R : (L n).family.CurrentRefinement x}
    (W : (L n).family.CurrentWinnerData x R ((L n).family.preparedPartition (L n).classes
      ((L n).family.codedAssignedMarks (L n).classes (L n).assigned hHbar hξ coding predict h)
      ((L n).family.nativeSourceCoarse (2 * R' + 1) shift off)
      ((L n).family.physicalSourceFine Cb ((S.HP - S.t) / 2) jout predict) bound))
    (hq : (Fintype.card (FiniteCut.PreparedSliceTag (preparedMassBinCount B' E ξ)
      (preparedCapBinCount B' Q ξ) (L n).family.preparedPopulationBound
      (FiniteCut.CodedAssignedDepthMark Hbar ξ)) : ℝ) ≤ S.ε ^ (-(1 : ℝ)))
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω))
    (hnominal : ∀ ω, 0 < x.probability ω →
      let geo := geometricTag S r ((n.val : ℝ) * η) (x.site ω)
      LocalStrip.Buffered ((L n).family.localSystem geo)
        (64 * ((2 * R' + 1) * ((L n).family.localSystem geo).ρt)) (shift geo) (off geo)
        (geometricSite S r ((n.val : ℝ) * η) geo (x.site ω)))
    (Mbuf : BufferedMenu S L.sourceTime L.sourceVelocity L.sourcePosition
      Cb r ((S.HP - S.t) / 2) jout)
    (hbuffer : ∀ ω, 0 < x.probability ω →
      ∀ z, L.Possible Cb ((S.HP - S.t) / 2) h θ (x.site ω) z →
        Mbuf.source z = Mbuf.output (x.site ω))
    (hpredict : ∀ ω, 0 < x.probability ω →
      |(apertureFrame (D (x.label ω)) /
        predict (PacketSystem.bufferedKey S Cb r ((S.HP - S.t) / 2) jout (S.c (x.site ω))
          (S.W (x.site ω)) (S.Y (x.site ω)))).im| ≤ S.ε ^ (4 * h))
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hh : 0 < h) (hr : 0 ≤ r) (hrmin : 0 < rmin) (hϑ : 0 < ϑ)
    (hη : 0 < η) (hην : η ≤ ν / 2) (hmargin : 2 * h + 2 * ν ≤ α / 4)
    (hrtime : rmin ≤ r - h / 2) (hearly : S.t ≤ min α (κ / 4)) (ht1 : S.t ≤ 1)
    (hroot : S.RootBoundedS γ K) (hcan : K = PacketSystem.rootLevel S γ)
    (hgap : PacketSystem.RootGap S γ α κ) (hn : ∀ p, ‖predict p‖ = 1)
    (hbaselow : ∀ ω, 0 < x.probability ω → (n.val : ℝ) * η ≤ (D (x.label ω)).b)
    (hshape : ∀ ω, 0 < x.probability ω →
      (D (x.label ω)).b ≤ (n.val : ℝ) * η + η ∧
      (S.HP - S.t) / 2 - ν ≤ (D (x.label ω)).a ∧
      α / 4 ≤ (D (x.label ω)).a - (D (x.label ω)).b)
    (hsmallF : S.ε < min (Cut.preparedAlignmentPrecision B' hB' hR'0 hh hν) 1)
    (hsmallFloor : S.ε < Cut.currentEarlierFloorPrecision B' hB' floorPower C)
    (color : Fin (Fintype.card (L n).family.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hBₑ : Bₑ.Valid) (hearlier : ((L n).family.earlierSystem color).InClass Bₑ)
    (hsmallD : S.ε < depthSelectionPrecision hγ hγ1 hβ hG htransport
      hα hκ hκ3 hh hrmin hϑ Bₑ hBₑ (floorPower + 2 * B'.Hhi + ξ + 4))
    (hsmallG : S.ε < Cut.GeometricCutFamily.preparedGrowthPrecision hG B' Bₑ hB' hBₑ hν)
    (hsmallN : S.ε < nominalBufferPrecision hG B hB ν hν)
    (hrooterr : ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / S.ℓ ≤ ν)
    (hscoreerr : Cut.GeometricCutFamily.CurrentWinnerData.scoreCost
      (Fintype.card (FiniteCut.PreparedSliceTag (Cut.preparedMassBinCount B' E ξ)
        (Cut.preparedCapBinCount B' Q ξ) (L n).family.preparedPopulationBound
        (FiniteCut.CodedAssignedDepthMark Hbar ξ))) / S.ℓ ≤ ν)
    (hearliererr : (2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
      (3 / 2 : ℝ) * Real.log (Fintype.card
        (FiniteCut.PreparedSliceTag (Cut.preparedMassBinCount B' E ξ)
          (Cut.preparedCapBinCount B' Q ξ) (L n).family.preparedPopulationBound
          (FiniteCut.CodedAssignedDepthMark Hbar ξ)))) / S.ℓ ≤ ν)
    (hdepthdef : (3 / 2 : ℝ) * (8 * ν + 5 * ν) - ν ≤
      depthSelectionTolerance hγ hγ1 hβ hG htransport hα hκ hκ3 hh hrmin hϑ)
    (haligncost : Real.log 2 + 3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) +
      (3 / 2 : ℝ) * (Real.log 4 + Real.log (Cut.preparedFiberConstant hH B' hB' R' hR' hR'0)) ≤ ν * S.ℓ)
    (hpointcost : 11 * h + 14 * ν + 3 * ξ ≤ γ * α / 4)
    (hsmallmass : 2 * ϑ + 24 * (8 * ν + 5 * ν) / (γ * α) ≤ 1 / 4)
    (hdef : (x.toTest K).deficit γ β ≤ 8 * ν) (hlog : Real.log 2 / S.ℓ ≤ ν)
    {Key Wt : Type} [DecidableEq Key] [DecidableEq Wt]
    (key : Ω → Key) (fine : Ω → Wt) {uc : ℝ} (huc : 0 ≤ uc)
    (hcredit : ∀ ω, 0 < x.probability ω →
      Submission.Lib.BR3PacketFinite.Information.fiberMass x.probability
        (fun z => (fine z, key z)) (fine ω, key ω) ≤
      uc * Submission.Lib.BR3PacketFinite.Information.fiberMass x.probability key (key ω)) :
    ∃ (event : Ω → Prop) (_ : DecidablePred event) (hE : 0 < x.eventMass event)
      (W' : (L n).family.CurrentWinnerData (x.condition event hE) (R.condition event hE)
        ((L n).family.preparedPartition (L n).classes
          ((L n).family.codedAssignedMarks (L n).classes (L n).assigned hHbar hξ coding predict h)
          ((L n).family.nativeSourceCoarse (2 * R' + 1) shift off)
          ((L n).family.physicalSourceFine Cb ((S.HP - S.t) / 2) jout predict) bound)),
      W'.win = W.win ∧ (3 / 8 : ℝ) ≤ x.eventMass event ∧
      ((x.condition event hE).toTest K).deficit γ β ≤ 30 * ν ∧
      (∀ ω, 0 < (x.condition event hE).probability ω → 0 < x.probability ω) ∧
      (∀ j, 0 < W'.currentProb j → ((L n).family.preparedCodedMark j).2.2 = false) ∧
      (∀ ω, 0 < (x.condition event hE).probability ω →
        Submission.Lib.BR3PacketFinite.Information.fiberMass (x.condition event hE).probability
          (fun z => (fine z, key z)) (fine ω, key ω) ≤
        ((8 / 3 : ℝ) * uc) *
          Submission.Lib.BR3PacketFinite.Information.fiberMass (x.condition event hE).probability key (key ω)) := by
  classical
  have hb := (Cut.preparedBaseBin_bounds hS hη n).1
  have hbHP := (Cut.preparedBaseBin_bounds hS hη n).2
  have hrt : r ≤ S.t := by linarith only [ht, hh]
  have hCt : 0 < C := hC
  have HB := (L n).family.prepared_composition_budget (L n).classes (L n).assigned hHbar hξ
    coding predict h bound hG hB' hS hγ.le hγ1.le hν hr hb hrt hbHP ht1 hCt hroot
    color hBₑ hearlier hsmallG hbaselow W hrooterr hscoreerr hearliererr
  have hguards := prepared_truncation_alignment L n hS hB' hC.le hK hR' hR'0 hθ hθh hCb ht
    hsmall hHbar hξ coding predict bound W hq hfloor hnominal Mbuf hbuffer hpredict
  have hmass := (L n).family.prepared_near_event_mass (L n).classes (L n).assigned hHbar hξ
    coding predict h bound hH hB' hS hCt hr hb hR' hR'0 hn hγ hγ1 hβ hG htransport hα hκ hκ3
    hh hrmin hϑ hν hη.le hην hν.le hθh hmargin (by linarith only [ht]) hrtime hearly hroot hcan hgap
    hsmallF hsmallFloor color hBₑ hearlier hsmallD hshape hfloor W hq HB.1 HB.2.1 HB.2.2 hearliererr
    (by linarith only [hdef, hdepthdef]) (fun j hj => (hguards j hj).1)
    (fun j hj => (hguards j hj).2) haligncost hpointcost (by
      have hd : 24 * ((x.toTest K).deficit γ β + 5 * ν) ≤ 24 * (8 * ν + 5 * ν) := by
        linarith only [hdef]
      have he := div_le_div_of_nonneg_right hd (mul_pos hγ hα).le
      linarith only [he, hsmallmass])
  obtain ⟨event, hdec, hE, W', hwin, hmass', hdef', hsup, hc⟩ :=
    exists_retained_current hG hB hS hν hsmallN hroot W key fine huc hcredit
      (fun ω => ((L n).family.preparedCodedMark ((L n).family.jointWinnerTag x W.win ω)).2.2 = false)
      hmass
  letI : DecidablePred event := hdec
  refine ⟨event, hdec, hE, W', hwin, hmass', ?_, (fun ω hω => (hsup ω hω).2), ?_, hc⟩
  · have hnum : (x.toTest K).deficit γ β + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t ≤
        (21 / 2 : ℝ) * ν := by
      rw [mul_div_assoc]
      nlinarith only [hdef, hlog, ht1, hν]
    calc
      _ ≤ ((x.toTest K).deficit γ β + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) /
          x.eventMass event := hdef'
      _ ≤ ((21 / 2 : ℝ) * ν) / x.eventMass event := div_le_div_of_nonneg_right hnum hE.le
      _ ≤ ((21 / 2 : ℝ) * ν) / (3 / 8 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hmass'
      _ ≤ 30 * ν := by linarith only [hν]
  · intro j hj
    exact W'.currentProb_property (fun j => ((L n).family.preparedCodedMark j).2.2 = false)
      (fun ω hω => by
        change ((L n).family.preparedCodedMark ((L n).family.jointWinnerTag x W'.win ω)).2.2 = false
        rw [hwin]
        exact (hsup ω hω).1) j hj

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
