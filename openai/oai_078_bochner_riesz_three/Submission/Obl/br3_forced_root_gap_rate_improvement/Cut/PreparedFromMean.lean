import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedOutgoing
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedHighCount
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedBudget

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
  {γ ξ Hbar Cb u Cn : ℝ} {nm ng : ℕ} {jout : Fin 16}
  {shift : GeometricIndex S r bstar → Fin 16}
  {off : GeometricIndex S r bstar → Fin 4 → ℝ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (G : ∀ j, (M j).AssignedGeometry)
  (hHbar : ∀ j, (F.localSystem j).HP / 2 ≤ Hbar) (hξ : 0 < ξ)
  (coding : F.SourceCoding Cn Cb u jout shift off)
  (predict : ℝ × (Fin 4 → ℤ) → ℂ) (h : ℝ)
  (bound : ∀ j, (F.localSystem j).n ≤ F.preparedPopulationBound)
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A mean native count gain on aligned current classes produces the
actual earlier test, with the prescribed score tolerance and raw
physical geometric credit. -/
theorem exists_prepared_outgoing_of_mean {β K err kout δ D0 outTol : ℝ}
    (hG : PacketGrowth γ β) (hB : B.Valid) (hB' : B'.Valid) (hS : S.InClass B)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (herr : 0 < err)
    (hh : 0 < h) (hCn : 0 < Cn) (hCb : 1 ≤ Cb) (hn : ∀ p, ‖predict p‖ = 1)
    (hr : 0 ≤ r) (hb : 0 ≤ bstar) (ht : S.t - r = 2 * h)
    (hbHP : 2 * bstar ≤ S.HP - S.t) (ht1 : S.t ≤ 1)
    (hu : u = (S.HP - S.t) / 2)
    (hC : 0 < C) (hroot : S.RootBoundedS γ K)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hBₑ : Bₑ.Valid) (hearlier : (F.earlierSystem color).InClass Bₑ)
    (hsmallG : S.ε < preparedGrowthPrecision hG B' Bₑ hB' hBₑ herr)
    (hsmallN : S.ε < Chain.nominalBufferPrecision hG B hB err herr)
    (hbaselow : ∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b)
    (hkout : 0 ≤ kout) (hδ : 0 < δ) (hD0 : 0 ≤ D0) (hout : 0 ≤ outTol)
    (hcap : Real.log (256 * Cn + 7) / S.ℓ ≤ h)
    (hlog : Real.log 2 / S.ℓ ≤ outTol)
    (hdef : (x.toTest K).deficit γ β ≤ D0)
    (hfinal : (3 / 2 : ℝ) *
      ((D0 + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + err * S.t) / (δ / (2 * h)) + 5 * err) - err ≤ outTol)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound)) :
    ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / S.ℓ ≤ err →
    GeometricCutFamily.CurrentWinnerData.scoreCost
      (Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
        (FiniteCut.CodedAssignedDepthMark Hbar ξ))) / S.ℓ ≤ err →
    (2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
      (3 / 2 : ℝ) * Real.log (Fintype.card
        (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
          (FiniteCut.CodedAssignedDepthMark Hbar ξ)))) / S.ℓ ≤ err →
    (∀ j, 0 < W.currentProb j → (F.preparedCodedMark j).2.2 = false) →
    kout + δ ≤ ∑ j, W.currentProb j *
      (((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
        (Real.log 2 / S.ℓ)) →
    ∃ U : ScoreTest, U.Valid Bₑ γ ∧ PacketSystem.SameInput S U.system ∧
      U.system.t = r ∧ U.rootBound = K ∧ U.deficit γ β ≤ outTol ∧
      Chain.HasGeometricCredit U kout outTol h Cb := by
  intro hrooterr hscoreerr hearliererr hnear hmean
  let count := fun j : F.CodedPreparedIndex nm ng Hbar ξ =>
    ((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
      (Real.log 2 / S.ℓ)
  let good := fun j => kout ≤ count j
  let event := fun ω => good (F.jointWinnerTag x W.win ω)
  obtain ⟨hE, hmass, hdy, hpos⟩ := F.exists_prepared_high_count M G hHbar hξ coding predict h bound
    hG hB hS herr hh hCn hn ht hsmallN hroot hkout hδ hcap W hmean
  let W' := W.condition good hE
  have hrt : r ≤ S.t := by linarith only [ht, hh]
  have hbase' : ∀ ω, 0 < (x.condition event hE).probability ω →
      bstar ≤ (D ((x.condition event hE).label ω)).b := by
    intro ω hω
    exact hbaselow ω (x.condition_support event hE hω).2
  have HB := F.prepared_composition_budget M G hHbar hξ coding predict h bound
    hG hB' hS hγ hγ1 herr hr hb hrt hbHP ht1 hC hroot color hBₑ hearlier hsmallG
    hbase' W' hrooterr hscoreerr hearliererr
  have hnear' : ∀ j, 0 < W'.currentProb j → (F.preparedCodedMark j).2.2 = false := by
    intro j hj
    exact hnear j (hpos j hj).1
  have hcount' : ∀ j, 0 < W'.currentProb j → kout ≤ count j := by
    intro j hj
    exact (hpos j hj).2
  obtain ⟨U, hU, hsame, htime, hK, hdU, hcU⟩ :=
    F.exists_prepared_outgoing M G hHbar hξ coding predict h bound hS hC hr hb
      (by linarith only [ht]) hCb hn hu color hearlier hroot hout hlog W'
      HB.1 HB.2.1 HB.2.2 hearliererr hnear' hcount'
  have hell := PacketSystem.logPrecision_pos hS
  have hnum : 0 ≤ D0 + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + err * S.t := by
    have ht0 : 0 ≤ S.t := by linarith only [hr, ht, hh]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hyr : ((x.condition event hE).toTest K).deficit γ β ≤
      (D0 + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + err * S.t) / (δ / (2 * h)) := by
    calc
      _ ≤ ((x.toTest K).deficit γ β + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + err * S.t) /
          x.eventMass event := hdy
      _ ≤ (D0 + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + err * S.t) / x.eventMass event :=
        div_le_div_of_nonneg_right (by linarith only [hdef]) hE.le
      _ ≤ _ := div_le_div_of_nonneg_left hnum (div_pos hδ (by positivity)) hmass
  refine ⟨U, hU, hsame, htime, hK, ?_, hcU⟩
  exact hdU.trans ((by linarith only [hyr] :
    (3 / 2 : ℝ) * (((x.condition event hE).toTest K).deficit γ β + 5 * err) - err ≤
      (3 / 2 : ℝ) *
        ((D0 + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + err * S.t) / (δ / (2 * h)) + 5 * err) - err).trans hfinal)

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
