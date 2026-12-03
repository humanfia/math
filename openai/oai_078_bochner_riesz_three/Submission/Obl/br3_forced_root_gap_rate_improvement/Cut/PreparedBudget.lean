import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCodedDepths
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentRelative
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.GrowthBudget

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

section Precision

variable {γ β err : ℝ} (hG : PacketGrowth γ β)
  (B' Bₑ : ClassBounds) (hB' : B'.Valid) (hBₑ : Bₑ.Valid) (herr : 0 < err)

noncomputable def preparedGrowthPrecision : ℝ :=
  Classical.choose (exists_growth_budget_precision hG B' Bₑ hB' hBₑ herr)

theorem preparedGrowthPrecision_pos :
    0 < preparedGrowthPrecision hG B' Bₑ hB' hBₑ herr :=
  (Classical.choose_spec (exists_growth_budget_precision hG B' Bₑ hB' hBₑ herr)).1

end Precision

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Build the actual relative composition and its growth bounds on any
current law, including each later conditioning of the original sample. -/
theorem prepared_composition_budget {β K err : ℝ}
    (hG : PacketGrowth γ β) (hB' : B'.Valid) (hS : S.InClass B)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (herr : 0 < err)
    (hr : 0 ≤ r) (hb : 0 ≤ bstar) (hrt : r ≤ S.t)
    (hbHP : 2 * bstar ≤ S.HP - S.t) (ht1 : S.t ≤ 1)
    (hC : 0 < C) (hroot : S.RootBoundedS γ K)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hBₑ : Bₑ.Valid) (hearlier : (F.earlierSystem color).InClass Bₑ)
    (hsmall : S.ε < preparedGrowthPrecision hG B' Bₑ hB' hBₑ herr)
    (hbaselow : ∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound)) :
    let tag := fun j : F.CodedPreparedIndex nm ng Hbar ξ =>
      (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1
    ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / S.ℓ ≤ err →
    GeometricCutFamily.CurrentWinnerData.scoreCost
      (Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
        (FiniteCut.CodedAssignedDepthMark Hbar ξ))) / S.ℓ ≤ err →
    (2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
      (3 / 2 : ℝ) * Real.log (Fintype.card
        (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
          (FiniteCut.CodedAssignedDepthMark Hbar ξ)))) / S.ℓ ≤ err →
    (W.composition M tag K).IsBase γ B' (S.t - r) bstar err ∧
    (W.composition M tag K).Kstar bstar ≤ K + β * r + 2 * err ∧
    (∀ a, 0 < (W.composition M tag K).p a →
      ((W.composition M tag K).loc a).nscore γ ≤
        ((W.composition M tag K).loc a).rootBound + β * (S.t - r) + err) := by
  dsimp only
  intro hrooterr hscoreerr hearliererr
  let tag := fun j : F.CodedPreparedIndex nm ng Hbar ξ =>
    (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1
  have hq : 0 < Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
      (FiniteCut.CodedAssignedDepthMark Hbar ξ)) := by
    obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun ω _ => x.nonneg ω)).mp (show (0 : ℝ) < ∑ ω, x.probability ω by rw [x.total]; norm_num)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _)
      (W.win (geometricTag S r bstar (x.site ω))
        (geometricSite S r bstar (geometricTag S r bstar (x.site ω)) (x.site ω))).isLt
  have hsub := F.prepared_retained_subset M (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound W
  have hrel := W.composition_isRel M tag K hB' hS hγ hγ1 hξ hr hb hrt hC hq
    (by linarith only [hbHP, hrt]) color hearlier hroot hsub hbaselow
    hrooterr hscoreerr hearliererr
  have HG := (Classical.choose_spec
    (exists_growth_budget_precision hG B' Bₑ hB' hBₑ herr)).2
    (x.toTest_valid hS hroot) hsmall ht1 (sub_nonneg.mpr hrt)
    (by change S.t - r ≤ S.t; linarith only [hr]) (W.composition M tag K) hrel
  refine ⟨hrel.1, ?_, HG.2⟩
  have htime : S.t - (S.t - r) = r := by ring
  simpa only [ExtendedLaw.toTest, htime] using HG.1

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
