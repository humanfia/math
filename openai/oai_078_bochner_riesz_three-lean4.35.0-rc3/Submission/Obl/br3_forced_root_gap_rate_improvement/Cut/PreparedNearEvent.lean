import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedFarObstruction
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedEarlier
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentDepthSelection
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentAlignmentBudget
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentGoodEvent
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NativeSigma

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
  {γ ξ Hbar Cb u R' : ℝ} {nm ng : ℕ} {jout : Fin 16}
  {shift : GeometricIndex S r bstar → Fin 16}
  {off : GeometricIndex S r bstar → Fin 4 → ℝ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (G : ∀ j, (M j).AssignedGeometry)
  (hHbar : ∀ j, (F.localSystem j).HP / 2 ≤ Hbar) (hξ : 0 < ξ)
  (coding : F.SourceCoding (2 * R' + 1) Cb u jout shift off)
  (predict : ℝ × (Fin 4 → ℤ) → ℂ) (h : ℝ)
  (bound : ∀ j, (F.localSystem j).n ≤ F.preparedPopulationBound)
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native assigned earlier law and full four-deficit budget leave a
large actual event of current classes with aligned assigned frames. -/
theorem prepared_near_event_mass (hH : MovingCoherence) (hB' : B'.Valid)
    (hS : S.InClass B) (hC : 0 < C) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R') (hn : ∀ p, ‖predict p‖ = 1)
    {α κ β η ηb θ err K rmin ϑ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : γ / 2 < β)
    (hG : PacketGrowth γ β) (htransport : PositiveTransport)
    (hα : 0 < α) (hκ : 0 < κ) (hκ3 : κ ≤ 3)
    (hh : 0 < h) (hrmin : 0 < rmin) (hϑ : 0 < ϑ)
    (hη : 0 < η) (hηb : 0 ≤ ηb) (hηbη : ηb ≤ η / 2)
    (herr : 0 ≤ err) (hθ : θ ≤ h)
    (hmargin : 2 * h + 2 * η ≤ α / 4)
    (ht : S.t - r = 2 * h) (hrtime : rmin ≤ r - h / 2)
    (hearly : S.t ≤ min α (κ / 4))
    (hroot : S.RootBoundedS γ K) (hcan : K = PacketSystem.rootLevel S γ)
    (hgap : PacketSystem.RootGap S γ α κ)
    (hsmallF : S.ε < min (preparedAlignmentPrecision B' hB' hR'0 hh hη) 1)
    (hsmallFloor : S.ε < currentEarlierFloorPrecision B' hB' floorPower C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hBₑ : Bₑ.Valid) (hearlier : (F.earlierSystem color).InClass Bₑ)
    (hsmallD : S.ε < depthSelectionPrecision hγ hγ1 hβ hG htransport
      hα hκ hκ3 hh hrmin hϑ Bₑ hBₑ (floorPower + 2 * B'.Hhi + ξ + 4))
    (hshape : ∀ ω, 0 < x.probability ω →
      (D (x.label ω)).b ≤ bstar + ηb ∧
      (S.HP - S.t) / 2 - η ≤ (D (x.label ω)).a ∧
      α / 4 ≤ (D (x.label ω)).a - (D (x.label ω)).b)
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω))
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off)
      (F.physicalSourceFine Cb u jout predict) bound)) :
    let J := F.CodedPreparedIndex nm ng Hbar ξ
    let prep := F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound
    let sys := fun j : J => winningSystem (F.localSystem j.1) (prep j.1) j.2
    let tag := fun j : J => (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1
    (Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
      (FiniteCut.CodedAssignedDepthMark Hbar ξ)) : ℝ) ≤ S.ε ^ (-(1 : ℝ)) →
    (W.composition M tag K).IsBase γ B' (S.t - r) bstar err →
    (W.composition M tag K).Kstar bstar ≤ K + β * r + 2 * err →
    (∀ a, 0 < (W.composition M tag K).p a →
      ((W.composition M tag K).loc a).nscore γ ≤
        ((W.composition M tag K).loc a).rootBound + β * (S.t - r) + err) →
    (2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
      (3 / 2 : ℝ) * Real.log (Fintype.card
        (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
          (FiniteCut.CodedAssignedDepthMark Hbar ξ)))) / S.ℓ ≤ err →
    (3 / 2 : ℝ) * ((x.toTest K).deficit γ β + 5 * err) - err ≤
      depthSelectionTolerance hγ hγ1 hβ hG htransport hα hκ hκ3 hh hrmin hϑ →
    (∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      (sys j).mass ((W.localLaw j hj).site ω) ≤ 4 *
        ‖(sys j).pairing ((W.localLaw j hj).site ω)
          ((sys j).superpos (Chain.nativeCand W R' θ shift off j ((W.localLaw j hj).site ω))
            (sys j).co)‖ ^ 2) →
    (∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      |(apertureFrame (R.aperture j.1 ((W.localLaw j hj).label ω)) /
        coding.normals predict j.1 (F.preparedDecode j).1.2.1
          (LocalStrip.query (sys j) (64 * ((2 * R' + 1) * (sys j).ρt))
            (shift j.1) (off j.1) ((W.localLaw j hj).site ω)).1).im| ≤ S.ε ^ (4 * h)) →
    Real.log 2 + 3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) +
      (3 / 2 : ℝ) * (Real.log 4 + Real.log (preparedFiberConstant hH B' hB' R' hR' hR'0)) ≤ η * S.ℓ →
    11 * h + 14 * η + 3 * ξ ≤ γ * α / 4 →
    2 * ϑ + 24 * ((x.toTest K).deficit γ β + 5 * err) / (γ * α) ≤ 1 / 4 →
    (3 / 4 : ℝ) ≤ x.eventMass (fun ω =>
      (F.preparedCodedMark (F.jointWinnerTag x W.win ω)).2.2 = false) := by
  dsimp only
  intro hq hbase hbefore hlocal hretcost hdepthdef hdom hclose haligncost hpointcost hsmallmass
  let J := F.CodedPreparedIndex nm ng Hbar ξ
  let prep := F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound
  let tag := fun j : J => (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1
  let db := fun j : J => ((F.preparedCodedMark j).2.1.1.val : ℝ) * ξ
  let da := fun j : J => ((F.preparedCodedMark j).2.1.2.val : ℝ) * ξ
  let far := fun j : J => (F.preparedCodedMark j).2.2
  let badA := fun j : J => da j < (S.HP - S.t) / 2 - bstar
  let badB := fun j : J => (S.HP - S.t) / 2 - bstar - α / 4 ≤ db j
  let bad := fun j : J => ¬ badA j ∧ ¬ badB j ∧ far j = true
  obtain ⟨N, p, A, hU, hd, hfl, hm, hdepth⟩ :=
    F.exists_prepared_assigned_earlier M G hHbar hξ coding predict h bound
      hS hB' hC hr hb hsmallFloor color hearlier hroot W hq hfloor
      hbase hbefore hlocal hretcost
  have Hdepth := W.current_depth_bad_mass_small hγ hγ1 hβ hG htransport hα hκ hκ3
    hh hrmin hϑ color hBₑ hsmallD ht hrtime hearly hcan hgap p A hU hfl
    (hd.trans hdepthdef) db da hm hdepth
  have hsub := F.prepared_retained_subset M (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound W
  have hne := Chain.nativeCand_nonempty W shift off hdom
  have hpoint (j : J) (hj : 0 < W.currentProb j) (hbad : bad j) :=
    F.prepared_far_obstruction M G hHbar hξ coding predict h bound hH hB' hS hR' hR'0 hn
      hh hη hηb hηbη hmargin hsmallF hγ.le hγ1
      (by linarith only [hγ, hβ] : 0 ≤ β) herr hθ ht hshape W j hj
      (by
        intro ω hω
        simpa only [Chain.nativeCand, W.localLaw_site] using
          hne j hj ω (by rwa [W.localLaw_probability] at hω))
      (hdom j hj) (hclose j hj)
      (le_of_lt (lt_of_not_ge hbad.2.1)) (le_of_not_gt hbad.1) hbad.2.2 haligncost
  have Hfar := W.current_alignment_bad_mass_le M tag hS K hsub hbase hbefore hlocal
    hγ hα hpointcost bad (fun j hj hb => by
      simpa only [add_assoc] using hpoint j hj hb)
  have Hmass := W.good_current_event_mass badA badB far Hdepth.1 Hdepth.2 Hfar
  have Hnear : x.eventMass (fun ω =>
      let j := F.jointWinnerTag x W.win ω
      ¬ badA j ∧ ¬ badB j ∧ far j = false) ≤
      x.eventMass (fun ω => (F.preparedCodedMark (F.jointWinnerTag x W.win ω)).2.2 = false) := by
    apply Finset.sum_le_sum
    intro ω _
    change (if ¬ badA (F.jointWinnerTag x W.win ω) ∧ ¬ badB (F.jointWinnerTag x W.win ω) ∧
        far (F.jointWinnerTag x W.win ω) = false then x.probability ω else 0) ≤ _
    split_ifs with hg hf
    · exact le_rfl
    · exact (hf hg.2.2).elim
    · exact x.nonneg ω
    · exact le_rfl
  have Hgood : (3 / 4 : ℝ) ≤
      1 - (ϑ + ϑ + 24 * ((x.toTest K).deficit γ β + 5 * err) / (γ * α)) := by
    linarith only [hsmallmass]
  exact (Hgood.trans Hmass).trans Hnear

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
