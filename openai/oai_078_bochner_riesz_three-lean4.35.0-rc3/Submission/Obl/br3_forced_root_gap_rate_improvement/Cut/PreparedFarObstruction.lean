import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedLocalAlignment
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentAlignmentScales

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

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every depth-good far class, the actual native entropy alignment
argument gives the fixed-aspect four-deficit obstruction. -/
theorem prepared_far_obstruction (hH : MovingCoherence) (hB' : B'.Valid)
    (hS : S.InClass B) (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    (hn : ∀ p, ‖predict p‖ = 1) {α η ηb θ : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hηb : 0 ≤ ηb) (hηbη : ηb ≤ η / 2)
    (hmargin : 2 * h + 2 * η ≤ α / 4)
    (hsmall : S.ε < min (preparedAlignmentPrecision B' hB' hR'0 hh hη) 1)
    (hγ : 0 ≤ γ) (hγ1 : γ < 1) {β err : ℝ} (hβ : 0 ≤ β) (herr : 0 ≤ err)
    (hθ : θ ≤ h) (ht : S.t - r = 2 * h)
    (hshape : ∀ ω, 0 < x.probability ω →
      (D (x.label ω)).b ≤ bstar + ηb ∧
      (S.HP - S.t) / 2 - η ≤ (D (x.label ω)).a ∧
      α / 4 ≤ (D (x.label ω)).a - (D (x.label ω)).b)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off)
      (F.physicalSourceFine Cb u jout predict) bound))
    (j : F.CodedPreparedIndex nm ng Hbar ξ) (hj : 0 < W.currentProb j) :
    let t := F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
    let T := winningSystem (F.localSystem j.1)
      (F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off)
        (F.physicalSourceFine Cb u jout predict) bound j.1) j.2
    let tag := fun z : F.CodedPreparedIndex nm ng Hbar ξ =>
      (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) z).1.1
    let p := W.localLaw j hj
    let normals := coding.normals predict j.1 t.1.2.1
    let width := 64 * ((2 * R' + 1) * T.ρt)
    let query := fun ω => LocalStrip.query T width (shift j.1) (off j.1) (p.site ω)
    let cand := LocalStrip.candidates T width (shift j.1) (off j.1)
      ((S.ε ^ (-θ) + 2 * R' + 1) * T.ρ0) (W.retained j)
    let jb := ((F.preparedCodedMark j).2.1.1.val : ℝ) * ξ
    let la := ((F.preparedCodedMark j).2.1.2.val : ℝ) * ξ
    ∀ hne : ∀ ω, 0 < p.probability ω → (cand (query ω)).Nonempty,
    (∀ ω, 0 < p.probability ω → T.mass (p.site ω) ≤
      4 * ‖T.pairing (p.site ω) (T.superpos (cand (query ω)) T.co)‖ ^ 2) →
    (∀ ω, 0 < p.probability ω →
      |(apertureFrame (R.aperture j.1 (p.label ω)) / normals (query ω).1).im| ≤ S.ε ^ (4 * h)) →
    jb ≤ (S.HP - S.t) / 2 - bstar - α / 4 →
    (S.HP - S.t) / 2 - bstar ≤ la → (F.preparedCodedMark j).2.2 = true →
    Real.log 2 + 3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) +
      (3 / 2 : ℝ) * (Real.log 4 + Real.log (preparedFiberConstant hH B' hB' R' hR' hR'0)) ≤ η * S.ℓ →
    γ * α / 2 ≤
      Real.log ((((M j.1).whole t.1.1).card : ℝ) / (W.retained j).card) / S.ℓ +
        3 * ((W.localTest M tag j).rootBound + β * (S.t - r) -
          (W.localTest M tag j).nscore γ + err) + 11 * h + 14 * η + 3 * ξ := by
  dsimp only
  intro hne hdom hclose hjb hla hfar hcost
  let jb := ((F.preparedCodedMark j).2.1.1.val : ℝ) * ξ
  let la := ((F.preparedCodedMark j).2.1.2.val : ℝ) * ξ
  let uloc := (S.HP - S.t) / 2 - bstar
  have hscales := W.localLaw_alignment_scales hS hh.le hη.le hmargin ht
    (fun ω hω => (hshape ω hω).2.2) j hj
  obtain ⟨i, hi⟩ := W.retained_nonempty j hj
  have hd := F.prepared_coded_depths M G hHbar hξ coding predict h bound W j i hi
  have hGshape := (G j.1).shape ((G j.1).assignment i)
  rw [hd.2.1, hd.2.2.1] at hGshape
  have hηα : η ≤ α / 4 := by linarith only [hmargin, hh, hη]
  have hguards : 0 ≤ jb ∧ jb ≤ uloc - η ∧ jb ≤ (F.localSystem j.1).HP / 2 ∧
      0 ≤ uloc - η - 2 * h - η ∧ uloc - η - 2 * h - η ≤ (F.localSystem j.1).HP / 2 ∧
      uloc - η ≤ la ∧ la ≤ uloc - η + h + η := by
    dsimp only [jb, la, uloc] at *
    refine ⟨hGshape.1, ?_, hGshape.2.1.trans hGshape.2.2, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hjb, hla, hηα, hη, hscales.1, hscales.2.1,
        hscales.2.2.2, hGshape.2.2]
  have hboundary := W.localLaw_boundary_shape hS hγ hγ1.le hη.le hηb hηbη
    (fun ω hω => ⟨(hshape ω hω).1, (hshape ω hω).2.1⟩) j hj
  have H := F.prepared_local_alignment M G hHbar hξ coding predict h bound
    hH hB' hS hR' hR'0 hn hh hη hsmall hγ hγ1 hβ herr W j hj hθ ht
    (e := uloc - η) hne hdom (fun ω hω => (hboundary ω hω).1)
    (fun ω hω => (hboundary ω hω).2) hclose
    hguards.1 hguards.2.1 hguards.2.2.1 hguards.2.2.2.1 hguards.2.2.2.2.1
    hguards.2.2.2.2.2.1 hguards.2.2.2.2.2.2 hscales.2.2.1 hfar hcost
  have hgap : α / 4 - η ≤ (uloc - η) - jb := by
    dsimp only [uloc, jb]
    linarith only [hjb]
  exact CurrentWinnerData.alignment_obstruction hγ hγ1.le hh.le hη.le hgap H

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
