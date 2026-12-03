import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.PredictedAlignment
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentCandidateTruncation

/-!
# The two support guards of the prepared current classes

On the actual pre-winner winners `W` of the selected base bin, for every positive current class:
the native candidate truncation (`hdom`, factor 4, from `candidate_mass_bound`: all-row floor,
actual winner mass, family energy, nominal buffer, `q ≤ ε^-1`, the truncation scale
`ε^-θ ρ0 ≤ ρt` from `θ ≤ h` and local duration `2h`) and the predicted alignment (`hclose`, from
`prepared_predicted_alignment`).  These are the two sample guards of
`prepared_local_coherent_score` and of the far obstruction.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy γ ξ η : ℝ} {H : ℕ → ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- **Truncation and predicted alignment on every positive prepared current class.** -/
theorem prepared_truncation_alignment
    (L : PreparedBaseFamilies S B B' r floorPower C Q E Kenergy γ ξ η H)
    (n : PreparedBaseBin S η) (hS : S.InClass B) (hB' : B'.Valid) (hC : 0 ≤ C)
    (hK : 0 ≤ Kenergy) {R' θ h Cb Hbar : ℝ} (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R') (hθ : 0 < θ)
    (hθh : θ ≤ h) (hCb : 256 * (2 * R' + 1) ≤ Cb) (ht : S.t = r + 2 * h)
    (hsmall : S.ε < currentCandidatePrecision B' hB' (C * Kenergy) (mul_nonneg hC hK)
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
    (j : (L n).family.CodedPreparedIndex (preparedMassBinCount B' E ξ)
      (preparedCapBinCount B' Q ξ) Hbar ξ)
    (hj : 0 < W.currentProb j) :
    let t := (L n).family.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
    let T := winningSystem ((L n).family.localSystem j.1)
      ((L n).family.preparedPartition (L n).classes
        ((L n).family.codedAssignedMarks (L n).classes (L n).assigned hHbar hξ coding predict h)
        ((L n).family.nativeSourceCoarse (2 * R' + 1) shift off)
        ((L n).family.physicalSourceFine Cb ((S.HP - S.t) / 2) jout predict) bound j.1) j.2
    let p := W.localLaw j hj
    let normals := coding.normals predict j.1 t.1.2.1
    let width := 64 * ((2 * R' + 1) * T.ρt)
    let query := fun ω => LocalStrip.query T width (shift j.1) (off j.1) (p.site ω)
    let cand := LocalStrip.candidates T width (shift j.1) (off j.1)
      ((S.ε ^ (-θ) + 2 * R' + 1) * T.ρ0) (W.retained j)
    (∀ ω, 0 < p.probability ω →
      T.mass (p.site ω) ≤ 4 * ‖T.pairing (p.site ω) (T.superpos (cand (query ω)) T.co)‖ ^ 2) ∧
    (∀ ω, 0 < p.probability ω →
      |(apertureFrame (R.aperture j.1 (p.label ω)) / normals (query ω).1).im| ≤
        S.ε ^ (4 * h)) := by
  intro t T p normals width query cand
  have hh : 0 ≤ h := hθ.le.trans hθh
  have hlocal : 0 ≤ S.t - r := by linarith
  have hscale : ∀ geo, S.ε ^ (-θ) * ((L n).family.localSystem geo).ρ0 ≤
      ((L n).family.localSystem geo).ρt := fun geo =>
    PacketSystem.truncation_scale_le_rhot ((L n).family.valid geo)
      (show θ ≤ (S.t - r) / 2 by linarith)
  have hdom : ∀ ω, 0 < p.probability ω →
      T.mass (p.site ω) ≤ 4 * ‖T.pairing (p.site ω) (T.superpos (cand (query ω)) T.co)‖ ^ 2 :=
    fun ω hω => W.candidate_mass_bound hB' hC hK hθ hR' hR'0 hsmall hlocal shift off hscale hq
      hfloor hnominal j hj ω hω
  exact ⟨hdom, prepared_predicted_alignment L n hS hR'0 hθ.le hh hCb ht hHbar hξ coding predict
    bound W Mbuf hbuffer hpredict j hj hdom⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
