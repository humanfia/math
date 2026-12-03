import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedPhysicalPredictor
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentPrediction
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCodedDepths
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedSourceMenu
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.CandidateNonempty

/-!
# The physical-to-local predicted alignment on the prepared current classes

At the base bin `n` of the simultaneous prepared families `L`, with the one pre-winner physical
buffer `Mbuf` (every possible canonical point of a current site has the site's own output cell)
and the physical normal predictor `predict`, the local aperture frame of every positive current
sample is aligned with the coded normal of its native query, up to `ε^(4h)`:
the coded normal IS the predictor at the site's own buffered key (every actual candidate has that
key, `candidate_source_key_eq`; the shear code is constant on the retained class,
`prepared_coded_depths`; `normals_query_eq`), and the local aperture has the original frame
(`localLaw_apertureFrame`).  This is the alignment guard of `prepared_local_coherent_score` and
of the far obstruction.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy γ ξ η : ℝ} {H : ℕ → ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- **Predicted alignment of the prepared current classes.** -/
theorem prepared_predicted_alignment
    (L : PreparedBaseFamilies S B B' r floorPower C Q E Kenergy γ ξ η H)
    (n : PreparedBaseBin S η) (hS : S.InClass B)
    {R' θ h Cb Hbar : ℝ} (hR' : 0 ≤ R') (hθ : 0 ≤ θ) (hh : 0 ≤ h)
    (hCb : 256 * (2 * R' + 1) ≤ Cb) (ht : S.t = r + 2 * h) {jout : Fin 16}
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
      T.mass (p.site ω) ≤ 4 * ‖T.pairing (p.site ω) (T.superpos (cand (query ω)) T.co)‖ ^ 2) →
    ∀ ω, 0 < p.probability ω →
      |(apertureFrame (R.aperture j.1 (p.label ω)) / normals (query ω).1).im| ≤
        S.ε ^ (4 * h) := by
  intro t T p normals width query cand hdom ω hω
  -- the current sample and its local site
  obtain ⟨hjt, hpos⟩ := W.localLaw_support j hj ω hω
  have hgeo : geometricTag S r ((n.val : ℝ) * η) (x.site ω) = j.1 := congrArg Prod.fst hjt
  have hsite : p.site ω = geometricSite S r ((n.val : ℝ) * η) j.1 (x.site ω) := by
    show (W.localLaw j hj).site ω = _
    rw [W.localLaw_site]
  -- the candidates are nonempty
  have hne : (cand (query ω)).Nonempty :=
    ExtendedLaw.candidates_nonempty_of_mass_bound p query cand hdom ω hω
  -- every candidate has the site's own buffered key
  have hkey : ∀ i ∈ cand (query ω),
      (L n).family.physicalSourceKey Cb ((S.HP - S.t) / 2) jout j.1 i =
        PacketSystem.bufferedKey S Cb r ((S.HP - S.t) / 2) jout (S.c (x.site ω))
          (S.W (x.site ω)) (S.Y (x.site ω)) := by
    intro i hi
    have hw : width = 64 * (2 * R' + 1) * ((L n).family.localSystem j.1).ρt := by
      show (64 : ℝ) * ((2 * R' + 1) * ((L n).family.localSystem j.1).ρt) = _
      ring
    have hi' : i ∈ LocalStrip.candidates ((L n).family.localSystem j.1)
        (64 * (2 * R' + 1) * ((L n).family.localSystem j.1).ρt) (shift j.1) (off j.1)
        ((S.ε ^ (-θ) + 2 * R' + 1) * ((L n).family.localSystem j.1).ρ0) (W.retained j)
        (LocalStrip.query ((L n).family.localSystem j.1)
          (64 * (2 * R' + 1) * ((L n).family.localSystem j.1).ρt) (shift j.1) (off j.1)
          (geometricSite S r ((n.val : ℝ) * η) j.1 (x.site ω))) := by
      rw [← hsite, ← hw]
      exact hi
    exact L.candidate_source_key_eq hS hθ hR' hCb ht hh jout Mbuf (x.site ω) (hbuffer ω hpos)
      n j.1 hgeo (shift j.1) (off j.1) (W.retained j) i hi'
  -- the shear code is constant on the retained class
  have hcode : ∀ i ∈ W.retained j, coding.code j.1 i = t.1.2.1 := fun i hi =>
    ((L n).family.prepared_coded_depths (L n).classes (L n).assigned hHbar hξ coding predict h
      bound W j i hi).1
  have hnorm : normals (query ω).1 = predict (PacketSystem.bufferedKey S Cb r ((S.HP - S.t) / 2)
      jout (S.c (x.site ω)) (S.W (x.site ω)) (S.Y (x.site ω))) :=
    coding.normals_query_eq predict j.1 t.1.2.1 (W.retained j)
      ((S.ε ^ (-θ) + 2 * R' + 1) * T.ρ0) (p.site ω) _ hcode hne hkey
  have hframe : apertureFrame (R.aperture j.1 (p.label ω)) = apertureFrame (D (x.label ω)) :=
    W.localLaw_apertureFrame j hj ω
  rw [hnorm, hframe]
  exact hpredict ω hpos

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
