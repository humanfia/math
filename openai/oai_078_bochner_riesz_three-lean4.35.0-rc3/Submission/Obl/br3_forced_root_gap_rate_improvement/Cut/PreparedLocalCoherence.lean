import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCodedDepths
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentSourceBounds
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.CoherentScore
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.RadiusCost

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

noncomputable def preparedCoherenceConstant (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R' : ℝ) (hR' : B.R ≤ R') (hR'0 : 0 ≤ R') : ℝ :=
  Classical.choose (LocalStrip.exists_coherent_strip_score_bound hH B hB R' hR' hR'0)

theorem preparedCoherenceConstant_one_le (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R' : ℝ) (hR' : B.R ≤ R') (hR'0 : 0 ≤ R') :
    1 ≤ preparedCoherenceConstant hH B hB R' hR' hR'0 :=
  (Classical.choose_spec (LocalStrip.exists_coherent_strip_score_bound hH B hB R' hR' hR'0)).1

noncomputable def preparedFiberConstant (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R' : ℝ) (hR' : B.R ≤ R') (hR'0 : 0 ≤ R') : ℝ :=
  Classical.choose (LocalStrip.exists_local_strip_fiber_bounds hH B hB R' hR' hR'0)

theorem preparedFiberConstant_one_le (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R' : ℝ) (hR' : B.R ≤ R') (hR'0 : 0 ≤ R') :
    1 ≤ preparedFiberConstant hH B hB R' hR' hR'0 :=
  (Classical.choose_spec (LocalStrip.exists_local_strip_fiber_bounds hH B hB R' hR' hR'0)).1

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

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native coherent strip estimate on the actual prepared current
class, using the globally prepared physical bins and original marked
whole class. The only sample inputs are the actual candidate domination
and current aperture shape/alignment; all coherent entropy costs are
derived by the native strip theorem. -/
theorem prepared_local_coherent_score (hH : MovingCoherence) (hB' : B'.Valid)
    (hS : S.InClass B) (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    (hn : ∀ p, ‖predict p‖ = 1)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off)
      (F.physicalSourceFine Cb u jout predict) bound))
    (j : F.CodedPreparedIndex nm ng Hbar ξ) (hj : 0 < W.currentProb j)
    {θ ηs : ℝ} (hh : 0 ≤ h) (hηs : 0 ≤ ηs) (hθ : θ ≤ h) (ht : S.t - r = 2 * h) :
    let t := F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
    let T := winningSystem (F.localSystem j.1)
      (F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off)
        (F.physicalSourceFine Cb u jout predict) bound j.1) j.2
    let p := W.localLaw j hj
    let normals := coding.normals predict j.1 t.1.2.1
    let width := 64 * ((2 * R' + 1) * T.ρt)
    let query := fun ω => LocalStrip.query T width (shift j.1) (off j.1) (p.site ω)
    let cand := LocalStrip.candidates T width (shift j.1) (off j.1)
      ((S.ε ^ (-θ) + 2 * R' + 1) * T.ρ0) (W.retained j)
    let Times := finiteMenu (fun O : Fin T.m => T.box (T.c O))
    let n := LocalStrip.radiusCount S.ε θ R'
    ∀ hne : ∀ ω, 0 < p.probability ω → (cand (query ω)).Nonempty,
    (∀ ω, 0 < p.probability ω →
      T.mass (p.site ω) ≤ 4 * ‖T.pairing (p.site ω) (T.superpos (cand (query ω)) T.co)‖ ^ 2) →
    (∀ ω, 0 < p.probability ω → (T.HP - T.t) / 2 - ηs ≤ (R.aperture j.1 (p.label ω)).a) →
    (∀ ω, 0 < p.probability ω →
      |(apertureFrame (R.aperture j.1 (p.label ω)) / normals (query ω).1).im| ≤ S.ε ^ (4 * h)) →
    let pc := p.candidateExtension query cand hne
    p.score γ ≤ entropy (tableMeasure pc.probability) Prod.snd +
      (3 / 2 : ℝ) * Real.log ((M j.1).mass t.1.1.1) +
      (1 / 2 : ℝ) * (S.ℓ * (∑ ω, p.probability ω *
        apWeight γ (R.aperture j.1 (p.label ω)).b (R.aperture j.1 (p.label ω)).a) +
        conditional (tableMeasure pc.probability) Prod.snd (fun z => p.label z.1) +
        2 * conditional (tableMeasure pc.probability) (fun z => Times.index (p.site z.1)) Prod.snd +
        (((t.2.2.val : ℝ) + 1) * Real.log 2 - h * S.ℓ)) +
      3 * Real.log (2 * n + 1 : ℕ) + ηs * S.ℓ + Real.log 13 +
      (3 / 2 : ℝ) * (Real.log 4 + Real.log (preparedCoherenceConstant hH B' hB' R' hR' hR'0)) := by
  dsimp only
  intro hne hdom hshape hclose
  let prep := F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound
  let T := winningSystem (F.localSystem j.1) (prep j.1) j.2
  let t := F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
  let mark := F.codedAssignedMarks M G hHbar hξ coding predict h
  let whole := (M j.1).markedWhole (mark j.1) t.1
  let p := W.localLaw j hj
  let normals := coding.normals predict j.1 t.1.2.1
  let offset := coding.fineOrigin predict hn j.1 t.1.2.1
  have hnormals : ∀ P, ‖normals P‖ = 1 := fun P => hn _
  have hT : T.InClass B' := winningSystem_inClass (F.valid j.1) (prep j.1) j.2
  have htime : T.t = 2 * h := ht
  have heps : T.ε = S.ε := rfl
  have hell : T.ℓ = S.ℓ := rfl
  have hscale : S.ε ^ (-θ) * T.ρ0 ≤ T.ρt :=
    PacketSystem.truncation_scale_le_rhot hT (by rw [htime]; linarith only [hθ])
  have hret := F.prepared_coded_retained_eq_native M G hHbar hξ coding predict h bound hS hn W j
  have hsub := F.prepared_retained_subset M mark
    (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound W
  let tag := fun z : F.CodedPreparedIndex nm ng Hbar ξ =>
    (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) z).1.1
  have hco : ∀ i ∈ whole, ‖T.co i‖ ^ 2 ≤ (M j.1).mass t.1.1.1 :=
    fun i _ => W.local_coefficient_bound M tag hsub j i
  have Hscore := (Classical.choose_spec
    (LocalStrip.exists_coherent_strip_score_bound hH B' hB' R' hR' hR'0)).2
  have hs := Hscore T hT normals hnormals offset (fun _ _ => 0) (shift j.1) (off j.1)
    whole t.2.1.val t.2.2.val (S.ε ^ (-θ)) ((M j.1).mass t.1.1.1)
    ((M j.1).mass_pos t.1.1.1) hscale hco (k := R.labels j.1) (Ω := Ω)
  dsimp only at hs
  have hret' : W.retained j =
      Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass 2 whole
        (LocalStrip.atomCell T (64 * ((2 * R' + 1) * T.ρt)) (shift j.1) (off j.1))
        (LocalStrip.fineBin T
          (LocalStrip.atomCell T (64 * ((2 * R' + 1) * T.ρt)) (shift j.1) (off j.1))
          (fun P => complexRealFrame (normals P) (hnormals P)) offset)
        t.2.1.val t.2.2.val := hret
  simp only [← hret'] at hs
  have hh' := hs (R.aperture j.1) p hne (Cm := 4) (γ := γ) (h := h) (η := ηs) (Cp := 1)
    (by norm_num) hh hηs (by norm_num) htime hdom hshape
    (by
      intro ω hω
      rw [heps, one_mul]
      exact hclose ω hω)
    (LocalStrip.radiusCount S.ε θ R') (LocalStrip.radiusCount_query_bound hT θ R')
  rw [hell] at hh'
  simpa only [preparedCoherenceConstant, show (9 + 4 * (1 : ℝ)) = 13 by norm_num,
    add_sub_assoc] using hh'

set_option backward.isDefEq.respectTransparency false in
/-- The aggregate candidate-query mass bound on the actual masked
prepared class, derived from native moving coherence on its whole marked
population. This is the mass input to biased source entropy. -/
theorem prepared_local_query_mass (hH : MovingCoherence) (hB' : B'.Valid)
    (hS : S.InClass B) (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    (hn : ∀ p, ‖predict p‖ = 1)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off)
      (F.physicalSourceFine Cb u jout predict) bound))
    (j : F.CodedPreparedIndex nm ng Hbar ξ)
    {θ : ℝ} (hθ : θ ≤ h) (ht : S.t - r = 2 * h) :
    let t := F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
    let T := winningSystem (F.localSystem j.1)
      (F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off)
        (F.physicalSourceFine Cb u jout predict) bound j.1) j.2
    let width := 64 * ((2 * R' + 1) * T.ρt)
    let cand := LocalStrip.candidates T width (shift j.1) (off j.1)
      ((S.ε ^ (-θ) + 2 * R' + 1) * T.ρ0) (W.retained j)
    ∀ q, (∑ O ∈ Finset.univ.filter (fun O => LocalStrip.query T width (shift j.1) (off j.1) O = q),
      ‖T.pairing O (T.superpos (cand (LocalStrip.query T width (shift j.1) (off j.1) O)) T.co)‖ ^ 2) ≤
        preparedFiberConstant hH B' hB' R' hR' hR'0 * ((cand q).card : ℝ) *
          (M j.1).mass t.1.1.1 := by
  let prep := F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound
  let T := winningSystem (F.localSystem j.1) (prep j.1) j.2
  let t := F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
  let mark := F.codedAssignedMarks M G hHbar hξ coding predict h
  let whole := (M j.1).markedWhole (mark j.1) t.1
  have hT : T.InClass B' := winningSystem_inClass (F.valid j.1) (prep j.1) j.2
  have htime : T.t = 2 * h := ht
  have hscale : S.ε ^ (-θ) * T.ρ0 ≤ T.ρt :=
    PacketSystem.truncation_scale_le_rhot hT (by rw [htime]; linarith only [hθ])
  have hret := F.prepared_coded_retained_eq_native M G hHbar hξ coding predict h bound hS hn W j
  have hsub := F.prepared_retained_subset M mark
    (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound W
  let tag := fun z : F.CodedPreparedIndex nm ng Hbar ξ =>
    (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) z).1.1
  have hco : ∀ i ∈ whole, ‖T.co i‖ ^ 2 ≤ (M j.1).mass t.1.1.1 :=
    fun i _ => W.local_coefficient_bound M tag hsub j i
  have Hmass := (Classical.choose_spec
    (LocalStrip.exists_local_strip_fiber_bounds hH B' hB' R' hR' hR'0)).2
  have hs := Hmass T hT (coding.frames predict hn j.1 t.1.2.1)
    (coding.fineOrigin predict hn j.1 t.1.2.1) (fun _ _ => 0) (shift j.1) (off j.1)
    whole t.2.1.val t.2.2.val (S.ε ^ (-θ)) ((M j.1).mass t.1.1.1)
    ((M j.1).mass_pos t.1.1.1).le hscale hco
  dsimp only at hs
  have hret' : W.retained j =
      Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass 2 whole
        (LocalStrip.atomCell T (64 * ((2 * R' + 1) * T.ρt)) (shift j.1) (off j.1))
        (LocalStrip.fineBin T
          (LocalStrip.atomCell T (64 * ((2 * R' + 1) * T.ρt)) (shift j.1) (off j.1))
          (coding.frames predict hn j.1 t.1.2.1) (coding.fineOrigin predict hn j.1 t.1.2.1))
        t.2.1.val t.2.2.val := hret
  simp only [← hret'] at hs
  exact hs.1

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
