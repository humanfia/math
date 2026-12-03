import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedLocalCoherence
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentBiasedScore
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.AssignedAlignment

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

noncomputable def preparedAlignmentPrecision (B : ClassBounds) (hB : B.Valid)
    {R h η : ℝ} (hR : 0 ≤ R) (hh : 0 < h) (hη : 0 < η) : ℝ :=
  Classical.choose (LocalStrip.exists_assigned_candidate_alignment_precision B hB
    (C := 64 * (2 * R + 1)) (Cp := 1) (by positivity) (by norm_num) hh hη)

theorem preparedAlignmentPrecision_pos (B : ClassBounds) (hB : B.Valid)
    {R h η : ℝ} (hR : 0 ≤ R) (hh : 0 < h) (hη : 0 < η) :
    0 < preparedAlignmentPrecision B hB hR hh hη :=
  (Classical.choose_spec (LocalStrip.exists_assigned_candidate_alignment_precision B hB
    (C := 64 * (2 * R + 1)) (Cp := 1) (by positivity) (by norm_num) hh hη)).1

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
/-- The native source-entropy and geometry argument for the actual
pre-winner coded classes. Its entropy, source counts, biased score and
aggregate query mass are all consequences of the concrete preparation. -/
theorem prepared_local_alignment (hH : MovingCoherence) (hB' : B'.Valid)
    (hS : S.InClass B) (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    (hn : ∀ p, ‖predict p‖ = 1) {η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hsmall : S.ε < min (preparedAlignmentPrecision B' hB' hR'0 hh hη) 1)
    (hγ : 0 ≤ γ) (hγ1 : γ < 1) {β err : ℝ} (hβ : 0 ≤ β) (herr : 0 ≤ err)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off)
      (F.physicalSourceFine Cb u jout predict) bound))
    (j : F.CodedPreparedIndex nm ng Hbar ξ) (hj : 0 < W.currentProb j)
    {θ e : ℝ} (hθ : θ ≤ h) (ht : S.t - r = 2 * h) :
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
    let δ := (W.localTest M tag j).rootBound + β * (S.t - r) -
      (W.localTest M tag j).nscore γ + err
    ∀ hne : ∀ ω, 0 < p.probability ω → (cand (query ω)).Nonempty,
    (∀ ω, 0 < p.probability ω → T.mass (p.site ω) ≤
      4 * ‖T.pairing (p.site ω) (T.superpos (cand (query ω)) T.co)‖ ^ 2) →
    (∀ ω, 0 < p.probability ω → e ≤ (R.aperture j.1 (p.label ω)).a) →
    (∀ ω, 0 < p.probability ω →
      apWeight γ (R.aperture j.1 (p.label ω)).b (R.aperture j.1 (p.label ω)).a ≤
        (1 - γ) * e + 2 * η) →
    (∀ ω, 0 < p.probability ω →
      |(apertureFrame (R.aperture j.1 (p.label ω)) / normals (query ω).1).im| ≤ S.ε ^ (4 * h)) →
    0 ≤ jb → jb ≤ e → jb ≤ T.HP / 2 →
    0 ≤ e - 2 * h - η → e - 2 * h - η ≤ T.HP / 2 →
    e ≤ la → la ≤ e + h + η → T.ρt ≤ S.ε ^ e →
    (F.preparedCodedMark j).2.2 = true →
    Real.log 2 + 3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) +
      (3 / 2 : ℝ) * (Real.log 4 + Real.log (preparedFiberConstant hH B' hB' R' hR' hR'0)) ≤ η * S.ℓ →
    2 * γ * (e - jb) ≤
      Real.log ((((M j.1).whole t.1.1).card : ℝ) / (W.retained j).card) / S.ℓ +
        3 * δ + 10 * h + 11 * η + 3 * ξ + (1 - γ) * (h + η) := by
  dsimp only
  intro hne hdom ha hweight hclose hjb hjbe hjbHP he heHP hela hla hscale hfar hcost
  let prep := F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound
  let T := winningSystem (F.localSystem j.1) (prep j.1) j.2
  let t := F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
  let tag := fun z : F.CodedPreparedIndex nm ng Hbar ξ =>
    (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) z).1.1
  let mark := F.codedAssignedMarks M G hHbar hξ coding predict h
  let normals := coding.normals predict j.1 t.1.2.1
  let p := W.localLaw j hj
  let δ := (W.localTest M tag j).rootBound + β * (S.t - r) -
    (W.localTest M tag j).nscore γ + err
  have hT : T.InClass B' := winningSystem_inClass (F.valid j.1) (prep j.1) j.2
  have htime : T.t = 2 * h := ht
  have heps : T.ε = S.ε := rfl
  have hell : T.ℓ = S.ℓ := rfl
  have hnormals : ∀ P, ‖normals P‖ = 1 := fun P => hn _
  have hsub := F.prepared_retained_subset M mark
    (F.nativeSourceCoarse (2 * R' + 1) shift off)
    (F.physicalSourceFine Cb u jout predict) bound W
  have halign := (Classical.choose_spec
    (LocalStrip.exists_assigned_candidate_alignment_precision B' hB'
      (C := 64 * (2 * R' + 1)) (Cp := 1) (by positivity) (by norm_num) hh hη)).2
  have hcounts := W.localTest_activeRootCap_le hS hγ hγ1.le hξ M tag hsub j
  have hsource := W.retained_source_ne_zero M tag hsub j
  have hdepth (i) (hi : i ∈ W.retained j) :=
    F.prepared_coded_depths M G hHbar hξ coding predict h bound W j i hi
  have hfar' (i) (hi : i ∈ W.retained j) :
      S.ε ^ h ≤ |((G j.1).normal i /
        normals (LocalStrip.atomCell T (64 * ((2 * R' + 1) * T.ρt))
          (shift j.1) (off j.1) i)).im| := by
    have hf := (hdepth i hi).2.2.2.mp hfar
    have hk := coding.key_of_code j.1 i t.1.2.1 (hdepth i hi).1
    rw [hk] at hf
    convert hf using 1
    congr 4
  have hlower := W.localLaw_biased_score_lower M tag hS hB' hβ (by rw [ht]; positivity)
    herr j hj
  have hagg := F.prepared_local_query_mass M G hHbar hξ coding predict h bound
    hH hB' hS hR' hR'0 hn W j hθ ht
  have H := halign T hT hsmall γ ((t.1.1.2.val : ℝ) * ξ + 2 * ξ) e
    (((F.preparedCodedMark j).2.1.1.val : ℝ) * ξ)
    (((F.preparedCodedMark j).2.1.2.val : ℝ) * ξ) δ ξ
    hγ1 hjb hjbe hjbHP he heHP hela hla htime hscale
    (fun U z w b a hb hba ha => hcounts b a hb hba ha U z w)
    (F.localSystem j.1).co (M j.1) (G j.1) t.1.1 rfl
    (shift j.1) (off j.1) (W.retained j)
    ((S.ε ^ (-θ) + 2 * R' + 1) * T.ρ0) normals hnormals (hsub j) hsource
    (fun i hi => ⟨(hdepth i hi).2.1, (hdepth i hi).2.2.1⟩)
    (fun i hi => by simpa only [heps, mul_assoc] using hfar' i hi)
    (R.aperture j.1) p
  simp only [mul_assoc (64 : ℝ) (2 * R' + 1) T.ρt] at H
  have H' := H hne ha hweight
    (fun ω hω => by rw [heps, one_mul]; exact hclose ω hω)
    (fun O => ‖T.pairing O (T.superpos
      (LocalStrip.candidates T (64 * ((2 * R' + 1) * T.ρt)) (shift j.1) (off j.1)
        ((S.ε ^ (-θ) + 2 * R' + 1) * T.ρ0) (W.retained j)
        (LocalStrip.query T (64 * ((2 * R' + 1) * T.ρt)) (shift j.1) (off j.1) O)) T.co)‖ ^ 2)
    (fun O => sq_nonneg _) 4 (preparedFiberConstant hH B' hB' R' hR' hR'0)
    ((M j.1).mass t.1.1.1) (by norm_num)
    (lt_of_lt_of_le zero_lt_one (preparedFiberConstant_one_le hH B' hB' R' hR' hR'0))
    ((M j.1).mass_pos t.1.1.1) hdom hagg
    (LocalStrip.radiusCount S.ε θ R') (LocalStrip.radiusCount_query_bound hT θ R') hcost hlower
  exact H'

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
