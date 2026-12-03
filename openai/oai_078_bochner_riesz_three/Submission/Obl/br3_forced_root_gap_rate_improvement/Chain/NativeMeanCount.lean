import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NativeSigma
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NormalizedSigma
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedMeanCount

/-!
# The mean count gain from the native before-credit data

`prepared_mean_count_gain` takes the before-credit bound and the incoming lower bound on the
literal Σ-candidate law as hypotheses.  Here both come from the native constructions: the line
transport data, its native coding and the before-credit bound from
`exists_native_sigma_before_credit_data_sys` (one precision `nativeSigmaPrecision` before every
system; offsets `0`), and the incoming lower bound either from the chain state's actual incoming
geometry (`native_sigma_incoming_lower`, positive credit) or from `I ≥ 0` (first step, credit `0`).
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open MeasureTheory
open scoped BigOperators
open scoped Submission.Lib.BR3SigmaCandidates
open scoped Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The mean count gain from the native before-credit data**, for any incoming lower bound
valid for every line transport data with the native coding on the Σ-candidate law. -/
theorem prepared_native_mean_count_of
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport) (hH : MovingCoherence)
    {B' : ClassBounds} (hB' : B'.Valid) {γ η R' : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η)
    (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    (hsmall : S.ε < min (nativeSigmaPrecision htransport B' hB' hγ hγ1 hη hR'0) 1)
    {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
    (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
    {ξ Hbar Cb u : ℝ} {nm ng : ℕ} {jout : Fin 16}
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
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}
    (hn : ∀ p, ‖predict p‖ = 1)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off)
      (F.physicalSourceFine Cb u jout predict) bound))
    {θ ηs ηbin K β err kin eI : ℝ}
    (hh : 0 ≤ h) (hηs : 0 ≤ ηs) (hηbin : 0 ≤ ηbin) (hηbinη : ηbin ≤ ηs / 2) (hηsh : ηs ≤ h)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ h) (hθη : θ ≤ η / 8) (ht : S.t - r = 2 * h)
    (hbu : bstar ≤ (S.HP - S.t) / 2 - h)
    (hshape : ∀ ω, 0 < x.probability ω →
      (D (x.label ω)).b ≤ bstar + ηbin ∧
      (S.HP - S.t) / 2 - ηs ≤ (D (x.label ω)).a)
    (hpop : ∀ j : F.CodedPreparedIndex nm ng Hbar ξ,
      Nonempty (Fin (winningSystem (F.localSystem j.1) (F.preparedPartition M
        (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off)
        (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).n))
    (hbase : (W.composition M (fun j => (F.preparedDecode
      (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1) K).IsBase γ B' (S.t - r) bstar err)
    (hbenchmark : (W.composition M (fun j => (F.preparedDecode
      (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1) K).Kstar bstar ≤
        K + β * r + 2 * err)
    (hdom : ∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      (winningSystem (F.localSystem j.1) (F.preparedPartition M
        (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off)
        (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).mass
          ((W.localLaw j hj).site ω) ≤ 4 *
        ‖(winningSystem (F.localSystem j.1) (F.preparedPartition M
          (F.codedAssignedMarks M G hHbar hξ coding predict h)
          (F.nativeSourceCoarse (2 * R' + 1) shift off)
          (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).pairing
          ((W.localLaw j hj).site ω)
          ((winningSystem (F.localSystem j.1) (F.preparedPartition M
            (F.codedAssignedMarks M G hHbar hξ coding predict h)
            (F.nativeSourceCoarse (2 * R' + 1) shift off)
            (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).superpos
            (nativeCand W R' θ shift off j ((W.localLaw j hj).site ω))
            (winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).co)‖ ^ 2)
    (hclose : ∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      |(apertureFrame (R.aperture j.1 ((W.localLaw j hj).label ω)) /
        coding.normals predict j.1
          (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.2.1
          (LocalStrip.query (winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2)
            (64 * ((2 * R' + 1) * (winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).ρt))
            (shift j.1) (off j.1) ((W.localLaw j hj).site ω)).1).im| ≤ S.ε ^ (4 * h))
    (hinc : ∀ data : ∀ j : F.CodedPreparedIndex nm ng Hbar ξ,
        PacketSystem.LineTransportData (winningSystem (F.localSystem j.1) (F.preparedPartition M
          (F.codedAssignedMarks M G hHbar hξ coding predict h)
          (F.nativeSourceCoarse (2 * R' + 1) shift off)
          (F.physicalSourceFine Cb u jout predict) bound j.1) j.2)
          (Σ j : F.CodedPreparedIndex nm ng Hbar ξ,
            Ω × Fin (winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).n),
      (∀ j, 0 < fiberMass (sigmaLaw W (nativeCand W R' θ shift off)) Sigma.fst j →
        (data j).NativeCoding (fun z => geometricSite S r bstar j.1 (x.site z.2.1))
          (sigmaAtom hpop j) ((S.HP - S.t) / 2 - h - bstar) (fun _ => 0) (fun _ => 0)) →
      (kin - eI) * S.ℓ ≤
        information (tableMeasure (sigmaLaw W (nativeCand W R' θ shift off)))
          (Cut.partitionAtom (fun j : F.CodedPreparedIndex nm ng Hbar ξ =>
            winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2) Sigma.fst (sigmaAtom hpop))
          (sigmaOld R) (Cut.partitionCell data Sigma.fst)) :
    let Ecoh := 3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) + ηs * S.ℓ +
      Real.log 13 +
      (3 / 2 : ℝ) * (Real.log 4 + Real.log (preparedCoherenceConstant hH B' hB' R' hR' hR'0))
    kin + (4 * β - 2 * γ) * h -
      (2 * (x.toTest K).deficit γ β + 6 * err + 2 * (Ecoh / S.ℓ) +
        2 * ξ + 2 * η + 2 * ηs + eI + Real.log 2 / S.ℓ) ≤
      ∑ j, W.currentProb j *
        ((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
          (Real.log 2 / S.ℓ) := by
  classical
  intro Ecoh
  have hdur : S.t - r ≤ 2 * h := le_of_eq ht
  have ht0 : 0 ≤ S.t - r := by linarith
  obtain ⟨qlaw, data, -, -, -, hdata, hbound⟩ :=
    (Classical.choose_spec (exists_native_sigma_before_credit_data_sys htransport B' hB'
      hγ hγ1 hη hR'0)).2 hS hsmall x (fun ω hω => (hshape ω hω).2) hh hbu hdur ht0 hηsh F
      (F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict)
        bound) R W hξ M (fun j => (F.preparedDecode
          (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1)
      (F.prepared_retained_subset M (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict)
        bound W)
      shift off hθ0 hθη hdom hpop (fun _ _ => 0) (fun _ _ => 0)
  have hne := nativeCand_nonempty W shift off hdom
  have hcode : ∀ j, 0 < W.currentProb j → (data j).NativeCoding
      (fun z => geometricSite S r bstar j.1 (x.site z.2.1))
      (sigmaAtom hpop j) ((S.HP - S.t) / 2 - h - bstar) (fun _ => 0) (fun _ => 0) := by
    intro j hj
    refine (hdata j ?_).1
    rw [sigmaLaw_tag_fiber W (nativeCand W R' θ shift off) hpop hne j]
    exact hj
  have hbefore := hbound
  rw [ht] at hbefore
  have hincoming := hinc data (fun j hj => (hdata j hj).1)
  exact F.prepared_mean_count_gain M G hHbar hξ coding predict h bound hH hB' hS hR' hR'0 hn W
    hh hηs hηbin hηbinη hγ.le hγ1.le hθ ht hshape hpop data (fun _ _ => 0) (fun _ _ => 0)
    hbase hbenchmark hcode hdom hclose hbefore hincoming


set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The mean count gain, first step (no incoming credit):** `I ≥ 0`. -/
theorem prepared_native_mean_count_initial
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport) (hH : MovingCoherence)
    {B' : ClassBounds} (hB' : B'.Valid) {γ η R' : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η)
    (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    (hsmall : S.ε < min (nativeSigmaPrecision htransport B' hB' hγ hγ1 hη hR'0) 1)
    {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
    (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
    {ξ Hbar Cb u : ℝ} {nm ng : ℕ} {jout : Fin 16}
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
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}
    (hn : ∀ p, ‖predict p‖ = 1)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off)
      (F.physicalSourceFine Cb u jout predict) bound))
    {θ ηs ηbin K β err : ℝ}
    (hh : 0 ≤ h) (hηs : 0 ≤ ηs) (hηbin : 0 ≤ ηbin) (hηbinη : ηbin ≤ ηs / 2) (hηsh : ηs ≤ h)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ h) (hθη : θ ≤ η / 8) (ht : S.t - r = 2 * h)
    (hbu : bstar ≤ (S.HP - S.t) / 2 - h)
    (hshape : ∀ ω, 0 < x.probability ω →
      (D (x.label ω)).b ≤ bstar + ηbin ∧
      (S.HP - S.t) / 2 - ηs ≤ (D (x.label ω)).a)
    (hpop : ∀ j : F.CodedPreparedIndex nm ng Hbar ξ,
      Nonempty (Fin (winningSystem (F.localSystem j.1) (F.preparedPartition M
        (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off)
        (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).n))
    (hbase : (W.composition M (fun j => (F.preparedDecode
      (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1) K).IsBase γ B' (S.t - r) bstar err)
    (hbenchmark : (W.composition M (fun j => (F.preparedDecode
      (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1) K).Kstar bstar ≤
        K + β * r + 2 * err)
    (hdom : ∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      (winningSystem (F.localSystem j.1) (F.preparedPartition M
        (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off)
        (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).mass
          ((W.localLaw j hj).site ω) ≤ 4 *
        ‖(winningSystem (F.localSystem j.1) (F.preparedPartition M
          (F.codedAssignedMarks M G hHbar hξ coding predict h)
          (F.nativeSourceCoarse (2 * R' + 1) shift off)
          (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).pairing
          ((W.localLaw j hj).site ω)
          ((winningSystem (F.localSystem j.1) (F.preparedPartition M
            (F.codedAssignedMarks M G hHbar hξ coding predict h)
            (F.nativeSourceCoarse (2 * R' + 1) shift off)
            (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).superpos
            (nativeCand W R' θ shift off j ((W.localLaw j hj).site ω))
            (winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).co)‖ ^ 2)
    (hclose : ∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      |(apertureFrame (R.aperture j.1 ((W.localLaw j hj).label ω)) /
        coding.normals predict j.1
          (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.2.1
          (LocalStrip.query (winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2)
            (64 * ((2 * R' + 1) * (winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).ρt))
            (shift j.1) (off j.1) ((W.localLaw j hj).site ω)).1).im| ≤ S.ε ^ (4 * h))
    :
    let Ecoh := 3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) + ηs * S.ℓ +
      Real.log 13 +
      (3 / 2 : ℝ) * (Real.log 4 + Real.log (preparedCoherenceConstant hH B' hB' R' hR' hR'0))
    0 + (4 * β - 2 * γ) * h -
      (2 * (x.toTest K).deficit γ β + 6 * err + 2 * (Ecoh / S.ℓ) +
        2 * ξ + 2 * η + 2 * ηs + 0 + Real.log 2 / S.ℓ) ≤
      ∑ j, W.currentProb j *
        ((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
          (Real.log 2 / S.ℓ) := by
  classical
  intro Ecoh
  refine prepared_native_mean_count_of htransport hH hB' hγ hγ1 hη hR' hR'0 hS hsmall F M G hHbar
    hξ coding predict h bound hn W hh hηs hηbin hηbinη hηsh hθ0 hθ hθη ht hbu hshape hpop hbase
    hbenchmark hdom hclose (kin := 0) (eI := 0) ?_
  intro data _
  have hp := tableMeasure_probability _ (sigmaLaw_nonneg W (nativeCand W R' θ shift off))
    (sigmaLaw_total W (nativeCand W R' θ shift off) (nativeCand_nonempty W shift off hdom))
  rw [sub_zero, zero_mul]
  exact information_nonneg _ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The mean count gain with positive incoming credit:** the chain state's actual incoming
geometry on the current law (`native_sigma_incoming_lower` on the same Σ-candidate law),
`eI = ηin + ηs + 2τ + κ + 12θ + ν`. -/
theorem prepared_native_mean_count
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport) (hH : MovingCoherence)
    {B' : ClassBounds} (hB' : B'.Valid) {γ η R' : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η)
    (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    (hsmall : S.ε < min (nativeSigmaPrecision htransport B' hB' hγ hγ1 hη hR'0) 1)
    {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
    (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
    {ξ Hbar Cb u : ℝ} {nm ng : ℕ} {jout : Fin 16}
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
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}
    (hn : ∀ p, ‖predict p‖ = 1)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off)
      (F.physicalSourceFine Cb u jout predict) bound))
    {θ ηs ηbin K β err : ℝ}
    (hh : 0 ≤ h) (hηs : 0 ≤ ηs) (hηbin : 0 ≤ ηbin) (hηbinη : ηbin ≤ ηs / 2) (hηsh : ηs ≤ h)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ h) (hθη : θ ≤ η / 8) (ht : S.t - r = 2 * h)
    (hbu : bstar ≤ (S.HP - S.t) / 2 - h)
    (hshape : ∀ ω, 0 < x.probability ω →
      (D (x.label ω)).b ≤ bstar + ηbin ∧
      (S.HP - S.t) / 2 - ηs ≤ (D (x.label ω)).a)
    (hpop : ∀ j : F.CodedPreparedIndex nm ng Hbar ξ,
      Nonempty (Fin (winningSystem (F.localSystem j.1) (F.preparedPartition M
        (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off)
        (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).n))
    (hbase : (W.composition M (fun j => (F.preparedDecode
      (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1) K).IsBase γ B' (S.t - r) bstar err)
    (hbenchmark : (W.composition M (fun j => (F.preparedDecode
      (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1) K).Kstar bstar ≤
        K + β * r + 2 * err)
    (hdom : ∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      (winningSystem (F.localSystem j.1) (F.preparedPartition M
        (F.codedAssignedMarks M G hHbar hξ coding predict h)
        (F.nativeSourceCoarse (2 * R' + 1) shift off)
        (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).mass
          ((W.localLaw j hj).site ω) ≤ 4 *
        ‖(winningSystem (F.localSystem j.1) (F.preparedPartition M
          (F.codedAssignedMarks M G hHbar hξ coding predict h)
          (F.nativeSourceCoarse (2 * R' + 1) shift off)
          (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).pairing
          ((W.localLaw j hj).site ω)
          ((winningSystem (F.localSystem j.1) (F.preparedPartition M
            (F.codedAssignedMarks M G hHbar hξ coding predict h)
            (F.nativeSourceCoarse (2 * R' + 1) shift off)
            (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).superpos
            (nativeCand W R' θ shift off j ((W.localLaw j hj).site ω))
            (winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).co)‖ ^ 2)
    (hclose : ∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      |(apertureFrame (R.aperture j.1 ((W.localLaw j hj).label ω)) /
        coding.normals predict j.1
          (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.2.1
          (LocalStrip.query (winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2)
            (64 * ((2 * R' + 1) * (winningSystem (F.localSystem j.1) (F.preparedPartition M
              (F.codedAssignedMarks M G hHbar hξ coding predict h)
              (F.nativeSourceCoarse (2 * R' + 1) shift off)
              (F.physicalSourceFine Cb u jout predict) bound j.1) j.2).ρt))
            (shift j.1) (off j.1) ((W.localLaw j hj).site ω)).1).im| ≤ S.ε ^ (4 * h))
    {K₀ : ℝ} (hK₀ : S.RootBoundedS γ K₀) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hq : 0 < Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
      (FiniteCut.CodedAssignedDepthMark Hbar ξ)))
    (j₀ : Fin 16) {Key : Type} [DecidableEq Key]
    (key : Ω → Key) (keyGeo : Key → ℝ × (Fin 4 → ℤ)) (frame : Key → ℂ) {kin ηin Cs : ℝ}
    (hCs : 1 ≤ Cs) {Ntag : ℕ} (hNtag : 0 < Ntag) (hframe : ∀ κ, ‖frame κ‖ = 1)
    (hgeo : ∀ ω, 0 < x.probability ω →
      keyGeo (key ω) = PacketSystem.bufferedKey S Cs S.t
        ((S.HP - S.t) / 2 - h) j₀ (S.c (x.site ω)) (S.W (x.site ω)) (S.Y (x.site ω)))
    (hangle : ∀ ω, 0 < x.probability ω →
      |(apertureFrame (D (x.label ω)) / frame (key ω)).im| ≤ Cs * S.ε ^ h)
    (htag : ∀ ω₀, ((Finset.univ.filter fun ω => 0 < x.probability ω ∧
      keyGeo (key ω) = keyGeo (key ω₀)).image key).card ≤ Ntag)
    (hpoint : ∀ ω, 0 < x.probability ω →
      fiberMass x.probability
          (fun v => (normalBin (frame (key v)) (S.ε ^ ((S.HP - S.t) / 2)) (S.W (x.site v)),
            key v))
          (normalBin (frame (key ω)) (S.ε ^ ((S.HP - S.t) / 2)) (S.W (x.site ω)), key ω) ≤
        S.ε ^ (kin - ηin) * fiberMass x.probability key (key ω))
    {τ κ ν : ℝ} (hNt : (Ntag : ℝ) ≤ S.ε ^ (-τ))
    (hqε : (Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
      (FiniteCut.CodedAssignedDepthMark Hbar ξ)) : ℝ) ≤ S.ε ^ (-κ))
    (hconst : incomingConst Cs (512 * (2 * R' + 1)) (256 * (2 * R' + 1)) ≤ ν * S.ℓ) :
    let Ecoh := 3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) + ηs * S.ℓ +
      Real.log 13 +
      (3 / 2 : ℝ) * (Real.log 4 + Real.log (preparedCoherenceConstant hH B' hB' R' hR' hR'0))
    kin + (4 * β - 2 * γ) * h -
      (2 * (x.toTest K).deficit γ β + 6 * err + 2 * (Ecoh / S.ℓ) +
        2 * ξ + 2 * η + 2 * ηs + (ηin + ηs + 2 * τ + κ + 12 * θ + ν) + Real.log 2 / S.ℓ) ≤
      ∑ j, W.currentProb j *
        ((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
          (Real.log 2 / S.ℓ) := by
  classical
  intro Ecoh
  refine prepared_native_mean_count_of htransport hH hB' hγ hγ1 hη hR' hR'0 hS hsmall F M G hHbar
    hξ coding predict h bound hn W hh hηs hηbin hηbinη hηsh hθ0 hθ hθη ht hbu hshape hpop hbase
    hbenchmark hdom hclose (kin := kin) (eI := ηin + ηs + 2 * τ + κ + 12 * θ + ν) ?_
  intro data hcode
  have hrt : r ≤ S.t := by linarith
  have hdur : S.t - r ≤ 2 * h := le_of_eq ht
  have H := native_sigma_incoming_lower (x.toTest_valid hS hK₀) x j₀ key keyGeo frame hCs hNtag
    hframe hgeo hangle htag hpoint (fun ω hω => (hshape ω hω).2) hr hrt hb hh hbu hdur F hq
    (F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict)
      bound) R W M (fun j => (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.1)
    (F.prepared_retained_subset M (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict)
      bound W)
    hR'0 hθ0 shift off hdom hpop data (fun _ _ => 0) (fun _ _ => 0) hcode hηs hNt hqε hconst
  rw [show Real.log (1 / (x.toTest K₀).system.ε) = S.ℓ from rfl] at H
  refine le_trans (le_of_eq ?_) H
  ring

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
