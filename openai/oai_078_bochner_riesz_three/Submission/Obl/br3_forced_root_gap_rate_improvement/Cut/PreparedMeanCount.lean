import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedSigmaCoherence
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentBenchmarkFormula
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentWeight
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.FullLawCancellation
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.SigmaTransportEntropy

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical
open scoped Submission.Lib.BR3SigmaCandidates
open scoped Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
open Submission.Lib.BR3PacketFinite.Information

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
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual whole benchmark, native coherent candidate law and
faithful transport on that SAME law force the mean numerical count gain. -/
theorem prepared_mean_count_gain (hH : MovingCoherence) (hB' : B'.Valid)
    (hS : S.InClass B) (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    (hn : ∀ p, ‖predict p‖ = 1)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off)
      (F.physicalSourceFine Cb u jout predict) bound))
    {θ ηs ηbin ηt K β err kin eI : ℝ}
    (hh : 0 ≤ h) (hηs : 0 ≤ ηs) (hηbin : 0 ≤ ηbin) (hηbinη : ηbin ≤ ηs / 2)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hθ : θ ≤ h) (ht : S.t - r = 2 * h)
    (hshape : ∀ ω, 0 < x.probability ω →
      (D (x.label ω)).b ≤ bstar + ηbin ∧
      (S.HP - S.t) / 2 - ηs ≤ (D (x.label ω)).a) :
    let J := F.CodedPreparedIndex nm ng Hbar ξ
    let prep := F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound
    let sys := fun j : J => winningSystem (F.localSystem j.1) (prep j.1) j.2
    let Z := Σ j : J, Ω × Fin (sys j).n
    let cand := Chain.nativeCand W R' θ shift off
    let t := fun j : J => F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
    let tag := fun j : J => (t j).1.1
    let g := fun j : J => ((tag j).2.val : ℝ) * ξ
    let aline := (S.HP - S.t) / 2 - h - bstar
    ∀ (hpop : ∀ j : J, Nonempty (Fin (sys j).n))
      (data : ∀ j : J, PacketSystem.LineTransportData (sys j) Z)
      (ov ox : J → ℤ → E2),
    let atom := Cut.partitionAtom sys Sigma.fst (Chain.sigmaAtom hpop)
    let mu := tableMeasure (Chain.sigmaLaw W cand)
    let info := information mu atom (Chain.sigmaOld R) (Cut.partitionCell data Sigma.fst)
    (W.composition M tag K).IsBase γ B' (S.t - r) bstar err →
    (W.composition M tag K).Kstar bstar ≤ K + β * r + 2 * err →
    (∀ j, 0 < W.currentProb j → (data j).NativeCoding
      (fun z => geometricSite S r bstar j.1 (x.site z.2.1))
      (Chain.sigmaAtom hpop j) aline (ov j) (ox j)) →
    (∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      (sys j).mass ((W.localLaw j hj).site ω) ≤ 4 *
        ‖(sys j).pairing ((W.localLaw j hj).site ω)
          ((sys j).superpos (cand j ((W.localLaw j hj).site ω)) (sys j).co)‖ ^ 2) →
    (∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      |(apertureFrame (R.aperture j.1 ((W.localLaw j hj).label ω)) /
        coding.normals predict j.1 (t j).1.2.1
          (LocalStrip.query (sys j) (64 * ((2 * R' + 1) * (sys j).ρt))
            (shift j.1) (off j.1) ((W.localLaw j hj).site ω)).1).im| ≤ S.ε ^ (4 * h)) →
    ((∑ z, Chain.sigmaLaw W cand z * apWeight γ 0 aline) +
      (conditional mu atom (fun z => (z.1, Chain.sigmaOld R z)) +
        2 * conditional mu (Cut.partitionClock data Sigma.fst) (fun z => (z.1, atom z)) + info) / S.ℓ ≤
        (∑ z, Chain.sigmaLaw W cand z * (g z.1 + 2 * ξ)) + γ * (2 * h) + 2 * ηt) →
    (kin - eI) * S.ℓ ≤ info →
    let Ecoh := 3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) + ηs * S.ℓ + Real.log 13 +
      (3 / 2 : ℝ) * (Real.log 4 + Real.log (preparedCoherenceConstant hH B' hB' R' hR' hR'0))
    kin + (4 * β - 2 * γ) * h -
      (2 * (x.toTest K).deficit γ β + 6 * err + 2 * (Ecoh / S.ℓ) +
        2 * ξ + 2 * ηt + 2 * ηs + eI + Real.log 2 / S.ℓ) ≤
      ∑ j, W.currentProb j * ((t j).2.2.val : ℝ) * (Real.log 2 / S.ℓ) := by
  dsimp only
  intro hpop data ov ox hbase hbenchmark hcode hdom hclose hbefore hincoming
  let J := F.CodedPreparedIndex nm ng Hbar ξ
  let prep := F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound
  let sys := fun j : J => winningSystem (F.localSystem j.1) (prep j.1) j.2
  let Z := Σ j : J, Ω × Fin (sys j).n
  let cand := Chain.nativeCand W R' θ shift off
  let t := fun j : J => F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
  let tag := fun j : J => (t j).1.1
  let g := fun j : J => ((tag j).2.val : ℝ) * ξ
  let pc := Chain.normalizedCandRow W cand hpop
  let ell := S.ℓ
  let HJ := entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win)
  let HT := ∑ j, W.currentProb j * entropy (tableMeasure (pc j)) Prod.snd
  let HN := ∑ j, W.currentProb j * Real.log (((M j.1).whole (tag j)).card : ℝ)
  let HM := ∑ j, W.currentProb j * Real.log ((M j.1).mass (tag j).1)
  let gm := ∑ j, W.currentProb j * g j
  let km := ∑ j, W.currentProb j * ((t j).2.2.val : ℝ) * (Real.log 2 / ell)
  let wd := ∑ j, W.currentProb j * (∑ ω, W.laws j ω *
    apWeight γ (R.aperture j.1 (R.label j.1 ω)).b (R.aperture j.1 (R.label j.1 ω)).a)
  let wl := (1 - γ) * ((S.HP - S.t) / 2 - h - bstar)
  let A := fun z : Z => (⟨z.1, z.2.2⟩ : Σ j : J, Fin (sys j).n)
  let mu := tableMeasure (Chain.sigmaLaw W cand)
  let HD := conditional mu A (fun z => (z.1, Chain.sigmaOld R z))
  let HC := conditional mu (Cut.partitionClock data Sigma.fst) A
  let I := information mu A (Chain.sigmaOld R) (Cut.partitionCell data Sigma.fst)
  let P := (x.toTest K).nscore γ
  let delta := (x.toTest K).deficit γ β
  let Ecoh := 3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) + ηs * ell + Real.log 13 +
    (3 / 2 : ℝ) * (Real.log 4 + Real.log (preparedCoherenceConstant hH B' hB' R' hR' hR'0))
  have hell : 0 < ell := PacketSystem.logPrecision_pos hS
  have hne := Chain.nativeCand_nonempty W shift off hdom
  have hsub := F.prepared_retained_subset M (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound W
  have hsource : HT ≤ HN := Chain.sigmaLaw_mean_source_entropy_le W cand hpop hne
    (fun j => (M j.1).whole (tag j)) (fun j O i hi => hsub j (Chain.nativeCand_subset W shift off j O hi))
  have hbenchmark' : HJ / ell + bstar + HN / ell + (3 / 2 : ℝ) * (HM / ell) + gm / 2 ≤
      K + β * r + 2 * err := by
    rw [W.composition_benchmark_formula M tag K] at hbenchmark
    convert hbenchmark using 1 <;> ring
  have hweight : wd - wl ≤ h + 2 * ηs :=
    W.current_weight_le_line hS hγ hγ1 hh hηs hηbin hηbinη hshape
  have hlocalShape (j : J) (hj : 0 < W.currentProb j) (ω : Ω)
      (hω : 0 < (W.localLaw j hj).probability ω) :
      ((sys j).HP - (sys j).t) / 2 - ηs ≤ (R.aperture j.1 ((W.localLaw j hj).label ω)).a := by
    have hp := (W.localLaw_support j hj ω hω).2
    have hd := (W.localLaw_shape j hj ω).2.1
    have hs := (hshape ω hp).2
    change ((F.localSystem j.1).HP - (S.t - r)) / 2 - ηs ≤ _
    rw [F.localSystem_HP hS]
    linarith only [hd, hs]
  have hcoh := F.prepared_sigma_coherent_score M G hHbar hξ coding predict h bound
    hH hB' hS hR' hR'0 hn W hh hηs hθ ht hpop data (fun _ => (S.HP - S.t) / 2 - h - bstar)
    ov ox hcode hdom hlocalShape hclose
  have hentropy := Chain.sigmaLaw_source_entropy W cand hpop hne
  rw [hentropy] at hcoh
  have hcredit : (∑ j, W.currentProb j * (((t j).2.2.val : ℝ) + 1) * Real.log 2) =
      ell * km + Real.log 2 := by
    dsimp only [km]
    simp only [add_mul, mul_add, mul_one, Finset.sum_add_distrib,
      ← Finset.sum_mul, Chain.currentProb_total W, one_mul]
    field_simp [hell.ne'] <;> ring
  have hcredit' : (∑ j, W.currentProb j * ((((t j).2.2.val : ℝ) + 1) * Real.log 2)) =
      ell * km + Real.log 2 := by
    convert hcredit using 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hcredit'] at hcoh
  let LS := ∑ j, W.currentProb j * (W.localTest M tag j).score γ
  have hraw : HJ + LS ≤ HJ + HT + (3 / 2 : ℝ) * HM +
      (1 / 2 : ℝ) * (ell * wd + HD + 2 * HC + (ell * km + Real.log 2) - h * ell) + Ecoh := by
    convert hcoh using 1 <;> (simp only [Ecoh, add_assoc] <;> rfl)
  have hsplit := hbase.2.2.2
  rw [W.composition_Hloc M tag K, W.composition_sum_local_nscore M tag K] at hsplit
  change P ≤ HJ / ell + bstar + LS / ell + err at hsplit
  have hdiv := div_le_div_of_nonneg_right hraw hell.le
  rw [add_div] at hdiv
  have hdivFormula :
      (HJ + HT + (3 / 2 : ℝ) * HM +
        (1 / 2 : ℝ) * (ell * wd + HD + 2 * HC + (ell * km + Real.log 2) - h * ell) + Ecoh) / ell =
      HJ / ell + HT / ell + (3 / 2 : ℝ) * (HM / ell) +
        (1 / 2 : ℝ) * (wd + (HD + 2 * HC) / ell + km + Real.log 2 / ell - h) + Ecoh / ell := by
    field_simp [hell.ne']
    ring
  rw [hdivFormula] at hdiv
  have hcoherent : P ≤ HJ / ell + bstar + HT / ell + (3 / 2 : ℝ) * (HM / ell) +
      (1 / 2 : ℝ) * (wd + (HD + 2 * HC) / ell + km + Real.log 2 / ell - h) +
        (err + Ecoh / ell) + 0 / 2 := by linarith only [hsplit, hdiv]
  have hbefore' := Chain.sigma_before_credit_means W cand hpop hne data g γ
    ((S.HP - S.t) / 2 - h - bstar) h ξ ηt hbefore
  rw [Chain.sigma_partitionAtom_eq (Ω := Ω) hpop] at hbefore' hincoming
  have hbefore'' : wl + (HD + 2 * HC + I) / ell ≤ gm + 2 * ξ + 2 * γ * h + 2 * ηt := by
    simpa only [apWeight, mul_zero, zero_add] using hbefore'
  have hincoming' : kin - eI ≤ I / ell := (le_div_iff₀ hell).mpr hincoming
  have hsaturated : K + β * (r + 2 * h) - delta ≤ P := by
    change K + β * (r + 2 * h) - (K + β * S.t - P) ≤ P
    have htime : r + 2 * h = S.t := by linarith only [ht]
    rw [htime]
    linarith
  have H := full_law_strip_cancellation hell hsource hbenchmark' hsaturated
    hcoherent hbefore'' hweight hincoming'
  convert H using 1 <;> ring

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
