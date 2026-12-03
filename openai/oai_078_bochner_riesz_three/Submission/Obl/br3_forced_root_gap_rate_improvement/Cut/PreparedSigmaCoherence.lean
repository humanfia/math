import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedLocalCoherence
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.VaryingCoherentAverage
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NativeSigma
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NativeCandidateRow
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NormalizedSigma
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.DataComp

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

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Average the actual native coherent strip estimates on the SAME
sigma candidate law used by the faithful before-credit factory. The
covered aperture and variable clock alphabets are recoded exactly. -/
theorem prepared_sigma_coherent_score (hH : MovingCoherence) (hB' : B'.Valid)
    (hS : S.InClass B) (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    (hn : ∀ p, ‖predict p‖ = 1)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off)
      (F.physicalSourceFine Cb u jout predict) bound))
    {θ ηs : ℝ} (hh : 0 ≤ h) (hηs : 0 ≤ ηs) (hθ : θ ≤ h) (ht : S.t - r = 2 * h) :
    let J := F.CodedPreparedIndex nm ng Hbar ξ
    let prep := F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound
    let sys := fun j : J => winningSystem (F.localSystem j.1) (prep j.1) j.2
    let Z := Σ j : J, Ω × Fin (sys j).n
    let cand := Chain.nativeCand W R' θ shift off
    let t := fun j : J => F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
    let tag := fun j : J => (t j).1.1
    ∀ (hpop : ∀ j : J, Nonempty (Fin (sys j).n))
      (data : ∀ j : J, PacketSystem.LineTransportData (sys j) Z)
      (a : J → ℝ) (ov ox : J → ℤ → E2),
    (∀ j, 0 < W.currentProb j → (data j).NativeCoding
      (fun z => geometricSite S r bstar j.1 (x.site z.2.1))
      (Chain.sigmaAtom hpop j) (a j) (ov j) (ox j)) →
    (∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      (sys j).mass ((W.localLaw j hj).site ω) ≤ 4 *
        ‖(sys j).pairing ((W.localLaw j hj).site ω)
          ((sys j).superpos (cand j ((W.localLaw j hj).site ω)) (sys j).co)‖ ^ 2) →
    (∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      ((sys j).HP - (sys j).t) / 2 - ηs ≤
        (R.aperture j.1 ((W.localLaw j hj).label ω)).a) →
    (∀ j hj ω, 0 < (W.localLaw j hj).probability ω →
      |(apertureFrame (R.aperture j.1 ((W.localLaw j hj).label ω)) /
        coding.normals predict j.1 (t j).1.2.1
          (LocalStrip.query (sys j) (64 * ((2 * R' + 1) * (sys j).ρt))
            (shift j.1) (off j.1) ((W.localLaw j hj).site ω)).1).im| ≤ S.ε ^ (4 * h)) →
    entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
      (∑ j, W.currentProb j * (W.localTest M tag j).score γ) ≤
      entropy (tableMeasure (Chain.sigmaLaw W cand))
        (fun z : Z => (⟨z.1, z.2.2⟩ : Σ j : J, Fin (sys j).n)) +
      (3 / 2 : ℝ) * (∑ j, W.currentProb j * Real.log ((M j.1).mass (tag j).1)) +
      (1 / 2 : ℝ) *
        (S.ℓ * (∑ j, W.currentProb j * (∑ ω, W.laws j ω *
          apWeight γ (R.aperture j.1 (R.label j.1 ω)).b (R.aperture j.1 (R.label j.1 ω)).a)) +
        conditional (tableMeasure (Chain.sigmaLaw W cand))
          (fun z : Z => (⟨z.1, z.2.2⟩ : Σ j : J, Fin (sys j).n))
          (fun z => (z.1, Chain.sigmaOld R z)) +
        2 * conditional (tableMeasure (Chain.sigmaLaw W cand)) (Cut.partitionClock data Sigma.fst)
          (fun z : Z => (⟨z.1, z.2.2⟩ : Σ j : J, Fin (sys j).n)) +
        (∑ j, W.currentProb j * (((((t j).2.2.val : ℝ)) + 1) * Real.log 2)) - h * S.ℓ) +
      3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) + ηs * S.ℓ + Real.log 13 +
      (3 / 2 : ℝ) * (Real.log 4 + Real.log (preparedCoherenceConstant hH B' hB' R' hR' hR'0)) := by
  dsimp only
  intro hpop data a ov ox hcode hdom hshape hclose
  let J := F.CodedPreparedIndex nm ng Hbar ξ
  let prep := F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse (2 * R' + 1) shift off) (F.physicalSourceFine Cb u jout predict) bound
  let sys := fun j : J => winningSystem (F.localSystem j.1) (prep j.1) j.2
  let Z := Σ j : J, Ω × Fin (sys j).n
  let cand := Chain.nativeCand W R' θ shift off
  let t := fun j : J => F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
  let tag := fun j : J => (t j).1.1
  let pc := Chain.normalizedCandRow W cand hpop
  let oldD := fun j : J => fun ω => R.equivalence j.1 (R.label j.1 ω)
  let clock := fun j : J => fun z : Ω × Fin (sys j).n => (data j).oldClock ⟨j, z⟩
  let weight := fun j : J => ∑ ω, W.laws j ω *
    apWeight γ (R.aperture j.1 (R.label j.1 ω)).b (R.aperture j.1 (R.label j.1 ω)).a
  let error := 3 * Real.log (2 * LocalStrip.radiusCount S.ε θ R' + 1 : ℕ) + ηs * S.ℓ +
    Real.log 13 + (3 / 2 : ℝ) *
      (Real.log 4 + Real.log (preparedCoherenceConstant hH B' hB' R' hR' hR'0))
  have hne := Chain.nativeCand_nonempty W shift off hdom
  have hlocal (j : J) (hj : 0 < W.currentProb j) :
      (W.localTest M tag j).score γ ≤ entropy (tableMeasure (pc j)) Prod.snd +
        (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) + (1 / 2 : ℝ) *
          (S.ℓ * weight j + conditional (tableMeasure (pc j)) Prod.snd (fun z => oldD j z.1) +
            2 * conditional (tableMeasure (pc j)) (clock j) Prod.snd +
            (((t j).2.2.val : ℝ) + 1) * Real.log 2 - h * S.ℓ) + error := by
    let p := W.localLaw j hj
    let width := 64 * ((2 * R' + 1) * (sys j).ρt)
    let query := fun ω => LocalStrip.query (sys j) width (shift j.1) (off j.1) (p.site ω)
    let candidates := LocalStrip.candidates (sys j) width (shift j.1) (off j.1)
      ((S.ε ^ (-θ) + 2 * R' + 1) * (sys j).ρ0) (W.retained j)
    have hnej : ∀ ω, 0 < p.probability ω → (candidates (query ω)).Nonempty :=
      ExtendedLaw.candidates_nonempty_of_mass_bound p query candidates (hdom j hj)
    have HD := conditional_comp_injective (tableMeasure (pc j))
      (Measurable.of_discrete : Measurable (Prod.snd : Ω × Fin (sys j).n → Fin (sys j).n))
      (Measurable.of_discrete : Measurable (fun z : Ω × Fin (sys j).n => p.label z.1))
      (R.equivalence j.1) (R.equivalence j.1).injective
    have hD : conditional (tableMeasure (pc j)) Prod.snd (fun z => oldD j z.1) =
        conditional (tableMeasure (pc j)) Prod.snd (fun z => p.label z.1) := by
      have he : (fun z : Ω × Fin (sys j).n => oldD j z.1) =
          (R.equivalence j.1) ∘ (fun z : Ω × Fin (sys j).n => p.label z.1) := by
        funext z
        change R.equivalence j.1 (R.label j.1 z.1) = R.equivalence j.1 ((W.localLaw j hj).label z.1)
        rw [W.localLaw_label j hj]
      rw [he]
      exact HD
    let times := finiteMenu (fun O : Fin (sys j).m => (sys j).box ((sys j).c O))
    have HC := (data j).comp_clock_conditional_eq_menu (fun z : Ω × Fin (sys j).n => (⟨j, z⟩ : Z))
      (pc j) (fun z => geometricSite S r bstar j.1 (x.site z.2.1))
      (Prod.snd : Ω × Fin (sys j).n → Fin (sys j).n) times
      (hcode j hj).2.2.2.2.1 (hcode j hj).2.2.2.2.2
    have hC : conditional (tableMeasure (pc j)) (clock j) Prod.snd =
        conditional (tableMeasure (pc j)) (fun z => times.index (p.site z.1)) Prod.snd := by
      simpa only [clock, p, W.localLaw_site] using HC
    have H := F.prepared_local_coherent_score M G hHbar hξ coding predict h bound
      hH hB' hS hR' hR'0 hn W j hj hh hηs hθ ht hnej (hdom j hj) (hshape j hj) (hclose j hj)
    dsimp only at H
    rw [Chain.native_candidate_row_eq W shift off j hj hnej hpop,
      W.localLaw_score M tag j hj] at H
    rw [← hD, ← hC] at H
    convert H using 1 <;>
      (simp only [error, weight, p, tag, t, add_sub_assoc, add_assoc,
        W.localLaw_probability, W.localLaw_label] <;> rfl)
  have H := sigmaCandidate_coherent_average_varying x.probability (F.jointWinnerTag x W.win)
    W.currentProb W.laws pc x.nonneg x.total
    (fun j => Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [x.nonneg ω])
    (Chain.currentProb_total W) (Chain.normalizedCandRow_nonneg W cand hpop)
    (Chain.normalizedCandRow_total W cand hpop hne) (Chain.current_joint W)
    (Chain.normalizedCandRow_sum W cand hpop hne) oldD clock
    (fun j => (W.localTest M tag j).score γ)
    (fun j => Real.log ((M j.1).mass (tag j).1)) weight
    (fun j => (((t j).2.2.val : ℝ) + 1) * Real.log 2) (fun _ => error) S.ℓ (h * S.ℓ) hlocal
  have hclock : (fun z : Z => (⟨z.1, clock z.1 z.2⟩ : Σ j : J, Fin (2 ^ (sys j).nt))) =
      Cut.partitionClock data Sigma.fst := by
    funext z
    rcases z with ⟨j, z⟩
    rfl
  rw [Chain.normalizedCandRow_mixture_eq W cand hpop, hclock,
    ← Finset.sum_mul, Chain.currentProb_total W, one_mul] at H
  convert H using 1 <;>
    (simp only [error, weight, tag, t, oldD, cand, Chain.sigmaOld, add_assoc] <;> rfl)

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
