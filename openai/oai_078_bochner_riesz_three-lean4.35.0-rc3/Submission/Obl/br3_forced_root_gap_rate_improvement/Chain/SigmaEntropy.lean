import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NormalizedSigma
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.WholeSourceEntropy

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical
open scoped Submission.Lib.BR3SigmaCandidates
open scoped Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3SigmaCandidates

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : Cut.GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : Cut.GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)
  (cand : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
    Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m →
      Finset (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))

variable (hpop : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
  Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))

variable (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
  (cand J (Cut.geometricSite S r bstar J.1 (x.site ω))).Nonempty)

include hne hpop

/-- The candidate entropy retains exactly the full current tag entropy. -/
theorem sigmaLaw_source_entropy :
    entropy (tableMeasure (sigmaLaw W cand))
      (fun z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n =>
        (⟨z.1, z.2.2⟩ : Σ J : Cut.GeometricIndex S r bstar × Fin q,
          Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)) =
      entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
        ∑ J, W.currentProb J * entropy
          (tableMeasure (normalizedCandRow W cand hpop J)) Prod.snd := by
  rw [← normalizedCandRow_mixture_eq W cand hpop]
  exact sigmaCandidate_source_entropy x.probability (F.jointWinnerTag x W.win)
    W.currentProb W.laws (normalizedCandRow W cand hpop) x.nonneg x.total
    (fun J => Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp [x.nonneg ω]))
    (currentProb_total W) (normalizedCandRow_nonneg W cand hpop)
    (normalizedCandRow_total W cand hpop hne) (current_joint W) (normalizedCandRow_sum W cand hpop hne)

/-- Every actual tag observable keeps exactly its current expectation. -/
theorem sigmaLaw_expectation_tag (g : Cut.GeometricIndex S r bstar × Fin q → ℝ) :
    (∑ z, sigmaLaw W cand z * g z.1) = ∑ J, W.currentProb J * g J := by
  have H := fiber_sum_mul (sigmaLaw W cand) Sigma.fst g
  simp_rw [sigmaLaw_tag_fiber W cand hpop hne] at H
  exact H.symm

/-- The actual local candidate source entropies fit the original whole
populations; no support or entropy claim is needed on unused classes. -/
theorem sigmaLaw_mean_source_entropy_le
    (whole : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
      Finset (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
    (hwhole : ∀ J O, cand J O ⊆ whole J) :
    (∑ J, W.currentProb J * entropy (tableMeasure (normalizedCandRow W cand hpop J)) Prod.snd) ≤
      ∑ J, W.currentProb J * Real.log ((whole J).card : ℝ) := by
  apply Cut.mean_candidate_entropy_le_whole W.currentProb (normalizedCandRow W cand hpop)
    (fun J => Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp [x.nonneg ω]))
    (normalizedCandRow_nonneg W cand hpop) (normalizedCandRow_total W cand hpop hne) whole
  intro J hJ z hz
  rw [normalizedCandRow_pos W cand hpop J hJ] at hz
  dsimp only at hz
  unfold Submission.Lib.BR3PacketCredit.uniformCandidateLaw at hz
  split_ifs at hz with hi
  · exact hwhole J _ hi
  · exact (lt_irrefl 0 hz).elim

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
