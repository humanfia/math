import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.SigmaRepayment

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3SigmaCandidates

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : Cut.GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : Cut.GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)
  (cand : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
    Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m →
      Finset (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))

variable (hpop : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
  Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))

/-- Complete unused conditional rows by a root delta distribution. All
occupied rows and the weighted global candidate law stay exactly fixed. -/
noncomputable def normalizedCandRow (J : Cut.GeometricIndex S r bstar × Fin q)
    (z : Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) : ℝ := by
  classical
  exact if 0 < W.currentProb J then candRow W cand J z else
    W.laws J z.1 * (if z.2 = Classical.choice (hpop J) then 1 else 0)

theorem normalizedCandRow_nonneg (J : Cut.GeometricIndex S r bstar × Fin q)
    (z : Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) :
    0 ≤ normalizedCandRow W cand hpop J z := by
  classical
  unfold normalizedCandRow
  split_ifs
  · exact candRow_nonneg W cand J z
  · exact mul_nonneg (W.nonneg J _) (by positivity)
  · norm_num

theorem normalizedCandRow_pos (J : Cut.GeometricIndex S r bstar × Fin q)
    (hJ : 0 < W.currentProb J) :
    normalizedCandRow W cand hpop J = fun z =>
      Submission.Lib.BR3PacketCredit.uniformCandidateLaw (W.laws J)
        (fun ω => Cut.geometricSite S r bstar J.1 (x.site ω)) (cand J) z.1 z.2 := by
  funext z
  simp only [normalizedCandRow, if_pos hJ, candRow]

variable (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
  (cand J (Cut.geometricSite S r bstar J.1 (x.site ω))).Nonempty)

include hne in
theorem normalizedCandRow_sum (J : Cut.GeometricIndex S r bstar × Fin q) (ω : Ω) :
    ∑ t, normalizedCandRow W cand hpop J (ω, t) = W.laws J ω := by
  classical
  by_cases hJ : 0 < W.currentProb J
  · simp only [normalizedCandRow, if_pos hJ]
    simpa only [candRowMass, if_pos hJ] using candRow_sum W cand hne J ω
  · simp only [normalizedCandRow, if_neg hJ]
    rw [← Finset.mul_sum]
    simp

include hne in
theorem normalizedCandRow_total (J : Cut.GeometricIndex S r bstar × Fin q) :
    ∑ z, normalizedCandRow W cand hpop J z = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [normalizedCandRow_sum W cand hpop hne]
  exact W.total J

/-- The normalized row completion gives literally the same one-law
probability as the native before-credit factory. -/
theorem normalizedCandRow_mixture_eq :
    sigmaMixture W.currentProb (normalizedCandRow W cand hpop) = sigmaLaw W cand := by
  classical
  funext z
  simp only [sigmaMixture, sigmaLaw, normalizedCandRow]
  by_cases hz : 0 < W.currentProb z.1
  · simp only [if_pos hz]
  · have hzero : W.currentProb z.1 = 0 := le_antisymm (not_lt.mp hz)
      (Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [x.nonneg ω])
    simp only [hzero, zero_mul]

include hne hpop in
theorem sigmaLaw_tag_fiber (J : Cut.GeometricIndex S r bstar × Fin q) :
    fiberMass (sigmaLaw W cand) Sigma.fst J = W.currentProb J := by
  rw [← normalizedCandRow_mixture_eq W cand hpop]
  exact sigmaMixture_tag_fiber W.currentProb (normalizedCandRow W cand hpop)
    (normalizedCandRow_total W cand hpop hne) J

theorem current_joint (ω : Ω) (J : Cut.GeometricIndex S r bstar × Fin q) :
    @ite ℝ (F.jointWinnerTag x W.win ω = J) (Classical.propDecidable _) (x.probability ω) 0 =
      W.currentProb J * W.laws J ω := by
  have H := W.joint ω J
  by_cases hJ : F.jointWinnerTag x W.win ω = J
  · simpa only [if_pos hJ] using H
  · simpa only [if_neg hJ] using H

theorem currentProb_total : (∑ J, W.currentProb J) = 1 := by
  simpa only [mul_one, x.total] using
    fiber_sum_mul x.probability (F.jointWinnerTag x W.win) (fun _ => (1 : ℝ))

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
