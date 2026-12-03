/- Adapted from: here:o267
   Session x0945, commit83b193ae, NativeQuadraticApproximation.lean.
   The approximant and error theorem are imported from the accepted plane
   library; this wrapper derives geometry from actual valid charts. -/
import Submission.Lib.K4PotentialStripAtlas.NativeChartBounds

namespace Submission.Lib.K4PotentialStripAtlas.NativeQuadraticApproximation
open MvPolynomial Set
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialPlaneMenus.NormalizedPotentialTests
open Submission.Lib.K4PotentialPlaneMenus.NativeQuadraticApproximation
noncomputable section

/-- For a genuine valid chart, whole-block geometry supplies all base
bounds in the original-coordinate quadratic own-fit estimate. -/
theorem original_own_fit_of_valid {W T M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {Eworld : Fin W → Set Event}
    (p : Narrowing.StripParent W T) (hp : p.Valid N M D κ depth B Eworld)
    (hκ : 1 ≤ κ) (P : MvPolynomial (Fin 3) ℝ) {q : ℕ}
    (hP : P.totalDegree ≤ q) (hq2 : 2 ≤ q) {E : ℝ}
    (l : Line) (hl : l ∈ p.trajectories)
    (hfit : ∀ t ∈ Icc p.start (p.start + ((2 : ℝ) ^ T)⁻¹),
      |(eval (point l t) p.test - eval (fun j : Fin 3 => point l t j.castSucc) P) -
        (eval (point l p.start) p.test - eval (fun j : Fin 3 => point l p.start j.castSucc) P)| ≤ E) :
    ∀ t ∈ Icc p.start (p.start + ((2 : ℝ) ^ T)⁻¹),
      |(eval (point l t) p.test - eval (fun j : Fin 3 => point l t j.castSucc)
        (quadratic (PlaneTemplateRefinement.nativeFrame p) P)) -
        (eval (point l p.start) p.test - eval (fun j : Fin 3 => point l p.start j.castSucc)
          (quadratic (PlaneTemplateRefinement.nativeFrame p) P))| ≤
      E + 2 * coeffL1 (PlaneTailTransport.higherPart
        (normPotential (PlaneTemplateRefinement.nativeFrame p) P)) * (2 * κ) ^ q := by
  apply original_own_fit (PlaneTemplateRefinement.nativeFrame p)
    (by dsimp [PlaneTemplateRefinement.nativeFrame]; positivity)
    (isUnit_iff_ne_zero.mpr hp.1) p.test P hP hq2 (by linarith) l ?_ hfit
  intro t ht
  exact PlaneTemplateRefinement.chart_native_base_bounds p hp hκ l hl t ht

end
end Submission.Lib.K4PotentialStripAtlas.NativeQuadraticApproximation
