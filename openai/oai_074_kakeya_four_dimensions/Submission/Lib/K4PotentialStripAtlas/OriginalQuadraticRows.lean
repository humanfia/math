/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/OriginalQuadraticRows.lean.
   Actual witness/polynomial certificate export; earlier provenance retained. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialPlaneMenus.TrajectoryPlaneTemplates
import Submission.Lib.K4ScalarActualSwitching.LongRowFits

namespace Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows
open Submission.Lib.K4PotentialPlaneMenus

open MvPolynomial Set
open Submission.Lib.K4ChartLifting

noncomputable section

/-- Every original own-intercept fit gives an actual quadratic fit to the
normalized potential about ANY counted row time. The fit holds for the
whole signed unit interval, including outside the original block, by
polynomial Remez. Its loss depends only on the potential degree. -/
theorem normalized_quadratic_fit (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Frame), 0 < F.q → IsUnit F.D.det →
      ∀ (R : Quad) (P : MvPolynomial (Fin 3) ℝ), R.totalDegree ≤ 2 → P.totalDegree ≤ q →
      ∀ (l : Line) (intercept E : ℝ), 0 ≤ E →
      (∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
        |eval (point l t) R - eval (fun i : Fin 3 => point l t i.castSucc) P - intercept| ≤ E) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ∃ fit : Polynomial ℝ, fit.natDegree ≤ 2 ∧
        ∀ t ∈ Icc (-1 : ℝ) 1,
          |eval (fun i => TrajectoryPlaneTemplates.nativeBase F l τ i +
            t * TrajectoryPlaneTemplates.nativeDirection F l i)
            (NormalizedPotentialTests.normPotential F P) - fit.eval t| ≤ C * E := by
  refine ⟨(16 * ((q : ℝ) + 1)) ^ q, by positivity, ?_⟩
  intro F hFq hFD R P hR hP l intercept E hE hfit τ hτ
  let Rn := F.normTest 1 R
  let Pn := NormalizedPotentialTests.normPotential F P
  let ln := F.normTraj l
  let fit := lineRestrR Rn (point ln τ) (PolynomialOwnRows.lineDirection ln) - Polynomial.C intercept
  let row := lineRestrR Pn (TrajectoryPlaneTemplates.nativeBase F l τ)
    (TrajectoryPlaneTemplates.nativeDirection F l)
  have hfitdeg : fit.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le ((natDegree_lineRestrR_le _ _ _).trans ((F.totalDegree_normTest_le 1 R).trans hR)) (by simp))
  have hrowdeg : row.natDegree ≤ q := (natDegree_lineRestrR_le _ _ _).trans
    ((NormalizedPotentialTests.normPotential_degree F P).trans hP)
  have hRnorm (s : ℝ) : eval (point ln s) Rn = eval (point l (F.t₀ + F.q * s)) R := by
    have hh := F.eval_normTest hFq.ne' 1 R ln s
    rw [F.denormTraj_normTraj hFq.ne' hFD l] at hh
    simpa only [inv_one, one_mul, graphPoint, point, Rn] using hh
  have hroweval (s : ℝ) : row.eval s =
      eval (fun i : Fin 3 => point l (F.t₀ + F.q * (τ + s)) i.castSucc) P := by
    rw [eval_lineRestrR]
    have he := TrajectoryPlaneTemplates.nativeBase_row F l (τ + s) τ
    have he' : (fun i => TrajectoryPlaneTemplates.nativeBase F l τ i +
        s * TrajectoryPlaneTemplates.nativeDirection F l i) =
        TrajectoryPlaneTemplates.nativeBase F l (τ + s) := by
      simpa only [add_sub_cancel_left] using he.symm
    rw [he']
    exact NormalizedPotentialTests.eval_normPotential F hFq.ne' hFD P l (τ + s)
  have hfiteval (s : ℝ) : fit.eval s =
      eval (point l (F.t₀ + F.q * (τ + s))) R - intercept := by
    rw [Polynomial.eval_sub, Polynomial.eval_C, eval_lineRestrR]
    have he : (fun i => point ln τ i + s * PolynomialOwnRows.lineDirection ln i) = point ln (τ + s) := by
      funext i
      fin_cases i <;> simp [point, PolynomialOwnRows.lineDirection] <;> ring
    rw [he, hRnorm]
  let err := row - fit
  have herrdeg : err.natDegree ≤ q :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hrowdeg (hfitdeg.trans hq))
  have hsmall (s : ℝ) (hs : s ∈ Icc (-τ) (1 - τ)) : |err.eval s| ≤ E := by
    have ht : F.t₀ + F.q * (τ + s) ∈ Icc F.t₀ (F.t₀ + F.q) := by
      constructor <;> nlinarith [hs.1, hs.2]
    have hh := hfit _ ht
    rw [Polynomial.eval_sub, hroweval, hfiteval]
    have he : eval (fun i : Fin 3 => point l (F.t₀ + F.q * (τ + s)) i.castSucc) P -
        (eval (point l (F.t₀ + F.q * (τ + s))) R - intercept) =
        -(eval (point l (F.t₀ + F.q * (τ + s))) R -
          eval (fun i : Fin 3 => point l (F.t₀ + F.q * (τ + s)) i.castSucc) P - intercept) := by ring
    rw [he, abs_neg]
    exact hh
  have hb := Submission.Lib.K4ScalarActualSwitching.polynomial_remez_signed_interval err q herrdeg
    (Icc (-τ) (1 - τ)) (η := 1) (E := E) (by norm_num) (by norm_num) hE
    (by intro t ht; constructor <;> linarith [hτ.1, hτ.2, ht.1, ht.2])
    (by rw [Real.volume_Icc]; simp) hsmall
  refine ⟨fit, hfitdeg, ?_⟩
  intro t ht
  have hh := hb t ht
  simpa only [err, Polynomial.eval_sub, row, eval_lineRestrR, div_one] using hh

end

end Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows
