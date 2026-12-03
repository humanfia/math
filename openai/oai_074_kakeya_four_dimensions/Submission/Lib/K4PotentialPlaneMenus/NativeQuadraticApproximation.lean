/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, NativeQuadraticApproximation.lean. -/
import Submission.Lib.K4PotentialPlaneMenus.NonflatGlobalMenus
import Submission.Lib.K4PotentialPlaneMenus.NormalizedPotentialTests

namespace Submission.Lib.K4PotentialPlaneMenus.NativeQuadraticApproximation

open MvPolynomial Set
open Submission.Lib.K4ChartLifting
open NormalizedPotentialTests

noncomputable section

def baseProjection : Fin 4 → MvPolynomial (Fin 3) ℝ := ![X 0, X 1, X 2, 0]

theorem baseProjection_degree (i : Fin 4) : (baseProjection i).totalDegree ≤ 1 := by
  fin_cases i <;> simp [baseProjection]

theorem baseProjection_mass (i : Fin 4) : coeffL1 (baseProjection i) ≤ 1 := by
  fin_cases i <;> simp [baseProjection, coeffL1_X, coeffL1_zero]

def baseSubst (F : Frame) (i : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  bind₁ baseProjection (F.subst i.castSucc)

theorem baseSubst_degree (F : Frame) (i : Fin 3) : (baseSubst F i).totalDegree ≤ 1 :=
  (totalDegree_bind₁_le_of_le_one _ baseProjection_degree _).trans (F.totalDegree_subst_le _)

theorem baseSubst_mass (F : Frame) (i : Fin 3) : coeffL1 (baseSubst F i) ≤ F.substBound := by
  apply (coeffL1_bind₁_le _ 1 le_rfl baseProjection_mass _).trans
  simpa only [one_pow, mul_one] using F.coeffL1_subst_le i.castSucc

theorem baseUnsubst_eq_project (F : Frame) (i : Fin 3) :
    baseUnsubst F i = bind₁ baseProjection (F.unsubst i.castSucc) := by
  fin_cases i <;> simp [baseUnsubst, Frame.unsubst, baseProjection]

theorem baseUnsubst_mass (F : Frame) (i : Fin 3) : coeffL1 (baseUnsubst F i) ≤ F.unsubstBound := by
  rw [baseUnsubst_eq_project]
  apply (coeffL1_bind₁_le _ 1 le_rfl baseProjection_mass _).trans
  simpa only [one_pow, mul_one] using F.coeffL1_unsubst_le i.castSucc

theorem normPotential_mass (F : Frame) (P : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (normPotential F P) ≤ coeffL1 P * F.unsubstBound ^ P.totalDegree :=
  coeffL1_bind₁_le _ _ F.one_le_unsubstBound (baseUnsubst_mass F) P

/-- The normalized quadratic Taylor truncation, returned to the ORIGINAL
base coordinates. It is an actual quadratic potential. -/
def quadratic (F : Frame) (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  bind₁ (baseSubst F) (PlaneTailTransport.lowQuadraticPart (normPotential F P))

theorem quadratic_degree (F : Frame) (P : MvPolynomial (Fin 3) ℝ) :
    (quadratic F P).totalDegree ≤ 2 :=
  (totalDegree_bind₁_le_of_le_one _ (baseSubst_degree F) _).trans
    (PlaneTailTransport.lowQuadraticPart_degree _)

theorem lowQuadraticPart_mass (P : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (PlaneTailTransport.lowQuadraticPart P) ≤ 3 * coeffL1 P := by
  apply (coeffL1_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range 3, coeffL1 P :=
      Finset.sum_le_sum (fun i _ => GlobalJetControl.homogeneous_mass_le P i)
    _ = _ := by simp

theorem quadratic_mass (F : Frame) (P : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (quadratic F P) ≤
      3 * coeffL1 P * F.unsubstBound ^ P.totalDegree * F.substBound ^ 2 := by
  apply (coeffL1_bind₁_le _ _ F.one_le_substBound (baseSubst_mass F) _).trans
  have hmass := (lowQuadraticPart_mass (normPotential F P)).trans
    (mul_le_mul_of_nonneg_left (normPotential_mass F P) (by norm_num : (0 : ℝ) ≤ 3))
  have hpow := pow_le_pow_right₀ F.one_le_substBound
    (PlaneTailTransport.lowQuadraticPart_degree (normPotential F P))
  have hP0 := coeffL1_nonneg P
  have hU0 : 0 ≤ F.unsubstBound := zero_le_one.trans F.one_le_unsubstBound
  exact (mul_le_mul hmass hpow (pow_nonneg (le_trans zero_le_one F.one_le_substBound) _)
    (by positivity)).trans_eq (by ring)

theorem eval_baseSubst (F : Frame) (hq : F.q ≠ 0) (l : Line) (t : ℝ) (i : Fin 3) :
    eval (fun j : Fin 3 => point l t j.castSucc) (baseSubst F i) =
      TrajectoryPlaneTemplates.nativeBase F l ((t - F.t₀) / F.q) i := by
  have hh := congrFun (F.eval_subst hq l t) i.castSucc
  change eval (point l t) (F.subst i.castSucc) =
    point (F.normTraj l) ((t - F.t₀) / F.q) i.castSucc at hh
  dsimp only [baseSubst]
  rw [eval_bind₁']
  change _ = point (F.normTraj l) ((t - F.t₀) / F.q) i.castSucc
  rw [← hh]
  fin_cases i <;> simp [Frame.subst, baseProjection, graphPoint, point]

theorem eval_quadratic (F : Frame) (hq : F.q ≠ 0)
    (P : MvPolynomial (Fin 3) ℝ) (l : Line) (t : ℝ) :
    eval (fun j : Fin 3 => point l t j.castSucc) (quadratic F P) =
      eval (TrajectoryPlaneTemplates.nativeBase F l ((t - F.t₀) / F.q))
        (PlaneTailTransport.lowQuadraticPart (normPotential F P)) := by
  unfold quadratic
  rw [eval_bind₁']
  apply congrArg (fun z : Fin 3 → ℝ => eval z
    (PlaneTailTransport.lowQuadraticPart (normPotential F P)))
  funext i
  exact eval_baseSubst F hq l t i

/-- Small higher norm in the actual current chart gives an ORIGINAL
quadratic approximant, uniformly on every assigned whole trajectory. -/
theorem original_approximation (F : Frame) (hq : 0 < F.q) (hD : IsUnit F.D.det)
    (P : MvPolynomial (Fin 3) ℝ) {q : ℕ} (hP : P.totalDegree ≤ q) (hq2 : 2 ≤ q)
    {U : ℝ} (hU : 1 ≤ U) (l : Line) (t : ℝ)
    (hbase : ∀ j, |TrajectoryPlaneTemplates.nativeBase F l ((t - F.t₀) / F.q) j| ≤ U) :
    |eval (fun j : Fin 3 => point l t j.castSucc) P -
      eval (fun j : Fin 3 => point l t j.castSucc) (quadratic F P)| ≤
      coeffL1 (PlaneTailTransport.higherPart (normPotential F P)) * U ^ q := by
  have htime : F.t₀ + F.q * ((t - F.t₀) / F.q) = t := by field_simp; ring
  have he := eval_normPotential F hq.ne' hD P l ((t - F.t₀) / F.q)
  rw [htime] at he
  rw [eval_quadratic F hq.ne', ← he]
  change |eval (TrajectoryPlaneTemplates.nativeBase F l ((t - F.t₀) / F.q))
    (normPotential F P) - _| ≤ _
  rw [← eval_sub]
  have hhigh : (PlaneTailTransport.higherPart (normPotential F P)).totalDegree ≤ q :=
    (totalDegree_sub _ _).trans (max_le ((normPotential_degree F P).trans hP)
      ((PlaneTailTransport.lowQuadraticPart_degree _).trans hq2))
  exact (abs_eval_le_coeffL1 _ _ U hU hbase).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU hhigh) (coeffL1_nonneg _))

/-- The line's own intercept is recomputed at the SAME original start
point, costing twice only the uniform quadratic approximation error. -/
theorem original_own_fit (F : Frame) (hq : 0 < F.q) (hD : IsUnit F.D.det)
    (R : Quad) (P : MvPolynomial (Fin 3) ℝ) {q : ℕ} (hP : P.totalDegree ≤ q) (hq2 : 2 ≤ q)
    {U E : ℝ} (hU : 1 ≤ U) (l : Line)
    (hbase : ∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
      ∀ j, |TrajectoryPlaneTemplates.nativeBase F l ((t - F.t₀) / F.q) j| ≤ U)
    (hfit : ∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
      |(eval (point l t) R - eval (fun j : Fin 3 => point l t j.castSucc) P) -
        (eval (point l F.t₀) R - eval (fun j : Fin 3 => point l F.t₀ j.castSucc) P)| ≤ E) :
    ∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
      |(eval (point l t) R - eval (fun j : Fin 3 => point l t j.castSucc) (quadratic F P)) -
        (eval (point l F.t₀) R - eval (fun j : Fin 3 => point l F.t₀ j.castSucc) (quadratic F P))| ≤
        E + 2 * coeffL1 (PlaneTailTransport.higherPart (normPotential F P)) * U ^ q := by
  intro t ht
  have hstart : F.t₀ ∈ Icc F.t₀ (F.t₀ + F.q) := ⟨le_rfl, by linarith⟩
  have herr := original_approximation F hq hD P hP hq2 hU l t (hbase t ht)
  have herr0 := original_approximation F hq hD P hP hq2 hU l F.t₀ (hbase F.t₀ hstart)
  have hid :
      (eval (point l t) R - eval (fun j : Fin 3 => point l t j.castSucc) (quadratic F P)) -
        (eval (point l F.t₀) R - eval (fun j : Fin 3 => point l F.t₀ j.castSucc) (quadratic F P)) =
      ((eval (point l t) R - eval (fun j : Fin 3 => point l t j.castSucc) P) -
        (eval (point l F.t₀) R - eval (fun j : Fin 3 => point l F.t₀ j.castSucc) P)) +
      (eval (fun j : Fin 3 => point l t j.castSucc) P -
        eval (fun j : Fin 3 => point l t j.castSucc) (quadratic F P)) -
      (eval (fun j : Fin 3 => point l F.t₀ j.castSucc) P -
        eval (fun j : Fin 3 => point l F.t₀ j.castSucc) (quadratic F P)) := by ring
  rw [hid]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add (hfit t ht) herr) herr0).trans_eq (by ring))

end

end Submission.Lib.K4PotentialPlaneMenus.NativeQuadraticApproximation
