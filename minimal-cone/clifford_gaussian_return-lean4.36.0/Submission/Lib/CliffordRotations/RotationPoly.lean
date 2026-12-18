import Submission.Lib.CliffordRound
import Submission.Lib.CliffordRotations.RotationIBP

/-! # Polynomial tests on the round sphere

Rotations preserve the degree bound, hence so does their action on
test functions. Annular integration by parts then transfers projected
orthogonality to all iterated rotations of a smooth function.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordRotations

open Submission.Lib.CliffordSobolev.Angular
open MvPolynomial

variable {ι : Type}

def polynomial (p : MvPolynomial ι ℝ) (x : E ι) : ℝ := eval x p

theorem degree_X_partial (i j : ι) (p : MvPolynomial ι ℝ) :
    (MvPolynomial.X i * pderiv j p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv j p = 0
  · rw [h,mul_zero,totalDegree_zero]
    exact Nat.zero_le _
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun s => s.sum (fun _ e => e))
  have hmem : m + Finsupp.single j 1 ∈ p.support := by
    rw [mem_support_iff,coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hb := le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hb
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X,add_comm]
  change (pderiv j p).totalDegree = _ at he
  rwa [he]

def spinPolynomial (i : ι × ι) (p : MvPolynomial ι ℝ) :=
  MvPolynomial.X i.1 * pderiv i.2 p - MvPolynomial.X i.2 * pderiv i.1 p

theorem spin_degree (i : ι × ι) (p : MvPolynomial ι ℝ) :
    (spinPolynomial i p).totalDegree ≤ p.totalDegree :=
  (totalDegree_sub _ _).trans (max_le (degree_X_partial _ _ p) (degree_X_partial _ _ p))

variable [Fintype ι]

theorem polynomial_diff (p : MvPolynomial ι ℝ) : ContDiff ℝ ∞ (polynomial p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : polynomial (C a : MvPolynomial ι ℝ) = fun _ => a := funext (fun _ => eval_C a)
    rw [he]
    exact contDiff_const
  | add p q hp hq =>
    have he : polynomial (p+q) = polynomial p + polynomial q := funext (fun _ => eval_add)
    rw [he]
    exact hp.add hq
  | mul_X p i hp =>
    have he : polynomial (p * MvPolynomial.X i) = fun x => polynomial p x * x i :=
      funext (fun x => by rw [polynomial,eval_mul,eval_X]; rfl)
    rw [he]
    exact hp.mul (contDiff_apply ℝ _ i)

variable [DecidableEq ι]

theorem eval_partial (p : MvPolynomial ι ℝ) (j : ι) (x : E ι) :
    fderiv ℝ (polynomial p) x (basisDir j) = polynomial (pderiv j p) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he : polynomial (C c : MvPolynomial ι ℝ) = fun _ => c := funext (fun _ => eval_C c)
    rw [he,pderiv_C]
    simp [polynomial]
  | add p q hp hq =>
    have he : polynomial (p+q) = polynomial p + polynomial q := funext (fun _ => eval_add)
    rw [he,fderiv_add ((polynomial_diff p).differentiable (by simp) _)
      ((polynomial_diff q).differentiable (by simp) _),add_apply,hp,hq,map_add]
    exact eval_add.symm
  | mul_X p i hp =>
    have he : polynomial (p * MvPolynomial.X i) = fun x => polynomial p x * x i :=
      funext (fun x => by rw [polynomial,eval_mul,eval_X]; rfl)
    rw [he,fderiv_fun_mul ((polynomial_diff p).differentiable (by simp) _)
      (hasFDerivAt_apply i x).differentiableAt, (hasFDerivAt_apply i x).fderiv,
      add_apply,smul_apply,smul_apply,hp,ContinuousLinearMap.proj_apply,pderiv_mul,pderiv_X]
    delta basisDir axis
    by_cases h : i = j <;> simp [polynomial,h] <;> ring

theorem rot_polynomial (p : MvPolynomial ι ℝ) (i : ι × ι) :
    rot i (polynomial p) = polynomial (spinPolynomial i p) := by
  funext x
  delta rot turn
  rw [map_sub,map_smul,map_smul,eval_partial,eval_partial]
  simp only [polynomial, spinPolynomial, map_sub, map_mul, eval_X, smul_eq_mul]


open Submission.Lib.CliffordRound (Spin Fn shell PolynomialTrace Orthogonal Smooth avg)

variable {k n : ℕ} {u f : Fn k}

omit [DecidableEq ι] in
theorem polynomial_smooth (p : MvPolynomial ι ℝ) : smooth (polynomial p) :=
  fun _ _ => (polynomial_diff p).contDiffAt

theorem trace_rot (hu : Smooth u) (hp : PolynomialTrace n u) (i : Spin k) :
    PolynomialTrace n (rot i u) := by
  obtain ⟨P, hP, he⟩ := hp
  refine ⟨spinPolynomial i P, (spin_degree i P).trans hP, fun x hx => ?_⟩
  rw [rot_congr hu (polynomial_smooth P) he i hx,rot_polynomial]
  rfl

theorem trace_word (hu : Smooth u) (hp : PolynomialTrace n u) (I : List (Spin k)) :
    PolynomialTrace n (word I u) := by
  induction I with
  | nil => exact hp
  | cons i I ih => exact trace_rot (smooth_word hu I) ih i

/-- Test functions need no differentiability away from the sphere.
Replace each one by its polynomial representative before using parts. -/
theorem orthogonal_rot (hf : Smooth f) (ho : Orthogonal n f) (i : Spin k) :
    Orthogonal n (rot i f) := by
  rintro g ⟨P,hP,he⟩
  have hh : mean (g * rot i f) = mean (polynomial P * rot i f) :=
    mean_congr (fun x hx => congrArg (· * rot i f x) (he x hx))
  change mean (g * rot i f) = 0
  rw [hh,ibp (polynomial_smooth P) hf i]
  have hz : mean (rot i (polynomial P) * f) = 0 :=
    ho _ (trace_rot (polynomial_smooth P) ⟨P,hP,fun _ _ => rfl⟩ i)
  rw [hz,neg_zero]

theorem orthogonal_word (hf : Smooth f) (ho : Orthogonal n f) (I : List (Spin k)) :
    Orthogonal n (word I f) := by
  induction I with
  | nil => exact ho
  | cons i I ih => exact orthogonal_rot (smooth_word hf I) ih i

theorem test_word (hu : Smooth u) (hp : PolynomialTrace n u)
    (hf : Smooth f) (ho : Orthogonal n f) (I J : List (Spin k)) :
    avg (word I u * word J f) = 0 :=
  orthogonal_word hf ho J _ (trace_word hu hp I)

end Submission.Lib.CliffordRotations
