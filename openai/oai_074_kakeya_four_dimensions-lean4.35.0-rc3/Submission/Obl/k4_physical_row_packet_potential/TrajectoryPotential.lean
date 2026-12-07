import Mathlib
import Submission.Lib.K4PolynomialNorming.PolynomialLineField
import Submission.Lib.K4PolynomialNorming.WholeBlockLineField
import Submission.Lib.K4CubicTests.PolynomialPotential

set_option autoImplicit false

namespace Submission.Obl.k4_physical_row_packet_potential

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4PolynomialNorming

/-- Differentiation of a polynomial restricted to an arbitrary affine trajectory. -/
theorem derivative_affineTrajectoryPolynomial {σ : Type*} [Fintype σ]
    (c u : σ → ℝ) (P : MvPolynomial σ ℝ) :
    (affineTrajectoryPolynomial c u P).derivative =
      ∑ i, Polynomial.C (u i) * affineTrajectoryPolynomial c u (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [affineTrajectoryPolynomial]
  | add P Q hP hQ =>
    simp only [map_add, Polynomial.derivative_add, hP, hQ, mul_add,
      Finset.sum_add_distrib]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.derivative_mul, hP, pderiv_mul,
      map_add, map_mul, mul_add, Finset.sum_add_distrib]
    have hX : affineTrajectoryPolynomial c u (X i) =
        Polynomial.C (u i) * Polynomial.X + Polynomial.C (c i) := by
      simp [affineTrajectoryPolynomial]
    rw [hX]
    simp only [pderiv_X, Pi.single_apply, apply_ite, map_zero, map_one,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, zero_mul,
      zero_add, add_zero]
    simp only [← mul_assoc, ← Finset.sum_mul]
    ring

/-- The scalar derivative along an affine trajectory is the contraction with its
ordinary coordinate gradient. -/
theorem eval_derivative_affineTrajectoryPolynomial {σ : Type*} [Fintype σ]
    (c u : σ → ℝ) (P : MvPolynomial σ ℝ) (t : ℝ) :
    (affineTrajectoryPolynomial c u P).derivative.eval t =
      ∑ i, u i * MvPolynomial.eval (c + t • u) (pderiv i P) := by
  rw [derivative_affineTrajectoryPolynomial]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    affineTrajectoryPolynomial_eval]

/-- A row fit and a gradient fit bound the derivative of the residual. -/
theorem affine_residual_derivative_bound {σ : Type*} [Fintype σ]
    (Pot : MvPolynomial σ ℝ) (field : σ → MvPolynomial σ ℝ)
    (S : Polynomial ℝ) (c u : σ → ℝ) (t δ E : ℝ)
    (hrow : |S.derivative.eval t -
      ∑ i, u i * MvPolynomial.eval (c + t • u) (field i)| ≤ δ)
    (hgrad : ∀ i, |MvPolynomial.eval (c + t • u) (pderiv i Pot) -
      MvPolynomial.eval (c + t • u) (field i)| ≤ E) :
    |(S - affineTrajectoryPolynomial c u Pot).derivative.eval t| ≤
      δ + (∑ i, |u i|) * E := by
  classical
  rw [Polynomial.derivative_sub, Polynomial.eval_sub,
    eval_derivative_affineTrajectoryPolynomial]
  have hid : S.derivative.eval t -
        ∑ i, u i * MvPolynomial.eval (c + t • u) (pderiv i Pot) =
      (S.derivative.eval t - ∑ i, u i * MvPolynomial.eval (c + t • u) (field i)) -
        ∑ i, u i * (MvPolynomial.eval (c + t • u) (pderiv i Pot) -
          MvPolynomial.eval (c + t • u) (field i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hid]
  calc
    _ ≤ |S.derivative.eval t - ∑ i, u i * MvPolynomial.eval (c + t • u) (field i)| +
        |∑ i, u i * (MvPolynomial.eval (c + t • u) (pderiv i Pot) -
          MvPolynomial.eval (c + t • u) (field i))| := abs_sub _ _
    _ ≤ δ + ∑ i, |u i| * E := add_le_add hrow
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hgrad i) (abs_nonneg _)))
    _ = _ := by rw [Finset.sum_mul]

/-- A whole-block field fit gives one explicit intercept for each original
trajectory. The intercept is its residual at the left endpoint. -/
theorem affine_potential_fit_on_block {σ : Type*} [Fintype σ]
    (Pot : MvPolynomial σ ℝ) (field : σ → MvPolynomial σ ℝ)
    (S : Polynomial ℝ) (c u : σ → ℝ) (t₀ h δ E : ℝ)
    (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hE : 0 ≤ E)
    (hrow : ∀ t ∈ Icc t₀ (t₀ + h), |S.derivative.eval t -
      ∑ i, u i * MvPolynomial.eval (c + t • u) (field i)| ≤ δ)
    (hgrad : ∀ t ∈ Icc t₀ (t₀ + h), ∀ i,
      |MvPolynomial.eval (c + t • u) (pderiv i Pot) -
        MvPolynomial.eval (c + t • u) (field i)| ≤ E) :
    ∀ t ∈ Icc t₀ (t₀ + h),
      |(S.eval t - MvPolynomial.eval (c + t • u) Pot) -
        (S.eval t₀ - MvPolynomial.eval (c + t₀ • u) Pot)| ≤
      h * (δ + (∑ i, |u i|) * E) := by
  let R := S - affineTrajectoryPolynomial c u Pot
  have hder : ∀ t ∈ Icc t₀ (t₀ + h), ‖R.derivative.eval t‖ ≤
      δ + (∑ i, |u i|) * E := by
    intro t ht
    simpa only [R, Real.norm_eq_abs] using
      affine_residual_derivative_bound Pot field S c u t δ E (hrow t ht) (hgrad t ht)
  have hC : 0 ≤ δ + (∑ i, |u i|) * E := by positivity
  intro t ht
  have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc t₀ (t₀ + h)) (x := t₀) (y := t)
    (f := fun s => R.eval s) (f' := fun s => R.derivative.eval s)
    (fun s _ => (R.hasDerivAt s).hasDerivWithinAt) hder
    (convex_Icc _ _) (show t₀ ∈ Icc t₀ (t₀ + h) by constructor <;> linarith) ht
  have hlength : |t - t₀| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hn' : |R.eval t - R.eval t₀| ≤
      (δ + (∑ i, |u i|) * E) * |t - t₀| := by
    simpa only [Real.norm_eq_abs] using hn
  have hval (s : ℝ) : R.eval s = S.eval s - MvPolynomial.eval (c + s • u) Pot := by
    simp only [R, Polynomial.eval_sub, affineTrajectoryPolynomial_eval]
  rw [hval, hval] at hn'
  exact hn'.trans ((mul_le_mul_of_nonneg_left hlength hC).trans_eq (mul_comm _ _))

end Submission.Obl.k4_physical_row_packet_potential
