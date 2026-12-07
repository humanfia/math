import Mathlib
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring

namespace Submission.Polynomial

open LinearMap (BilinForm)
open MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- The gradient of a multivariate real polynomial at a point. -/
noncomputable def gradient (f : MvPolynomial ι ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  eval p (pderiv i f)

/-- The Hessian matrix of a multivariate real polynomial at a point. -/
noncomputable def hessian (f : MvPolynomial ι ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ eval p (pderiv i (pderiv j f))

/-- The bilinear form represented by the Hessian matrix. -/
noncomputable def hessianForm (f : MvPolynomial ι ℝ) (p : ι → ℝ) :
    BilinForm ℝ (ι → ℝ) := by
  classical
  exact Matrix.toBilin' (hessian f p)

@[simp] theorem hessianForm_apply (f : MvPolynomial ι ℝ) (p x y : ι → ℝ) :
    hessianForm f p x y = ∑ i, ∑ j, x i * hessian f p i j * y j := by
  classical
  simp only [hessianForm, Matrix.toBilin'_apply]

omit [Fintype ι] in
/-- Partial derivatives of multivariate polynomials commute. -/
theorem pderiv_comm (f : MvPolynomial ι ℝ) (i j : ι) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  ext m
  simp only [coeff_pderiv]
  by_cases hij : i = j
  · subst j
    rfl
  simp [hij, Ne.symm hij, add_comm, add_left_comm, mul_comm, mul_left_comm]
  ring

omit [Fintype ι] in
theorem hessian_comm (f : MvPolynomial ι ℝ) (p : ι → ℝ) (i j : ι) :
    hessian f p i j = hessian f p j i := by
  simp only [hessian, pderiv_comm f i j]

theorem hessianForm_isSymm (f : MvPolynomial ι ℝ) (p : ι → ℝ) :
    (hessianForm f p).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [hessianForm_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hessian_comm]
  ring

@[simp] theorem hessianForm_basis (f : MvPolynomial ι ℝ) (p : ι → ℝ) (i j : ι) :
    hessianForm f p (Pi.basisFun ℝ ι i) (Pi.basisFun ℝ ι j) = hessian f p i j := by
  classical
  simp [hessianForm]

omit [Fintype ι] in
theorem hessian_C_mul (c : ℝ) (f : MvPolynomial ι ℝ) (p : ι → ℝ) (i j : ι) :
    hessian (C c * f) p i j = c * hessian f p i j := by
  simp [hessian]

theorem hessianForm_C_mul (c : ℝ) (f : MvPolynomial ι ℝ) (p : ι → ℝ) :
    hessianForm (C c * f) p = c • hessianForm f p := by
  classical
  unfold hessianForm
  have hmat : hessian (C c * f) p = c • hessian f p := by
    ext i j
    exact hessian_C_mul c f p i j
  rw [hmat, map_smul]

/-- Euler's homogeneous identity after evaluation at a real point. -/
theorem eval_euler {f : MvPolynomial ι ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (p : ι → ℝ) :
    ∑ i, p i * gradient f p i = (d : ℝ) * eval p f := by
  have h := congrArg (eval p) hf.sum_X_mul_pderiv
  simpa only [map_sum, map_mul, eval_X, gradient, map_nsmul, nsmul_eq_mul,
    map_natCast, Nat.cast_ofNat] using h

/-- The Hessian times the evaluation point is `(d-1)` times the gradient. -/
theorem hessian_mulVec {f : MvPolynomial ι ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (p : ι → ℝ) (i : ι) :
    ∑ j, hessian f p i j * p j = (d - 1 : ℕ) * gradient f p i := by
  have h := eval_euler (hf.pderiv (i := i)) p
  simpa only [gradient, hessian, pderiv_comm f, mul_comm] using h

/-- The contraction of the Hessian with its evaluation point in the first
slot. -/
theorem hessianForm_point_left {f : MvPolynomial ι ℝ} {d : ℕ}
    (hf : f.IsHomogeneous d) (p x : ι → ℝ) :
    hessianForm f p p x =
      (d - 1 : ℕ) * ∑ i, gradient f p i * x i := by
  simp only [hessianForm_apply]
  calc
    (∑ i, ∑ j, p i * hessian f p i j * x j) =
        ∑ j, (∑ i, hessian f p j i * p i) * x j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hessian_comm]
      ring
    _ = ∑ j, ((d - 1 : ℕ) * gradient f p j) * x j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hessian_mulVec hf]
    _ = (d - 1 : ℕ) * ∑ j, gradient f p j * x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Euler's identity contracted twice. -/
theorem hessianForm_point_point {f : MvPolynomial ι ℝ} {d : ℕ}
    (hf : f.IsHomogeneous d) (p : ι → ℝ) :
    hessianForm f p p p =
      (d : ℝ) * (d - 1 : ℕ) * eval p f := by
  rw [hessianForm_point_left hf]
  have he := eval_euler hf p
  calc
    ((d - 1 : ℕ) : ℝ) * ∑ i, gradient f p i * p i =
        ((d - 1 : ℕ) : ℝ) * ∑ i, p i * gradient f p i := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (d : ℝ) * (d - 1 : ℕ) * eval p f := by
      rw [he]
      ring

/-- The Hessians of the first derivatives reconstruct the Hessian of a
homogeneous polynomial. -/
theorem sum_point_mul_derivative_hessianForm {f : MvPolynomial ι ℝ} {d : ℕ}
    (hf : f.IsHomogeneous d) (p x y : ι → ℝ) :
    ∑ i, p i * hessianForm (pderiv i f) p x y =
      (d - 2 : ℕ) * hessianForm f p x y := by
  have heval (j k : ι) :
      ∑ i, p i * hessian (pderiv i f) p j k =
        (d - 2 : ℕ) * hessian f p j k := by
    have hhom : (pderiv j (pderiv k f)).IsHomogeneous (d - 1 - 1) :=
      (hf.pderiv (i := k)).pderiv (i := j)
    have he := eval_euler hhom p
    have hdeg : d - 1 - 1 = d - 2 := by omega
    simp only [hessian]
    calc
      (∑ i, p i * eval p (pderiv j (pderiv k (pderiv i f)))) =
          ∑ i, p i * eval p (pderiv i (pderiv j (pderiv k f))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pderiv_comm f k i, pderiv_comm (pderiv k f) j i]
      _ = ((d - 2 : ℕ) : ℝ) * eval p (pderiv j (pderiv k f)) := by
        simpa only [gradient, hdeg] using he
  simp only [hessianForm_apply]
  calc
    (∑ i, p i * ∑ j, ∑ k, x j * hessian (pderiv i f) p j k * y k) =
        ∑ j, ∑ k, x j * (∑ i, p i * hessian (pderiv i f) p j k) * y k := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ j, ∑ k, x j * (((d - 2 : ℕ) : ℝ) * hessian f p j k) * y k := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [heval]
    _ = ((d - 2 : ℕ) : ℝ) * ∑ j, ∑ k, x j * hessian f p j k * y k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- The child Hessian contracted once with the evaluation point. -/
theorem derivative_hessianForm_point_left {f : MvPolynomial ι ℝ} {d : ℕ}
    (hf : f.IsHomogeneous d) (p x : ι → ℝ) (i : ι) :
    hessianForm (pderiv i f) p p x =
      (d - 2 : ℕ) * ∑ j, hessian f p i j * x j := by
  rw [hessianForm_point_left (hf.pderiv (i := i))]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [gradient, hessian]
  rw [pderiv_comm f j i]

/-- The child Hessian contracted twice with the evaluation point. -/
theorem derivative_hessianForm_point_point {f : MvPolynomial ι ℝ} {d : ℕ}
    (hf : f.IsHomogeneous d) (p : ι → ℝ) (i : ι) :
    hessianForm (pderiv i f) p p p =
      (d - 1 : ℕ) * (d - 2 : ℕ) * gradient f p i := by
  rw [derivative_hessianForm_point_left hf]
  rw [hessian_mulVec hf]
  ring

end Submission.Polynomial
