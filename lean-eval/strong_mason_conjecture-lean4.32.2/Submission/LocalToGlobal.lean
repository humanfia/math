import Submission.MatrixHyperbolic
import Submission.Polynomial

namespace Submission.LocalToGlobal

open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
theorem hessianForm_eq_bilinear (f : MvPolynomial ι ℝ) (p x y : ι → ℝ) :
    Polynomial.hessianForm f p x y =
      MatrixHyperbolic.bilinear (Polynomial.hessian f p) x y := by
  simp only [Polynomial.hessianForm_apply, MatrixHyperbolic.bilinear]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The Hessian local-to-global step for a positive evaluation point.  Its
proof is the finite reversible-operator argument: child reverse
Cauchy--Schwarz excludes eigenvalues in `(0,1)`, nonnegative row averaging
excludes eigenvalues above `1`, and the positive hub makes the fixed line
unique. -/
theorem hessianForm_hyperbolic
    {f : MvPolynomial ι ℝ} {d : ℕ} (hf : f.IsHomogeneous d) (hd : 3 ≤ d)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hub : ι)
    (hgrad : ∀ i, 0 < Polynomial.gradient f p i)
    (hentry : ∀ i j, 0 ≤ Polynomial.hessian f p i j)
    (hhub : ∀ i, 0 < Polynomial.hessian f p hub i)
    (hchild : ∀ i,
      Hyperbolic.IsHyperbolicAt (Polynomial.hessianForm (pderiv i f) p) p) :
    Hyperbolic.IsHyperbolicAt (Polynomial.hessianForm f p) p := by
  classical
  let A := Polynomial.hessian f p
  let delta : ι → ℝ := fun i ↦
    ((d - 1 : ℕ) : ℝ) * Polynomial.gradient f p i / p i
  have hd1 : 0 < ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < d - 1 by omega)
  have hd2 : 0 < ((d - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < d - 2 by omega)
  have hdelta : ∀ i, 0 < delta i := by
    intro i
    exact div_pos (mul_pos hd1 (hgrad i)) (hp i)
  have hrow : ∀ i, ∑ j, A i j * p j = delta i * p i := by
    intro i
    rw [Polynomial.hessian_mulVec hf]
    simp only [delta]
    field_simp [(hp i).ne']
  have hlocal : ∀ i x,
      p i / ((d - 2 : ℕ) : ℝ) *
          Polynomial.hessianForm (pderiv i f) p x x ≤
        (∑ j, A i j * x j) ^ 2 / delta i := by
    intro i x
    have hrcs := (hchild i).reverse_cauchy_schwarz
      (Polynomial.hessianForm_isSymm (pderiv i f) p) x
    rw [Polynomial.derivative_hessianForm_point_point hf p i,
      Polynomial.derivative_hessianForm_point_left hf p x i] at hrcs
    have hcancel :
        ((d - 1 : ℕ) : ℝ) * Polynomial.gradient f p i *
            Polynomial.hessianForm (pderiv i f) p x x ≤
          ((d - 2 : ℕ) : ℝ) * (∑ j, A i j * x j) ^ 2 := by
      simp only [A] at hrcs ⊢
      refine le_of_mul_le_mul_left ?_ hd2
      calc
        ((d - 2 : ℕ) : ℝ) *
              (((d - 1 : ℕ) : ℝ) * Polynomial.gradient f p i *
                Polynomial.hessianForm (pderiv i f) p x x) =
            (((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) *
                Polynomial.gradient f p i) *
              Polynomial.hessianForm (pderiv i f) p x x := by ring
        _ ≤ (((d - 2 : ℕ) : ℝ) *
              ∑ j, Polynomial.hessian f p i j * x j) ^ 2 := hrcs
        _ = ((d - 2 : ℕ) : ℝ) *
            (((d - 2 : ℕ) : ℝ) *
              (∑ j, Polynomial.hessian f p i j * x j) ^ 2) := by ring
    apply (le_div_iff₀ (hdelta i)).2
    have heq :
        p i / ((d - 2 : ℕ) : ℝ) *
              Polynomial.hessianForm (pderiv i f) p x x * delta i =
          (((d - 1 : ℕ) : ℝ) * Polynomial.gradient f p i *
              Polynomial.hessianForm (pderiv i f) p x x) /
            ((d - 2 : ℕ) : ℝ) := by
      simp only [delta]
      field_simp [(hp i).ne', hd2.ne']
    rw [heq]
    apply (div_le_iff₀ hd2).2
    simpa only [mul_comm] using hcancel
  have hreverse : ∀ x : ι → ℝ,
      MatrixHyperbolic.bilinear A x x ≤
        ∑ i, (∑ j, A i j * x j) ^ 2 / delta i := by
    intro x
    have hreconstruct := Polynomial.sum_point_mul_derivative_hessianForm hf p x x
    have hform :
        MatrixHyperbolic.bilinear A x x =
          ∑ i, p i / ((d - 2 : ℕ) : ℝ) *
            Polynomial.hessianForm (pderiv i f) p x x := by
      rw [← hessianForm_eq_bilinear]
      calc
        Polynomial.hessianForm f p x x =
            ((d - 2 : ℕ) : ℝ) * Polynomial.hessianForm f p x x /
              ((d - 2 : ℕ) : ℝ) := by field_simp [hd2.ne']
        _ = (∑ i, p i * Polynomial.hessianForm (pderiv i f) p x x) /
              ((d - 2 : ℕ) : ℝ) := by rw [hreconstruct]
        _ = ∑ i, p i / ((d - 2 : ℕ) : ℝ) *
              Polynomial.hessianForm (pderiv i f) p x x := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          ring
    rw [hform]
    exact Finset.sum_le_sum fun i _ ↦ hlocal i x
  have hrcs := MatrixHyperbolic.reverse_cauchy_schwarz A delta p hub
    (by simpa only [A] using hentry)
    (by
      apply Matrix.IsSymm.ext
      intro i j
      exact Polynomial.hessian_comm f p j i)
    hdelta hp hrow (by simpa only [A] using hhub) hreverse
  apply Hyperbolic.isHyperbolicAt_of_reverse_cauchy
  · rw [hessianForm_eq_bilinear]
    change 0 < MatrixHyperbolic.bilinear A p p
    simp only [MatrixHyperbolic.bilinear]
    simp_rw [hrow]
    have hterm : 0 < delta hub * p hub ^ 2 :=
      mul_pos (hdelta hub) (sq_pos_of_pos (hp hub))
    calc
      0 < delta hub * p hub ^ 2 := hterm
      _ ≤ ∑ i, delta i * p i ^ 2 :=
        Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (hdelta i).le (sq_nonneg _)) (Finset.mem_univ hub)
      _ = ∑ i, p i * (delta i * p i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  intro x
  simpa only [hessianForm_eq_bilinear] using hrcs x

end Submission.LocalToGlobal
