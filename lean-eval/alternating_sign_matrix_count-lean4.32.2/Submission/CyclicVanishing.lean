import Submission.CyclicMinimality

namespace Submission.Helpers

open MvPolynomial

lemma reverseNegPolynomial_cyclicResidualPolynomial
    (n : ℕ) (s : ℤ) (hs : s * s = 1)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom)) :
    reverseNegPolynomial (n + 1) (cyclicResidualPolynomial n s) =
      C (s : ℚ) * cyclicResidualPolynomial n s := by
  apply mvPolynomial_eq_of_int_eval_eq
  intro tail
  rw [reverseNegPolynomial_eval,
    MvPolynomial.eval_mul, MvPolynomial.eval_C,
    cyclicResidualPolynomial_eval,
    cyclicResidualPolynomial_eval,
    cyclicResidualValue_reverseNeg n s hs hcyclic]
  push_cast
  rfl

lemma cyclicResidualPolynomial_reverse_invariant
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom)) :
    reverseNegPolynomial (n + 1) (cyclicResidualPolynomial n s) =
      cyclicResidualPolynomial n s := by
  obtain ⟨c, hc⟩ :=
    cyclicResidualPolynomial_proportional n s hcyclic
  apply mvPolynomial_eq_of_int_eval_eq
  intro tail
  rw [reverseNegPolynomial_eval, hc,
    MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_mul, MvPolynomial.eval_C,
    generalizedTrianglePolynomialFin_eval,
    generalizedTrianglePolynomialFin_eval,
    generalizedTriangleCount_reverseNeg]

lemma cyclicResidualPolynomial_eq_zero_of_neg_one
    (n : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) * generalizedTriangleCount (n + 1)
          (rotateBottom bottom)) :
    cyclicResidualPolynomial n (-1) = 0 := by
  have heigen :=
    reverseNegPolynomial_cyclicResidualPolynomial n (-1) (by norm_num)
      hcyclic
  have hinvariant :=
    cyclicResidualPolynomial_reverse_invariant n (-1) hcyclic
  have hneg :
      cyclicResidualPolynomial n (-1) =
        -cyclicResidualPolynomial n (-1) := by
    calc
      cyclicResidualPolynomial n (-1) =
          reverseNegPolynomial (n + 1)
            (cyclicResidualPolynomial n (-1)) := hinvariant.symm
      _ = C ((-1 : ℤ) : ℚ) *
          cyclicResidualPolynomial n (-1) := heigen
      _ = -cyclicResidualPolynomial n (-1) := by norm_num
  exact CharZero.eq_neg_self_iff.mp hneg

lemma generalizedTriangleCount_cyclic_succ_of_residual_zero
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (hzero : cyclicResidualPolynomial n s = 0)
    (bottom : Fin (n + 2) → ℤ) :
    generalizedTriangleCount (n + 2) bottom =
      (-s) * generalizedTriangleCount (n + 2) (rotateBottom bottom) := by
  let x := bottom 0
  let tail := Fin.tail bottom
  have hbottom : bottom = Fin.cons x tail := by
    exact (Fin.cons_self_tail bottom).symm
  have hresidual : cyclicResidualValue n s tail = 0 := by
    have heval := cyclicResidualPolynomial_eval n s tail
    rw [hzero] at heval
    have hevalZero :
        (cyclicResidualValue n s tail : ℚ) = 0 := by
      simpa using heval.symm
    exact_mod_cast hevalZero
  have hdefect :=
    cyclicDefectValue_eq_residual n s hcyclic x tail
  rw [hresidual] at hdefect
  rw [hbottom, rotateBottom_cons]
  simp only [cyclicDefectValue] at hdefect
  linear_combination hdefect

lemma generalizedTriangleCount_cyclic_succ_of_neg_one
    (n : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) * generalizedTriangleCount (n + 1)
          (rotateBottom bottom))
    (bottom : Fin (n + 2) → ℤ) :
    generalizedTriangleCount (n + 2) bottom =
      generalizedTriangleCount (n + 2) (rotateBottom bottom) := by
  simpa using
    generalizedTriangleCount_cyclic_succ_of_residual_zero n (-1) hcyclic
      (cyclicResidualPolynomial_eq_zero_of_neg_one n hcyclic) bottom

end Submission.Helpers
