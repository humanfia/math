/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.WalshMatrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Submission.Lib.ForrelationSupport

/-- A sequence of sign changes separated by applications of a fixed matrix. -/
noncomputable def chainVector {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℝ) (z : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => z 0
  | r + 1 => fun i => z 0 i * Matrix.mulVec H (chainVector H (fun h => z (h + 1)) r) i

theorem chainVector_sq_sum {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℝ)
    (hH : ∀ v : ι → ℝ, dotProduct (Matrix.mulVec H v) (Matrix.mulVec H v) = dotProduct v v)
    (z : ℕ → ι → ℝ) (hz : ∀ h i, z h i ^ 2 = 1) (r : ℕ) :
    (∑ i, chainVector H z r i ^ 2) = Fintype.card ι := by
  induction r generalizing z with
  | zero => simp only [chainVector, hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  | succ r ih =>
    calc
      (∑ i, chainVector H z (r + 1) i ^ 2) =
          ∑ i, Matrix.mulVec H (chainVector H (fun h => z (h + 1)) r) i ^ 2 := by
        simp only [chainVector, mul_pow, hz, one_mul]
      _ = ∑ i, chainVector H (fun h => z (h + 1)) r i ^ 2 := by
        simpa only [dotProduct, pow_two] using hH (chainVector H (fun h => z (h + 1)) r)
      _ = Fintype.card ι := ih _ (fun h i => hz (h + 1) i)

theorem sum_fin_function_cons {ι : Type*} [Fintype ι] (r : ℕ)
    (f : (Fin (r + 1) → ι) → ℝ) :
    (∑ p, f p) = ∑ i, ∑ q : Fin r → ι, f (Fin.cons i q) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => ι)).sum_comp]
  rw [Fintype.sum_prod_type]
  rfl

/-- Expansion of a matrix/sign chain as a sum over paths. -/
theorem weighted_chainVector_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (z : ℕ → ι → ℝ) (r : ℕ) (w : ι → ℝ) :
    (∑ i, w i * chainVector H z r i) =
      ∑ p : Fin (r + 1) → ι,
        w (p 0) * (∏ h : Fin (r + 1), z h.val (p h)) *
          (∏ h : Fin r, H (p h.castSucc) (p h.succ)) := by
  classical
  induction r generalizing z w with
  | zero =>
    rw [sum_fin_function_cons]
    simp [chainVector]
  | succ r ih =>
    have hsign (i : ι) (q : Fin (r + 1) → ι) :
        (∏ h : Fin (r + 2), z h.val (Fin.cons (α := fun _ : Fin (r + 2) => ι) i q h)) =
          z 0 i * ∏ h : Fin (r + 1), z (h.val + 1) (q h) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
    have hedge (i : ι) (q : Fin (r + 1) → ι) :
        (∏ h : Fin (r + 1), H (Fin.cons (α := fun _ : Fin (r + 2) => ι) i q h.castSucc) (Fin.cons (α := fun _ : Fin (r + 2) => ι) i q h.succ)) =
          H i (q 0) * ∏ h : Fin r, H (q h.castSucc) (q h.succ) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]
    calc
      (∑ i, w i * chainVector H z (r + 1) i) =
          ∑ i, ∑ j, ((w i * z 0 i) * H i j) *
            chainVector H (fun h => z (h + 1)) r j := by
        simp only [chainVector, Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i, ∑ q : Fin (r + 1) → ι,
          ((w i * z 0 i) * H i (q 0)) *
            (∏ h : Fin (r + 1), z (h.val + 1) (q h)) *
              (∏ h : Fin r, H (q h.castSucc) (q h.succ)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact ih _ _
      _ = ∑ p : Fin (r + 2) → ι,
          w (p 0) * (∏ h : Fin (r + 2), z h.val (p h)) *
            (∏ h : Fin (r + 1), H (p h.castSucc) (p h.succ)) := by
        rw [sum_fin_function_cons]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro q _
        rw [hsign, hedge, Fin.cons_zero]
        ring

/-- A normalized scalar matrix/sign chain has absolute value at most one. -/
theorem chainVector_scalar_abs_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : Matrix ι ι ℝ)
    (hH : ∀ v : ι → ℝ, dotProduct (Matrix.mulVec H v) (Matrix.mulVec H v) = dotProduct v v)
    (z : ℕ → ι → ℝ) (hz : ∀ h i, z h i ^ 2 = 1) (r : ℕ) :
    |(∑ i, chainVector H z r i) / (Fintype.card ι : ℝ)| ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (chainVector H z r)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, chainVector_sq_sum H hH z hz r] at hcs
  have hcpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have habs : |∑ i, chainVector H z r i| ≤ (Fintype.card ι : ℝ) :=
    abs_le_of_sq_le_sq (by simpa only [pow_two] using hcs) hcpos.le
  rw [abs_div, abs_of_pos hcpos, div_le_one hcpos]
  exact habs

end Submission.Lib.ForrelationSupport
