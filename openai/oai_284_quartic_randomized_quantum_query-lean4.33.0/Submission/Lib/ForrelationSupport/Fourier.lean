/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.Walsh
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Submission.Lib.ForrelationSupport

/-- Uniform expectation on a finite Boolean cube. -/
noncomputable def cubeMean {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ a, f a) / (2 : ℝ) ^ Fintype.card ι

theorem cubeMean_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    cubeMean (fun _ : ι → Bool => c) = c := by
  simp only [cubeMean, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm _ c, mul_div_assoc, div_self (pow_ne_zero _ (by norm_num)), mul_one]

theorem cubeMean_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → ℝ) :
    cubeMean (fun a => f a + g a) = cubeMean f + cubeMean g := by
  unfold cubeMean
  rw [Finset.sum_add_distrib, add_div]

theorem cubeMean_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → Bool) → ℝ} (hfg : ∀ a, f a ≤ g a) : cubeMean f ≤ cubeMean g := by
  unfold cubeMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hfg a)
    (le_of_lt (pow_pos (by norm_num) _))

theorem cubeMean_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → (ι → Bool) → ℝ) :
    cubeMean (fun a => ∑ j, f j a) = ∑ j, cubeMean (f j) := by
  unfold cubeMean
  rw [Finset.sum_comm, Finset.sum_div]

theorem cubeMean_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (f : (ι → Bool) → ℝ) : cubeMean (fun a => c * f a) = c * cubeMean f := by
  unfold cubeMean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem cubeMean_wordWalsh_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (y z : ι → Bool) :
    cubeMean (fun a => wordWalsh a y * wordWalsh a z) = if y = z then 1 else 0 := by
  classical
  rw [cubeMean, wordWalsh_orthogonality]
  split_ifs <;> simp

theorem cubeMean_wordWalsh {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → Bool) :
    cubeMean (fun a => wordWalsh a y) = if y = (fun _ => false) then 1 else 0 := by
  classical
  convert cubeMean_wordWalsh_mul y (fun _ => false) using 1
  simp [wordWalsh, bitSign]

/-- Parseval for a polynomial with distinct Boolean characters. -/
theorem cubeMean_character_polynomial_sq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (mask : κ → (ι → Bool)) (hm : Function.Injective mask) (w : κ → ℝ) :
    cubeMean (fun a => (∑ p, w p * wordWalsh a (mask p)) ^ 2) = ∑ p, w p ^ 2 := by
  classical
  have hexpand (a : ι → Bool) :
      (∑ p, w p * wordWalsh a (mask p)) ^ 2 =
        ∑ p, ∑ q, (w p * w q) * (wordWalsh a (mask p) * wordWalsh a (mask q)) := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  simp_rw [hexpand, cubeMean_sum, cubeMean_mul_left, cubeMean_wordWalsh_mul,
    hm.eq_iff, mul_ite, mul_one, mul_zero]
  simp [pow_two]

/-- The character selecting one input coordinate from each block. -/
def pathMask {r m : ℕ} (p : Fin r → Fin m) : Fin (r * m) → Bool :=
  fun j => decide (p (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm j).2)

theorem pathMask_apply {r m : ℕ} (p : Fin r → Fin m) (h : Fin r) (j : Fin m) :
    pathMask p (finProdFinEquiv (h, j)) = decide (p h = j) := by
  simp [pathMask]

theorem pathMask_injective {r m : ℕ} :
    Function.Injective (pathMask : (Fin r → Fin m) → (Fin (r * m) → Bool)) := by
  intro p q hpq
  funext h
  have h := congrFun hpq (finProdFinEquiv (h, p h))
  symm
  simpa only [pathMask_apply, decide_true, eq_comm (a := true), decide_eq_true_eq] using h

theorem pathMask_ne_false {r m : ℕ} (hr : 0 < r) (p : Fin r → Fin m) :
    pathMask p ≠ (fun _ => false) := by
  intro h
  have := congrFun h (finProdFinEquiv (⟨0, hr⟩, p ⟨0, hr⟩))
  simp [pathMask_apply] at this

theorem wordWalsh_pathMask {r m : ℕ} (p : Fin r → Fin m)
    (a : Fin (r * m) → Bool) :
    wordWalsh a (pathMask p) = ∏ h, bitSign (a (finProdFinEquiv (h, p h))) := by
  classical
  unfold wordWalsh
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro h _
  simp only [pathMask_apply]
  have hterm (j : Fin m) :
      bitSign (a (finProdFinEquiv (h, j)) && decide (p h = j)) =
        if j = p h then bitSign (a (finProdFinEquiv (h, p h))) else 1 := by
    by_cases hj : j = p h
    · simp [hj]
    · simp [Ne.symm hj, hj, bitSign]
  simp_rw [hterm]
  simp

/-- A multilinear form containing one variable from each block. -/
def pathPolynomial {r m : ℕ} (w : (Fin r → Fin m) → ℝ)
    (a : Fin (r * m) → Bool) : ℝ :=
  ∑ p, w p * ∏ h, bitSign (a (finProdFinEquiv (h, p h)))

theorem cubeMean_pathPolynomial {r m : ℕ} (hr : 0 < r)
    (w : (Fin r → Fin m) → ℝ) : cubeMean (pathPolynomial w) = 0 := by
  classical
  unfold pathPolynomial
  simp_rw [← wordWalsh_pathMask]
  rw [cubeMean_sum]
  simp_rw [cubeMean_mul_left, cubeMean_wordWalsh, if_neg (pathMask_ne_false hr _), mul_zero]
  simp

theorem cubeMean_pathPolynomial_sq {r m : ℕ} (w : (Fin r → Fin m) → ℝ) :
    cubeMean (fun a => pathPolynomial w a ^ 2) = ∑ p, w p ^ 2 := by
  simp only [pathPolynomial, ← wordWalsh_pathMask]
  exact cubeMean_character_polynomial_sq pathMask pathMask_injective w

end Submission.Lib.ForrelationSupport
