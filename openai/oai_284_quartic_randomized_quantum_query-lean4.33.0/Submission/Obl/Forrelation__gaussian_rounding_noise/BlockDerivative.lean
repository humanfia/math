import Submission.Obl.Forrelation__gaussian_rounding_noise.FiniteRounding
import Submission.Lib.ForrelationSupport.Fourier

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_rounding_noise

open Submission.Lib.ForrelationSupport

/-- The coordinate derivative of a block-multilinear path polynomial. -/
def blockDerivative {H J : Type*} [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J]
    (c : (H → J) → ℝ) (x : H × J) (z : H × J → ℝ) : ℝ :=
  ∑ p : H → J, if p x.1 = x.2 then
    c p * ∏ h ∈ Finset.univ.erase x.1, z (h, p h) else 0

/-- Splitting a path product at a selected block isolates its updated factor. -/
theorem prod_path_update {H J : Type*} [Fintype H] [Fintype J]
    [DecidableEq H] [DecidableEq J] (p : H → J) (z : H × J → ℝ)
    (x : H × J) (v : ℝ) :
    (∏ h : H, Function.update z x v (h, p h)) =
      (if p x.1 = x.2 then v else z (x.1, p x.1)) *
        ∏ h ∈ Finset.univ.erase x.1, z (h, p h) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ
    (fun h => Function.update z x v (h, p h)) (Finset.mem_univ x.1)]
  have htail : (∏ h ∈ Finset.univ.erase x.1, Function.update z x v (h, p h)) =
      ∏ h ∈ Finset.univ.erase x.1, z (h, p h) := by
    apply Finset.prod_congr rfl
    intro h hh
    have hne : (h, p h) ≠ x := fun he =>
      (Finset.mem_erase.mp hh).1 (congrArg Prod.fst he)
    exact Function.update_of_ne hne _ _
  rw [htail]
  congr 1
  by_cases hp : p x.1 = x.2
  · simp [hp]
  · have hpair : (x.1, p x.1) ≠ x := fun he => hp (congrArg Prod.snd he)
    simp [Function.update_of_ne hpair, hp]

/-- A half coordinate difference is the derivative, independent of that coordinate. -/
theorem blockPolynomial_half_difference {H J : Type*}
    [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J]
    (c : (H → J) → ℝ) (x : H × J) (z : H × J → ℝ) :
    (blockPolynomial c (Function.update z x 1) -
      blockPolynomial c (Function.update z x (-1))) / 2 = blockDerivative c x z := by
  classical
  unfold blockPolynomial blockDerivative
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [prod_path_update, prod_path_update]
  by_cases hp : p x.1 = x.2 <;> simp only [hp, if_true, if_false] <;> ring

/-- The derivative omits its entire input block. -/
theorem blockDerivative_congr {H J : Type*} [Fintype H] [Fintype J]
    [DecidableEq H] [DecidableEq J] (c : (H → J) → ℝ) (x : H × J)
    (z w : H × J → ℝ) (hzw : ∀ y : H × J, y.1 ≠ x.1 → z y = w y) :
    blockDerivative c x z = blockDerivative c x w := by
  classical
  unfold blockDerivative
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · congr 1
    apply Finset.prod_congr rfl
    intro h hh
    exact hzw (h, p h) (Finset.mem_erase.mp hh).1
  · rfl

/-- The Boolean character of a path with one entire block removed. -/
def omittedPathMask {r m : ℕ} (h : Fin r) (p : Fin r → Fin m) : Fin (r * m) → Bool :=
  fun i => if (finProdFinEquiv.symm i).1 = h then false else pathMask p i

@[simp] theorem omittedPathMask_apply {r m : ℕ}
    (h l : Fin r) (p : Fin r → Fin m) (j : Fin m) :
    omittedPathMask h p (finProdFinEquiv (l, j)) =
      if l = h then false else decide (p l = j) := by
  simp [omittedPathMask, pathMask_apply]

/-- Omitting one fixed block preserves injectivity among paths fixed there. -/
theorem omittedPathMask_injective {r m : ℕ} (h : Fin r) (j : Fin m) :
    Function.Injective (fun p : {p : Fin r → Fin m // p h = j} => omittedPathMask h p.val) := by
  intro p q heq
  apply Subtype.ext
  funext l
  by_cases hl : l = h
  · subst l
    exact p.property.trans q.property.symm
  · have he := congrFun heq (finProdFinEquiv (l, p.val l))
    simp only [omittedPathMask_apply, if_neg hl, decide_true, eq_comm (a := true),
      decide_eq_true_eq] at he
    exact he.symm

/-- Identify the omitted path character with its product formula. -/
theorem wordWalsh_omittedPathMask {r m : ℕ} (h : Fin r)
    (p : Fin r → Fin m) (a : Fin (r * m) → Bool) :
    wordWalsh a (omittedPathMask h p) =
      ∏ l ∈ Finset.univ.erase h, roundingSign (a (finProdFinEquiv (l, p l))) := by
  classical
  unfold wordWalsh
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  have hrow (l : Fin r) :
      (∏ j : Fin m, bitSign (a (finProdFinEquiv (l, j)) &&
        omittedPathMask h p (finProdFinEquiv (l, j)))) =
      if l = h then 1 else roundingSign (a (finProdFinEquiv (l, p l))) := by
    by_cases hl : l = h
    · simp [hl, bitSign]
    · simp only [omittedPathMask_apply, if_neg hl]
      have ht (j : Fin m) :
          bitSign (a (finProdFinEquiv (l, j)) && decide (p l = j)) =
            if j = p l then roundingSign (a (finProdFinEquiv (l, p l))) else 1 := by
        by_cases hj : j = p l
        · simp [hj, bitSign, roundingSign]
        · simp [Ne.symm hj, hj, bitSign]
      simp_rw [ht]
      simp
  simp_rw [hrow]
  have he : (∏ l ∈ Finset.univ.erase h,
      (if l = h then (1 : ℝ) else roundingSign (a (finProdFinEquiv (l, p l))))) =
      ∏ l ∈ Finset.univ.erase h, roundingSign (a (finProdFinEquiv (l, p l))) := by
    apply Finset.prod_congr rfl
    intro l hl
    rw [if_neg (Finset.mem_erase.mp hl).1]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun l => if l = h then (1 : ℝ) else roundingSign (a (finProdFinEquiv (l, p l))))
    (Finset.mem_univ h)]
  simpa using he

/-- The coordinate derivative is a character polynomial over the paths fixed there. -/
theorem blockDerivative_eq_character_sum {r m : ℕ}
    (c : (Fin r → Fin m) → ℝ) (x : Fin r × Fin m) (a : Fin (r * m) → Bool) :
    blockDerivative c x (fun i => roundingSign (a (finProdFinEquiv i))) =
      ∑ p : {p : Fin r → Fin m // p x.1 = x.2}, c p.val *
        wordWalsh a (omittedPathMask x.1 p.val) := by
  classical
  simp only [wordWalsh_omittedPathMask, blockDerivative]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- Parseval computes the exact uniform squared influence of one coordinate. -/
theorem cubeMean_blockDerivative_sq {r m : ℕ}
    (c : (Fin r → Fin m) → ℝ) (x : Fin r × Fin m) :
    cubeMean (fun a : Fin (r * m) → Bool =>
      blockDerivative c x (fun i => roundingSign (a (finProdFinEquiv i))) ^ 2) =
      ∑ p : {p : Fin r → Fin m // p x.1 = x.2}, c p.val ^ 2 := by
  simp_rw [blockDerivative_eq_character_sum]
  exact cubeMean_character_polynomial_sq _ (omittedPathMask_injective x.1 x.2) _

/-- Each path contributes once per block to the total uniform influence energy. -/
theorem sum_cubeMean_blockDerivative_sq {r m : ℕ}
    (c : (Fin r → Fin m) → ℝ) :
    (∑ x : Fin r × Fin m, cubeMean (fun a : Fin (r * m) → Bool =>
      blockDerivative c x (fun i => roundingSign (a (finProdFinEquiv i))) ^ 2)) =
      (r : ℝ) * ∑ p : Fin r → Fin m, c p ^ 2 := by
  classical
  simp_rw [cubeMean_blockDerivative_sq]
  rw [Fintype.sum_prod_type]
  have hs (h : Fin r) :
      (∑ j : Fin m, ∑ p : {p : Fin r → Fin m // p h = j}, c p.val ^ 2) =
      ∑ p : Fin r → Fin m, c p ^ 2 := by
    exact Fintype.sum_fiberwise (fun p : Fin r → Fin m => p h) (fun p => c p ^ 2)
  simp_rw [hs]
  simp

end Submission.Obl.Forrelation__gaussian_rounding_noise
