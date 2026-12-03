import Submission.Obl.Forrelation__gaussian_rounding_noise.GaussianParseval

namespace Submission.Obl.Forrelation__gaussian_rounding_noise

open Submission.Lib.ForrelationSupport

/-- Fourier inversion in the Boolean-word convention of the shared library. -/
theorem wordWalsh_reconstruct {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (a : I → Bool) :
    (∑ y : I → Bool, cubeMean (fun b => f b * wordWalsh b y) * wordWalsh a y) = f a := by
  classical
  unfold cubeMean
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  have heq : (∑ y : I → Bool, (∑ b, f b * wordWalsh b y) * wordWalsh a y) =
      (2 : ℝ) ^ Fintype.card I * f a := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ b, f b * (∑ y : I → Bool, wordWalsh y b * wordWalsh y a) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [wordWalsh_comm b y, wordWalsh_comm a y]
        ring
      _ = _ := by
        simp_rw [wordWalsh_orthogonality, mul_ite, mul_zero]
        simp [mul_comm]
  rw [heq]
  exact mul_div_cancel_left₀ (f a) (pow_ne_zero _ (by norm_num))

/-- A Fourier coefficient vanishes if its character uses a coordinate ignored by `f`. -/
theorem cubeMean_mul_wordWalsh_zero {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (y : I → Bool) (i : I) (hi : y i = true)
    (hf : ∀ a b, f (Function.update a i b) = f a) :
    cubeMean (fun a => f a * wordWalsh a y) = 0 := by
  classical
  let flip : (I → Bool) → (I → Bool) := fun a => Function.update a i (!a i)
  have hinv : ∀ a, flip (flip a) = a := by
    intro a
    funext j
    by_cases hj : j = i
    · subst j
      simp [flip]
    · simp [flip, Function.update_of_ne hj]
  let e : (I → Bool) ≃ (I → Bool) := ⟨flip, flip, hinv, hinv⟩
  have hchar (a : I → Bool) : wordWalsh (flip a) y = -wordWalsh a y := by
    unfold wordWalsh
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => bitSign (a j && y j)) (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i, bitSign (flip a j && y j)) =
        ∏ j ∈ Finset.univ.erase i, bitSign (a j && y j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show flip a j = a j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
    rw [hrest]
    simp only [flip, Function.update_self, hi, Bool.and_true]
    cases ai : a i <;> simp [bitSign]
  have hs := e.sum_comp (fun a => f a * wordWalsh a y)
  change (∑ a, f (flip a) * wordWalsh (flip a) y) = ∑ a, f a * wordWalsh a y at hs
  have hff (a : I → Bool) : f (flip a) = f a := hf a _
  simp only [hff, hchar, mul_neg, Finset.sum_neg_distrib] at hs
  unfold cubeMean
  have hz : (∑ a, f a * wordWalsh a y) = 0 := by linarith
  rw [hz, zero_div]

/-- The Gaussian rounded law is uniform on every proper collection of input blocks. -/
theorem gaussianLaw_expectation_missing_block (k t : ℕ) (h : Fin (k + 2))
    (f : Input k t → ℝ)
    (hf : ∀ a b : Input k t,
      (∀ p : Fin (k + 2) × Fin (4 ^ t), p.1 ≠ h →
        a (finProdFinEquiv p) = b (finProdFinEquiv p)) → f a = f b) :
    (∑ a : Input k t, gaussianLaw k t a * f a) = cubeMean f := by
  classical
  let c : (Fin ((k + 2) * 4 ^ t) → Bool) → ℝ :=
    fun y => cubeMean (fun a => f a * wordWalsh a y)
  have hc (y : Fin ((k + 2) * 4 ^ t) → Bool) (hy : ¬OmitsBlock h y) : c y = 0 := by
    obtain ⟨j, hj⟩ : ∃ j : Fin (4 ^ t), y (finProdFinEquiv (h, j)) ≠ false := by
      simpa only [OmitsBlock, not_forall] using hy
    have hj' : y (finProdFinEquiv (h, j)) = true := by
      cases hyj : y (finProdFinEquiv (h, j)) <;> simp_all
    apply cubeMean_mul_wordWalsh_zero f y _ hj'
    intro a b
    apply hf
    intro p hp
    exact Function.update_of_ne (fun heq => hp (by
      have heq' := congrArg Prod.fst (finProdFinEquiv.injective heq)
      exact heq')) _ _
  calc
    _ = ∑ y, c y * (∑ a : Input k t, gaussianLaw k t a * wordWalsh a y) := by
      conv_lhs =>
        arg 2
        ext a
        rw [← wordWalsh_reconstruct f a]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ y, c y * (if y = (fun _ => false) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : OmitsBlock h y
      · rw [gaussianLaw_wordWalsh_missing_block k t h y hy]
      · rw [hc y hy, zero_mul, zero_mul]
    _ = _ := by simp [c, wordWalsh, bitSign]

end Submission.Obl.Forrelation__gaussian_rounding_noise
