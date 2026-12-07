import Submission.Lib.ForrelationSupport.GaussianLowDegree
import Submission.Lib.ForrelationSupport.Fourier

namespace Submission.Obl.Forrelation__gaussian_rounding_noise

open Submission.Lib.ForrelationSupport

/-- A Boolean character which does not use the block `h`. -/
def OmitsBlock {r m : ℕ} (h : Fin r) (y : Fin (r * m) → Bool) : Prop :=
  ∀ j : Fin m, y (finProdFinEquiv (h, j)) = false

/-- Every proper block marginal of the Gaussian rounded law has uniform characters. -/
theorem gaussianLaw_wordWalsh_missing_block (k t : ℕ) (h : Fin (k + 2))
    (y : Fin ((k + 2) * 4 ^ t) → Bool) (hy : OmitsBlock h y) :
    (∑ a : Input k t, gaussianLaw k t a * wordWalsh a y) =
      if y = (fun _ => false) then 1 else 0 := by
  classical
  by_cases hz : y = (fun _ => false)
  · subst y
    simpa [wordWalsh, bitSign] using gaussianLaw_sum k t
  · rw [if_neg hz]
    let S : Finset (Fin (k + 2) × Fin (4 ^ t)) :=
      Finset.univ.filter (fun p => y (finProdFinEquiv p) = true)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      refine ⟨finProdFinEquiv.symm i, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply]
      cases hyi : y i <;> simp_all
    have hempty : blockSlice S h = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hj' := (mem_blockSlice S h j).mp hj
      simp [S, hy j] at hj'
    have heq (a : Input k t) : wordWalsh a y =
        ∏ p ∈ S, if a (finProdFinEquiv p) then (-1 : ℝ) else 1 := by
      unfold wordWalsh
      rw [← Equiv.prod_comp finProdFinEquiv]
      simp only [S, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p _
      cases yp : y (finProdFinEquiv p) <;> simp [bitSign]
    simp_rw [heq]
    exact gaussianLaw_character_zero_of_missing_block k t S hS ⟨h, hempty⟩

theorem wordWalsh_mul_xor {I : Type*} [Fintype I] (a y z : I → Bool) :
    wordWalsh a y * wordWalsh a z = wordWalsh a (fun i => xor (y i) (z i)) := by
  simp only [wordWalsh, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> cases y i <;> cases z i <;> norm_num [bitSign]

/-- Orthogonality holds under the rounded law for characters omitting a common block. -/
theorem gaussianLaw_wordWalsh_mul_missing_block (k t : ℕ) (h : Fin (k + 2))
    (y z : Fin ((k + 2) * 4 ^ t) → Bool) (hy : OmitsBlock h y) (hz : OmitsBlock h z) :
    (∑ a : Input k t, gaussianLaw k t a * (wordWalsh a y * wordWalsh a z)) =
      if y = z then 1 else 0 := by
  simp_rw [wordWalsh_mul_xor]
  have ho : OmitsBlock h (fun i => xor (y i) (z i)) := by
    intro j
    simp [hy j, hz j]
  rw [gaussianLaw_wordWalsh_missing_block k t h _ ho]
  have heq : (fun i => xor (y i) (z i)) = (fun _ => false) ↔ y = z := by
    constructor
    · intro hh
      funext i
      have hh' := congrFun hh i
      cases yi : y i <;> cases zi : z i <;> simp_all
    · rintro rfl
      funext i
      simp
  simp only [heq]

/-- Parseval for any family of distinct characters omitting the same block. -/
theorem gaussianLaw_polynomial_sq_missing_block (k t : ℕ) (h : Fin (k + 2))
    {P : Type*} [Fintype P] (mask : P → (Fin ((k + 2) * 4 ^ t) → Bool))
    (hm : Function.Injective mask) (ho : ∀ p, OmitsBlock h (mask p)) (w : P → ℝ) :
    (∑ a : Input k t, gaussianLaw k t a * (∑ p, w p * wordWalsh a (mask p)) ^ 2) =
      ∑ p, w p ^ 2 := by
  classical
  have hexpand (a : Input k t) :
      (∑ p, w p * wordWalsh a (mask p)) ^ 2 =
        ∑ p, ∑ q, (w p * w q) * (wordWalsh a (mask p) * wordWalsh a (mask q)) := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  calc
    _ = ∑ p, ∑ q, (w p * w q) * (if p = q then 1 else 0) := by
      simp_rw [hexpand, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      calc
        _ = (w p * w q) * ∑ a : Input k t, gaussianLaw k t a *
            (wordWalsh a (mask p) * wordWalsh a (mask q)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = _ := by
          rw [gaussianLaw_wordWalsh_mul_missing_block k t h _ _ (ho p) (ho q)]
          simp only [hm.eq_iff]
    _ = _ := by simp [pow_two]

end Submission.Obl.Forrelation__gaussian_rounding_noise
