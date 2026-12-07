/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.MatrixChain

namespace Submission.Lib.ForrelationSupport

/-- Extend the finite input sign sequence by constant signs. -/
def inputSigns (k t : ℕ) (a : Input k t) (h : ℕ) (i : Fin (4 ^ t)) : ℝ :=
  if hh : h < k + 2 then bitSign (a (finProdFinEquiv (⟨h, hh⟩, i))) else 1

theorem inputSigns_at (k t : ℕ) (a : Input k t)
    (h : Fin (k + 2)) (i : Fin (4 ^ t)) :
    inputSigns k t a h.val i = bitSign (a (finProdFinEquiv (h, i))) := by
  simp only [inputSigns, dif_pos h.isLt]

theorem inputSigns_sq (k t : ℕ) (a : Input k t) (h : ℕ) (i : Fin (4 ^ t)) :
    inputSigns k t a h i ^ 2 = 1 := by
  unfold inputSigns
  split_ifs
  · exact bitSign_sq _
  · norm_num

theorem normalized_pathWeight (k t : ℕ) (p : Fin (k + 2) → Fin (4 ^ t)) :
    (∏ h : Fin (k + 1), walsh t (p h.castSucc) (p h.succ)) =
      pathWeight k t p / (2 : ℝ) ^ (t * (k + 1)) := by
  simp only [walsh_eq_kernel_div, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul, pathWeight]

/-- Bridge from the literal path sum to normalized Walsh matrix multiplication. -/
theorem phi_eq_chainVector (k t : ℕ) (a : Input k t) :
    phi k t a =
      (∑ i, chainVector (walshMatrix t) (inputSigns k t a) (k + 1) i) / (4 : ℝ) ^ t := by
  have he := weighted_chainVector_expansion (walshMatrix t) (inputSigns k t a) (k + 1)
    (fun _ => (1 : ℝ))
  simp only [one_mul] at he
  rw [he]
  simp only [inputSigns_at]
  change forrelation k t a =
    (∑ p : Fin (k + 2) → Fin (4 ^ t),
      (∏ h : Fin (k + 2), bitSign (a (finProdFinEquiv (h, p h)))) *
        (∏ h : Fin (k + 1), walsh t (p h.castSucc) (p h.succ))) / (4 : ℝ) ^ t
  simp_rw [normalized_pathWeight, ← mul_div_assoc]
  rw [← Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ (t * (k + 1))) ((4 : ℝ) ^ t)]
  rfl

/-- Every input, including inputs outside the promise, has Forrelation in `[-1,1]`. -/
theorem abs_phi_le_one (k t : ℕ) (a : Input k t) : |phi k t a| ≤ 1 := by
  have h := chainVector_scalar_abs_le_one (walshMatrix t)
    (fun v => walsh_preserves_dotProduct t v v)
    (inputSigns k t a) (inputSigns_sq k t a) (k + 1)
  rw [phi_eq_chainVector]
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

end Submission.Lib.ForrelationSupport
