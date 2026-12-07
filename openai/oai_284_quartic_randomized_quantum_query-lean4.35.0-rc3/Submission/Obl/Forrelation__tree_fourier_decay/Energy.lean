import Submission.Obl.Forrelation__tree_fourier_decay.Restrictions

namespace Submission.Obl.Forrelation__tree_fourier_decay

variable {n : ℕ}

/-- A coefficient energy with controlled growth bounds every tree pairing. -/
theorem pairing_sq_le_energy
    (R : (Finset (Fin n) → ℝ) → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hR : ∀ c, 0 ≤ R c)
    (hsingle : ∀ (c : Finset (Fin n) → ℝ) (i : Fin n), (c {i}) ^ 2 ≤ R c)
    (hstep : ∀ (c : Finset (Fin n) → ℝ) (i : Fin n),
      (R (restrictCoeff i false c) + R (restrictCoeff i true c)) / 2 ≤ B * R c)
    (d : ℕ) (T : QueryComplexity.DecisionTree n) (hT : T.depth ≤ d)
    (c : Finset (Fin n) → ℝ) :
    pairing T c ^ 2 ≤ c ∅ ^ 2 + (d : ℝ) * B ^ d * R c := by
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  induction d generalizing T c with
  | zero =>
    cases T with
    | leaf b => cases b <;> simp [pairing_leaf, sq_nonneg]
    | node i T₀ T₁ => simp [QueryComplexity.DecisionTree.depth] at hT
  | succ d ih =>
    cases T with
    | leaf b =>
      have hr : 0 ≤ (d + 1 : ℝ) * B ^ (d + 1) * R c :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hB0 _)) (hR c)
      cases b <;> simp [pairing_leaf] <;> nlinarith [sq_nonneg (c ∅)]
    | node i T₀ T₁ =>
      have ht₀ : (fixTree i false T₀).depth ≤ d :=
        (fixTree_depth _ _ _).trans (by simpa [QueryComplexity.DecisionTree.depth] using
          (le_max_left T₀.depth T₁.depth).trans (Nat.le_of_succ_le_succ hT))
      have ht₁ : (fixTree i true T₁).depth ≤ d :=
        (fixTree_depth _ _ _).trans (by simpa [QueryComplexity.DecisionTree.depth] using
          (le_max_right T₀.depth T₁.depth).trans (Nat.le_of_succ_le_succ hT))
      have h₀ := ih (fixTree i false T₀) ht₀ (restrictCoeff i false c)
      have h₁ := ih (fixTree i true T₁) ht₁ (restrictCoeff i true c)
      have he : ((restrictCoeff i false c) ∅ ^ 2 + (restrictCoeff i true c) ∅ ^ 2) / 2 =
          c ∅ ^ 2 + c {i} ^ 2 := by simp [restrictCoeff, bitSign]; ring
      have hcs := hsingle c i
      have hp : 1 ≤ B ^ (d + 1) := one_le_pow₀ hB
      have hm := mul_le_mul_of_nonneg_left (hstep c i)
        (show 0 ≤ (d : ℝ) * B ^ d by positivity)
      have hsq : ((pairing (fixTree i false T₀) (restrictCoeff i false c) +
            pairing (fixTree i true T₁) (restrictCoeff i true c)) / 2) ^ 2 ≤
          (pairing (fixTree i false T₀) (restrictCoeff i false c) ^ 2 +
            pairing (fixTree i true T₁) (restrictCoeff i true c) ^ 2) / 2 := by
        nlinarith [sq_nonneg (pairing (fixTree i false T₀) (restrictCoeff i false c) -
          pairing (fixTree i true T₁) (restrictCoeff i true c))]
      have hpR := mul_le_mul_of_nonneg_right hp (hR c)
      rw [pairing_node]
      have hpow : B ^ (d + 1) = B ^ d * B := pow_succ _ _
      push_cast
      nlinarith [he, hm, hpR]

end Submission.Obl.Forrelation__tree_fourier_decay
