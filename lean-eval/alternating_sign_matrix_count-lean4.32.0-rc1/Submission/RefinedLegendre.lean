import Submission.RefinedRigidityVanishing

open scoped BigOperators

namespace Submission.Helpers

open Polynomial

noncomputable def refinedBinomialPolynomial (n : ℕ) : ℚ[X] :=
  ∑ k : Fin (n + 1),
    Polynomial.C
        ((Nat.choose (2 * n) k.1 * topRefinedCount n k : ℕ) : ℚ) *
      Polynomial.X ^ k.1

noncomputable def refinedIntegratedPolynomial (n : ℕ) : ℚ[X] :=
  ∑ k : Fin (n + 1),
    Polynomial.C
        ((Nat.choose (3 * n) (n + k.1) *
          topRefinedCount n k : ℕ) : ℚ) *
      Polynomial.X ^ (n + k.1)

lemma coeff_legendreAffine_pow (k i : ℕ) :
    (legendreAffine ^ k).coeff i =
      (-1 : ℚ) ^ k * Nat.choose k i := by
  have haffine :
      legendreAffine =
        Polynomial.C (-1 : ℚ) *
          (Polynomial.X + (1 : ℚ[X])) := by
    unfold legendreAffine
    norm_num
    ring
  rw [haffine, mul_pow]
  rw [← Polynomial.C_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_one_pow]

lemma coeff_fintype_sum
    {ι : Type*} [Fintype ι]
    (P : ι → ℚ[X]) (i : ℕ) :
    (∑ k, P k).coeff i = ∑ k, (P k).coeff i := by
  change
    Polynomial.lcoeff ℚ i (∑ k, P k) =
      ∑ k, Polynomial.lcoeff ℚ i (P k)
  exact map_sum (Polynomial.lcoeff ℚ i) P Finset.univ

lemma coeff_refinedBinomialPolynomial
    (n i : ℕ) :
    (refinedBinomialPolynomial n).coeff i =
      if hi : i ≤ n then
        (Nat.choose (2 * n) i *
          topRefinedCount n ⟨i, by omega⟩ : ℕ)
      else 0 := by
  classical
  by_cases hi : i ≤ n
  · rw [dif_pos hi]
    let ii : Fin (n + 1) := ⟨i, by omega⟩
    rw [refinedBinomialPolynomial, coeff_fintype_sum,
      Fintype.sum_eq_single ii]
    · change
        (Polynomial.C
            (((Nat.choose (2 * n) i *
              topRefinedCount n ii : ℕ) : ℚ)) *
          Polynomial.X ^ i).coeff i =
            ((Nat.choose (2 * n) i *
              topRefinedCount n ii : ℕ) : ℚ)
      rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro k hki
      have hval : k.1 ≠ i := by
        intro h
        apply hki
        apply Fin.ext
        exact h
      rw [Polynomial.coeff_C_mul_X_pow,
        if_neg (Ne.symm hval)]
  · rw [dif_neg hi]
    rw [refinedBinomialPolynomial, coeff_fintype_sum]
    apply Finset.sum_eq_zero
    intro k _
    have hki : k.1 ≠ i := by omega
    rw [Polynomial.coeff_C_mul_X_pow,
      if_neg (Ne.symm hki)]

lemma coeff_refinedBinomialPolynomial_comp_legendreAffine
    (n i : ℕ) :
    ((refinedBinomialPolynomial n).comp legendreAffine).coeff i =
      ∑ k : Fin (n + 1),
        (Nat.choose (2 * n) k.1 : ℚ) *
          topRefinedCount n k *
            ((-1 : ℚ) ^ k.1 * Nat.choose k.1 i) := by
  rw [refinedBinomialPolynomial, Polynomial.sum_comp,
    coeff_fintype_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.mul_X_pow_comp, Polynomial.C_comp,
    Polynomial.coeff_C_mul, coeff_legendreAffine_pow,
    Nat.cast_mul]

lemma refinedBinomialPolynomial_comp_legendreAffine
    (n : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) ^ n *
          generalizedTriangleCount (n + 1) (rotateBottom bottom)) :
    refinedBinomialPolynomial n =
      (-1 : ℚ) ^ n •
        (refinedBinomialPolynomial n).comp legendreAffine := by
  ext i
  rw [Polynomial.coeff_smul,
    coeff_refinedBinomialPolynomial_comp_legendreAffine]
  by_cases hi : i ≤ n
  · rw [coeff_refinedBinomialPolynomial, dif_pos hi]
    have hlinear :=
      topRefinedCount_linear_system_of_cyclic n hcyclic i hi
    have hlinearQ :
        (∑ k : Fin (n + 1),
            (topRefinedCount n k : ℚ) *
              ((-1 : ℚ) ^ (n + k.1) *
                (if i ≤ k.1 then
                  Nat.choose (2 * n - i) (k.1 - i)
                else 0))) =
          topRefinedCount n ⟨i, by omega⟩ := by
      exact_mod_cast hlinear
    push_cast
    calc
      (Nat.choose (2 * n) i : ℚ) *
            (topRefinedCount n ⟨i, by omega⟩ : ℚ) =
          (Nat.choose (2 * n) i : ℚ) *
            ∑ k : Fin (n + 1),
              (topRefinedCount n k : ℚ) *
                ((-1 : ℚ) ^ (n + k.1) *
                  (if i ≤ k.1 then
                    Nat.choose (2 * n - i) (k.1 - i)
                  else 0)) := by
        rw [hlinearQ]
      _ = ∑ k : Fin (n + 1),
          (Nat.choose (2 * n) i : ℚ) *
            ((topRefinedCount n k : ℚ) *
              ((-1 : ℚ) ^ (n + k.1) *
                (if i ≤ k.1 then
                  Nat.choose (2 * n - i) (k.1 - i)
                else 0))) := by
        rw [Finset.mul_sum]
      _ = ∑ k : Fin (n + 1),
          (-1 : ℚ) ^ n *
            ((Nat.choose (2 * n) k.1 : ℚ) *
              topRefinedCount n k *
                ((-1 : ℚ) ^ k.1 * Nat.choose k.1 i)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hik : i ≤ k.1
        · rw [if_pos hik]
          have hchoose :=
            Nat.choose_mul (n := 2 * n) (k := k.1) (s := i) hik
          have hchooseQ :
              (Nat.choose (2 * n) k.1 : ℚ) *
                  Nat.choose k.1 i =
                Nat.choose (2 * n) i *
                  Nat.choose (2 * n - i) (k.1 - i) := by
            exact_mod_cast hchoose
          rw [pow_add]
          calc
            (Nat.choose (2 * n) i : ℚ) *
                ((topRefinedCount n k : ℚ) *
                  (((-1 : ℚ) ^ n * (-1 : ℚ) ^ k.1) *
                    Nat.choose (2 * n - i) (k.1 - i))) =
              (topRefinedCount n k : ℚ) *
                (((-1 : ℚ) ^ n * (-1 : ℚ) ^ k.1) *
                  ((Nat.choose (2 * n) i : ℚ) *
                    Nat.choose (2 * n - i) (k.1 - i))) := by
                ring
            _ = (topRefinedCount n k : ℚ) *
                (((-1 : ℚ) ^ n * (-1 : ℚ) ^ k.1) *
                  ((Nat.choose (2 * n) k.1 : ℚ) *
                    Nat.choose k.1 i)) := by
                rw [← hchooseQ]
            _ = (-1 : ℚ) ^ n *
                ((Nat.choose (2 * n) k.1 : ℚ) *
                  topRefinedCount n k *
                    ((-1 : ℚ) ^ k.1 * Nat.choose k.1 i)) := by
                ring
        · have hik' : k.1 < i := Nat.lt_of_not_ge hik
          rw [if_neg hik, Nat.choose_eq_zero_of_lt hik',
            Nat.cast_zero]
          ring
      _ = (-1 : ℚ) ^ n *
          ∑ k : Fin (n + 1),
            (Nat.choose (2 * n) k.1 : ℚ) *
              topRefinedCount n k *
                ((-1 : ℚ) ^ k.1 * Nat.choose k.1 i) := by
        rw [Finset.mul_sum]
  · rw [coeff_refinedBinomialPolynomial, dif_neg hi]
    simp only [smul_eq_mul]
    apply Eq.symm
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro k _
    have hik : k.1 < i := by omega
    rw [Nat.choose_eq_zero_of_lt hik, Nat.cast_zero]
    ring

end Submission.Helpers
