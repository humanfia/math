import Submission.RefinedLegendre

open scoped BigOperators

namespace Submission.Helpers

open Polynomial

lemma coeff_refinedIntegratedPolynomial
    (n i : ℕ) :
    (refinedIntegratedPolynomial n).coeff i =
      if h : n ≤ i ∧ i ≤ 2 * n then
        (Nat.choose (3 * n) i *
          topRefinedCount n ⟨i - n, by omega⟩ : ℕ)
      else 0 := by
  classical
  by_cases h : n ≤ i ∧ i ≤ 2 * n
  · rw [dif_pos h]
    let k : Fin (n + 1) := ⟨i - n, by omega⟩
    rw [refinedIntegratedPolynomial, coeff_fintype_sum,
      Fintype.sum_eq_single k]
    · change
        (Polynomial.C
            (((Nat.choose (3 * n) (n + k.1) *
              topRefinedCount n k : ℕ) : ℚ)) *
          Polynomial.X ^ (n + k.1)).coeff i =
            ((Nat.choose (3 * n) i *
              topRefinedCount n k : ℕ) : ℚ)
      rw [Polynomial.coeff_C_mul_X_pow,
        if_pos (by simp [k]; omega)]
      congr 3
      simp [k]
      omega
    · intro j hj
      have hval : n + j.1 ≠ i := by
        intro hji
        apply hj
        apply Fin.ext
        simp [k]
        omega
      rw [Polynomial.coeff_C_mul_X_pow,
        if_neg (Ne.symm hval)]
  · rw [dif_neg h, refinedIntegratedPolynomial,
      coeff_fintype_sum]
    apply Finset.sum_eq_zero
    intro k _
    have hval : n + k.1 ≠ i := by
      intro hki
      apply h
      constructor <;> omega
    rw [Polynomial.coeff_C_mul_X_pow,
      if_neg (Ne.symm hval)]

lemma refinedIntegratedPolynomial_natDegree_le (n : ℕ) :
    (refinedIntegratedPolynomial n).natDegree ≤ 2 * n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_refinedIntegratedPolynomial,
    dif_neg (by omega)]
  norm_num

lemma refinedIntegratedPolynomial_reflect (n : ℕ) :
    (refinedIntegratedPolynomial n).reflect (3 * n) =
      refinedIntegratedPolynomial n := by
  ext i
  rw [Polynomial.coeff_reflect]
  by_cases hi : n ≤ i ∧ i ≤ 2 * n
  · have hiN : i ≤ 3 * n := by omega
    have hrev :
        n ≤ Polynomial.revAt (3 * n) i ∧
          Polynomial.revAt (3 * n) i ≤ 2 * n := by
      rw [Polynomial.revAt_le hiN]
      omega
    rw [coeff_refinedIntegratedPolynomial,
      dif_pos hrev,
      coeff_refinedIntegratedPolynomial,
      dif_pos hi]
    simp only [Polynomial.revAt_le hiN]
    have hchoose :
        Nat.choose (3 * n) (3 * n - i) =
          Nat.choose (3 * n) i :=
      Nat.choose_symm hiN
    rw [hchoose]
    congr 2
    let k : Fin (n + 1) := ⟨i - n, by omega⟩
    have hreflect := topRefinedCount_reflection n k
    have hrevValue :
        k.rev.1 = 3 * n - i - n := by
      simp [k]
      omega
    have hkrev :
        k.rev =
          (⟨3 * n - i - n, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      exact hrevValue
    calc
      topRefinedCount n ⟨3 * n - i - n, by omega⟩ =
          topRefinedCount n k.rev := by rw [hkrev]
      _ = topRefinedCount n k := hreflect.symm
      _ = topRefinedCount n ⟨i - n, by omega⟩ := rfl
  · have hrev :
        ¬(n ≤ Polynomial.revAt (3 * n) i ∧
          Polynomial.revAt (3 * n) i ≤ 2 * n) := by
      by_cases hiN : i ≤ 3 * n
      · rw [Polynomial.revAt_le hiN]
        omega
      · rw [Polynomial.revAt_eq_self_of_lt
          (Nat.lt_of_not_ge hiN)]
        omega
    rw [coeff_refinedIntegratedPolynomial,
      dif_neg hrev,
      coeff_refinedIntegratedPolynomial,
      dif_neg hi]

lemma choose_descFactorial_integrated
    (n i : ℕ) :
    Nat.choose (3 * n) (n + i) *
        (n + i).descFactorial n =
      (3 * n).descFactorial n *
        Nat.choose (2 * n) i := by
  have hchoose :=
    Nat.choose_mul (n := 3 * n) (k := n + i) (s := n)
      (by omega : n ≤ n + i)
  rw [show 3 * n - n = 2 * n by omega,
    show n + i - n = i by omega] at hchoose
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  calc
    Nat.choose (3 * n) (n + i) *
          (Nat.factorial n * Nat.choose (n + i) n) =
        Nat.factorial n * (Nat.choose (3 * n) (n + i) *
          Nat.choose (n + i) n) := by ring
    _ = Nat.factorial n * (Nat.choose (3 * n) n *
          Nat.choose (2 * n) i) := by rw [hchoose]
    _ = (Nat.factorial n * Nat.choose (3 * n) n) *
          Nat.choose (2 * n) i := by ring

lemma iterate_derivative_refinedIntegratedPolynomial
    (n : ℕ) :
    Polynomial.derivative^[n] (refinedIntegratedPolynomial n) =
      (Nat.descFactorial (3 * n) n : ℚ) •
        refinedBinomialPolynomial n := by
  ext i
  rw [Polynomial.coeff_iterate_derivative,
    Polynomial.coeff_smul]
  by_cases hi : i ≤ n
  · rw [coeff_refinedIntegratedPolynomial,
      dif_pos (by omega : n ≤ i + n ∧ i + n ≤ 2 * n),
      coeff_refinedBinomialPolynomial, dif_pos hi]
    rw [nsmul_eq_mul]
    have hfactor := choose_descFactorial_integrated n i
    have hfactorQ :
        (Nat.choose (3 * n) (n + i) : ℚ) *
            (n + i).descFactorial n =
          (Nat.descFactorial (3 * n) n : ℚ) *
            Nat.choose (2 * n) i := by
      have hfactorCast :=
        congrArg (fun x : ℕ => (x : ℚ)) hfactor
      push_cast at hfactorCast
      exact hfactorCast
    have hindex :
        (⟨i + n - n, by omega⟩ : Fin (n + 1)) =
          ⟨i, by omega⟩ := by
      apply Fin.ext
      change i + n - n = i
      omega
    rw [hindex]
    push_cast
    calc
      ((i + n).descFactorial n : ℚ) *
            ((Nat.choose (3 * n) (i + n) : ℚ) *
              topRefinedCount n ⟨i, by omega⟩) =
          ((Nat.choose (3 * n) (n + i) : ℚ) *
            (n + i).descFactorial n) *
              topRefinedCount n ⟨i, by omega⟩ := by
        rw [Nat.add_comm i n]
        ring
      _ = ((Nat.descFactorial (3 * n) n : ℚ) *
            Nat.choose (2 * n) i) *
              topRefinedCount n ⟨i, by omega⟩ := by
        rw [hfactorQ]
      _ = (Nat.descFactorial (3 * n) n : ℚ) *
          ((Nat.choose (2 * n) i : ℚ) *
            topRefinedCount n ⟨i, by omega⟩) := by
        ring
  · rw [coeff_refinedIntegratedPolynomial,
      dif_neg (by omega :
        ¬(n ≤ i + n ∧ i + n ≤ 2 * n)),
      coeff_refinedBinomialPolynomial, dif_neg hi]
    simp

lemma refinedIntegratedPolynomial_derivative_symmetry
    (n : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) ^ n *
          generalizedTriangleCount (n + 1) (rotateBottom bottom)) :
    Polynomial.derivative^[n] (refinedIntegratedPolynomial n) =
      (-1 : ℚ) ^ n •
        (Polynomial.derivative^[n]
          (refinedIntegratedPolynomial n)).comp legendreAffine := by
  let c : ℚ := Nat.descFactorial (3 * n) n
  let s : ℚ := (-1 : ℚ) ^ n
  have hD :=
    iterate_derivative_refinedIntegratedPolynomial n
  have hC :=
    refinedBinomialPolynomial_comp_legendreAffine n hcyclic
  calc
    Polynomial.derivative^[n] (refinedIntegratedPolynomial n) =
        c • refinedBinomialPolynomial n := by
      simpa [c] using hD
    _ = c •
        (s • (refinedBinomialPolynomial n).comp
          legendreAffine) := by
      exact congrArg (fun P : ℚ[X] => c • P) hC
    _ = s •
        (c • refinedBinomialPolynomial n).comp
          legendreAffine := by
      simp [Polynomial.smul_comp, smul_smul, mul_comm]
    _ = s •
        (Polynomial.derivative^[n]
          (refinedIntegratedPolynomial n)).comp
            legendreAffine := by
      exact congrArg
        (fun P : ℚ[X] => s • P.comp legendreAffine) hD.symm

lemma refinedIntegratedPolynomial_comp_legendreAffine
    (n : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) ^ n *
          generalizedTriangleCount (n + 1) (rotateBottom bottom)) :
    refinedIntegratedPolynomial n =
      (refinedIntegratedPolynomial n).comp legendreAffine := by
  apply polynomial_eq_comp_legendreAffine_of_rigid n
  · exact (refinedIntegratedPolynomial_natDegree_le n).trans
      (by omega)
  · exact refinedIntegratedPolynomial_reflect n
  · exact refinedIntegratedPolynomial_derivative_symmetry n hcyclic

end Submission.Helpers
