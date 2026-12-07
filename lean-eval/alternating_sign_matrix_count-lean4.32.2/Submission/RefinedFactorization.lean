import Submission.RefinedIntegrated

namespace Submission.Helpers

open Polynomial

lemma X_pow_dvd_refinedIntegratedPolynomial (n : ℕ) :
    Polynomial.X ^ n ∣ refinedIntegratedPolynomial n := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [coeff_refinedIntegratedPolynomial,
    dif_neg (by omega)]
  norm_num

lemma X_legendreAffine_isCoprime :
    IsCoprime (Polynomial.X : ℚ[X]) legendreAffine := by
  refine ⟨-1, -1, ?_⟩
  unfold legendreAffine
  norm_num

lemma integrated_product_dvd_of_cyclic
    (n : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) ^ n *
          generalizedTriangleCount (n + 1) (rotateBottom bottom)) :
    Polynomial.X ^ n * legendreAffine ^ n ∣
      refinedIntegratedPolynomial n := by
  have hX := X_pow_dvd_refinedIntegratedPolynomial n
  obtain ⟨Q, hQ⟩ := hX
  have hcomp :=
    refinedIntegratedPolynomial_comp_legendreAffine n hcyclic
  have hAffine :
      legendreAffine ^ n ∣ refinedIntegratedPolynomial n := by
    refine ⟨Q.comp legendreAffine, ?_⟩
    calc
      refinedIntegratedPolynomial n =
          (refinedIntegratedPolynomial n).comp
            legendreAffine := hcomp
      _ = (Polynomial.X ^ n * Q).comp
            legendreAffine := by rw [hQ]
      _ = legendreAffine ^ n *
            Q.comp legendreAffine := by simp
  exact (X_legendreAffine_isCoprime.pow).mul_dvd
    (X_pow_dvd_refinedIntegratedPolynomial n) hAffine

lemma integratedProduct_natDegree (n : ℕ) :
    (Polynomial.X ^ n * legendreAffine ^ n).natDegree =
      2 * n := by
  have haffine : legendreAffine ≠ 0 := by
    intro hzero
    have h := congrArg Polynomial.natDegree hzero
    simp at h
  rw [Polynomial.natDegree_mul
    (pow_ne_zero _ Polynomial.X_ne_zero)
    (pow_ne_zero _ haffine),
    Polynomial.natDegree_pow, Polynomial.natDegree_X,
    Polynomial.natDegree_pow, legendreAffine_natDegree]
  omega

lemma refinedIntegrated_coefficient_relation_of_cyclic
    (n : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) ^ n *
          generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (k : ℕ) (hk : k ≤ n) :
    Nat.choose (3 * n) (n + k) *
        topRefinedCount n ⟨k, by omega⟩ =
      Nat.choose (3 * n) n *
        topRefinedCount n ⟨0, by omega⟩ *
          Nat.choose n k := by
  obtain ⟨Q, hQ⟩ :=
    integrated_product_dvd_of_cyclic n hcyclic
  have hQdegree : Q.natDegree = 0 := by
    by_cases hQzero : Q = 0
    · simp [hQzero]
    · have hproduct : Polynomial.X ^ n *
          legendreAffine ^ n ≠ 0 := by
        apply mul_ne_zero
        · exact pow_ne_zero _ Polynomial.X_ne_zero
        · apply pow_ne_zero
          intro hzero
          have h := congrArg Polynomial.natDegree hzero
          simp at h
      have hdegreeEq := congrArg Polynomial.natDegree hQ
      rw [Polynomial.natDegree_mul hproduct hQzero,
        integratedProduct_natDegree] at hdegreeEq
      have hbound :=
        refinedIntegratedPolynomial_natDegree_le n
      omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hQdegree] at hQ
  let c := Q.coeff 0
  have hcoeff (j : ℕ) (hj : j ≤ n) :
      ((refinedIntegratedPolynomial n).coeff (n + j)) =
        ((-1 : ℚ) ^ n * Nat.choose n j) * c := by
    have h := congrArg
      (fun P : ℚ[X] => P.coeff (n + j)) hQ
    change
      (refinedIntegratedPolynomial n).coeff (n + j) =
        (Polynomial.X ^ n * legendreAffine ^ n *
          Polynomial.C c).coeff (n + j) at h
    rw [Polynomial.coeff_mul_C] at h
    have hproductCoeff :
        (Polynomial.X ^ n * legendreAffine ^ n).coeff
            (n + j) =
          (-1 : ℚ) ^ n * Nat.choose n j := by
      rw [show n + j = j + n by omega,
        Polynomial.coeff_X_pow_mul,
        coeff_legendreAffine_pow]
    rw [hproductCoeff] at h
    exact h
  have hkCoeff := hcoeff k hk
  have hzeroCoeff := hcoeff 0 (Nat.zero_le n)
  rw [coeff_refinedIntegratedPolynomial,
    dif_pos (by omega : n ≤ n + k ∧ n + k ≤ 2 * n)] at hkCoeff
  rw [coeff_refinedIntegratedPolynomial,
    dif_pos (by omega : n ≤ n + 0 ∧ n + 0 ≤ 2 * n)] at hzeroCoeff
  have hkIndex :
      (⟨n + k - n, by omega⟩ : Fin (n + 1)) =
        ⟨k, by omega⟩ := by
    apply Fin.ext
    change n + k - n = k
    omega
  have hzeroIndex :
      (⟨n + 0 - n, by omega⟩ : Fin (n + 1)) =
        ⟨0, by omega⟩ := by
    apply Fin.ext
    change n + 0 - n = 0
    omega
  rw [hkIndex] at hkCoeff
  rw [hzeroIndex] at hzeroCoeff
  push_cast at hkCoeff hzeroCoeff
  simp only [Nat.add_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one] at hzeroCoeff
  have hrelationQ :
      (Nat.choose (3 * n) (n + k) : ℚ) *
          topRefinedCount n ⟨k, by omega⟩ =
        ((Nat.choose (3 * n) n : ℚ) *
          topRefinedCount n ⟨0, by omega⟩) *
            Nat.choose n k := by
    calc
      (Nat.choose (3 * n) (n + k) : ℚ) *
            topRefinedCount n ⟨k, by omega⟩ =
          ((-1 : ℚ) ^ n * Nat.choose n k) * c := hkCoeff
      _ = ((Nat.choose (3 * n) n : ℚ) *
            topRefinedCount n ⟨0, by omega⟩) *
              Nat.choose n k := by
        rw [hzeroCoeff]
        ring
  exact_mod_cast hrelationQ

lemma topRefinedCount_adjacent_of_cyclic
    (n : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) ^ n *
          generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (k : Fin n) :
    (k.1 + 1) * (2 * n - k.1) * topRefinedCount n k.succ =
      (n + k.1 + 1) * (n - k.1) *
        topRefinedCount n k.castSucc := by
  let D : ℕ → ℕ := fun j => Nat.choose (3 * n) (n + j)
  let C : ℕ → ℕ := fun j => Nat.choose n j
  let A : (j : ℕ) → j ≤ n → ℕ :=
    fun j hj => topRefinedCount n ⟨j, by omega⟩
  let K := Nat.choose (3 * n) n *
    topRefinedCount n ⟨0, by omega⟩
  have hk : k.1 ≤ n := by omega
  have hks : k.1 + 1 ≤ n := by omega
  have hRk :
      D k.1 * A k.1 hk = K * C k.1 := by
    exact refinedIntegrated_coefficient_relation_of_cyclic
      n hcyclic k.1 hk
  have hRks :
      D (k.1 + 1) * A (k.1 + 1) hks =
        K * C (k.1 + 1) := by
    exact refinedIntegrated_coefficient_relation_of_cyclic
      n hcyclic (k.1 + 1) hks
  have hC :
      (k.1 + 1) * C (k.1 + 1) =
        (n - k.1) * C k.1 := by
    have h := Nat.choose_succ_right_eq n k.1
    simpa [C, mul_comm] using h
  have hD :
      (2 * n - k.1) * D k.1 =
        (n + k.1 + 1) * D (k.1 + 1) := by
    have h := Nat.choose_succ_right_eq (3 * n) (n + k.1)
    rw [show 3 * n - (n + k.1) = 2 * n - k.1 by omega] at h
    simpa [D, Nat.add_assoc, mul_comm] using h.symm
  have hDpos : 0 < D k.1 * D (k.1 + 1) := by
    apply Nat.mul_pos
    · exact Nat.choose_pos (by omega)
    · exact Nat.choose_pos (by omega)
  have hAsucc :
      A (k.1 + 1) hks =
        topRefinedCount n k.succ := by
    dsimp only [A]
    apply congrArg (topRefinedCount n)
    apply Fin.ext
    simp
  have hAcast :
      A k.1 hk =
        topRefinedCount n k.castSucc := by
    dsimp only [A]
    apply congrArg (topRefinedCount n)
    apply Fin.ext
    rfl
  apply Nat.eq_of_mul_eq_mul_right hDpos
  calc
    ((k.1 + 1) * (2 * n - k.1) *
          topRefinedCount n k.succ) *
        (D k.1 * D (k.1 + 1)) =
      (k.1 + 1) * (2 * n - k.1) *
        (D (k.1 + 1) * A (k.1 + 1) hks) * D k.1 := by
          rw [hAsucc]
          ring
    _ = (k.1 + 1) * (2 * n - k.1) *
        (K * C (k.1 + 1)) * D k.1 := by rw [hRks]
    _ = K * ((k.1 + 1) * C (k.1 + 1)) *
        ((2 * n - k.1) * D k.1) := by ring
    _ = K * ((n - k.1) * C k.1) *
        ((n + k.1 + 1) * D (k.1 + 1)) := by
          rw [hC, hD]
    _ = (n + k.1 + 1) * (n - k.1) *
        (D k.1 * A k.1 hk) * D (k.1 + 1) := by
          rw [hRk]
          ring
    _ = ((n + k.1 + 1) * (n - k.1) *
          topRefinedCount n k.castSucc) *
        (D k.1 * D (k.1 + 1)) := by
          rw [hAcast]
          ring

end Submission.Helpers
