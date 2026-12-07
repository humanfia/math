import Submission.Degree41BaseScaling

set_option warningAsError false

noncomputable section

open Complex Function UpperHalfPlane
open scoped BigOperators

namespace Degree41Analytic

open Degree41Certificate WeberSystemCertificate

def finiteRootPolynomial (z : ℍ) : Polynomial ℂ :=
  ∏ nu : Fin 41,
    (Polynomial.X - Polynomial.C (rootValue baseState (some nu) z))

theorem rootPolynomial_base_eq (z : ℍ) :
    rootPolynomial baseState z =
      (Polynomial.X - Polynomial.C (rootValue baseState none z)) *
        finiteRootPolynomial z := by
  rw [rootPolynomial, finiteRootPolynomial, Fintype.prod_option]

theorem complexAlternatingSign_eq_neg_one_pow (k : Nat) :
    Degree41TaylorKernel.complexAlternatingSign k = (-1 : ℂ) ^ k := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp [Degree41TaylorKernel.complexAlternatingSign, hk]
  · simp [Degree41TaylorKernel.complexAlternatingSign, hk]

theorem rootMultiset_esymm (k : Nat) (z : ℍ) :
    (((Finset.univ : Finset (Fin 41)).val.map
      (fun nu ↦ rootValue baseState (some nu) z)).esymm k) =
      degree41Lead z ^ k *
        Degree41TaylorKernel.fullElementaryValue k (degree41Cusp z) := by
  have h := Multiset.pow_smul_esymm (degree41Lead z) k
    ((Finset.univ : Finset (Fin 41)).val.map
      (fun nu ↦ Degree41TaylorKernel.fullTranslatedRootValue nu (degree41Cusp z)))
  rw [smul_eq_mul] at h
  rw [Degree41TaylorKernel.fullElementaryValue]
  have hmap :
      (Finset.univ : Finset (Fin 41)).val.map
          (fun nu ↦ rootValue baseState (some nu) z) =
        (((Finset.univ : Finset (Fin 41)).val.map
          (fun nu ↦ Degree41TaylorKernel.fullTranslatedRootValue nu (degree41Cusp z))).map
            (fun x ↦ degree41Lead z • x)) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro nu _hnu
    simp only [Function.comp_apply, smul_eq_mul]
    exact rootValue_base_some_cusp nu z
  rw [hmap]
  exact h.symm

theorem finiteRootPolynomial_coeff_of_le (j : Nat) (z : ℍ) (hj : j ≤ 41) :
    (finiteRootPolynomial z).coeff j =
      degree41Lead z ^ (41 - j) *
        Degree41TaylorKernel.fullTranslationValue j (degree41Cusp z) := by
  rw [finiteRootPolynomial]
  change (((Finset.univ : Finset (Fin 41)).val.map
    (fun nu ↦ Polynomial.X -
      Polynomial.C (rootValue baseState (some nu) z))).prod).coeff j = _
  rw [show (Finset.univ : Finset (Fin 41)).val.map
      (fun nu ↦ Polynomial.X -
        Polynomial.C (rootValue baseState (some nu) z)) =
      (((Finset.univ : Finset (Fin 41)).val.map
        (fun nu ↦ rootValue baseState (some nu) z)).map
          (fun x ↦ Polynomial.X - Polynomial.C x)) by
        rw [Multiset.map_map]
        rfl]
  rw [Multiset.prod_X_sub_C_coeff _ (by simpa using hj)]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin]
  rw [rootMultiset_esymm]
  rw [← complexAlternatingSign_eq_neg_one_pow]
  simp only [Degree41TaylorKernel.fullTranslationValue, ite_eq_left hj]
  ring

theorem finiteRootPolynomial_natDegree (z : ℍ) :
    (finiteRootPolynomial z).natDegree = 41 := by
  calc
    (finiteRootPolynomial z).natDegree =
        (Finset.univ : Finset (Fin 41)).card := by
      unfold finiteRootPolynomial
      exact (Polynomial.natDegree_finsetProd_X_sub_C_eq_card (R := ℂ)
        (Finset.univ : Finset (Fin 41))
        (fun nu ↦ rootValue baseState (some nu) z))
    _ = 41 := by simp

theorem finiteRootPolynomial_coeff (j : Nat) (z : ℍ) :
    (finiteRootPolynomial z).coeff j =
      if j ≤ 41 then
        degree41Lead z ^ (41 - j) *
          Degree41TaylorKernel.fullTranslationValue j (degree41Cusp z)
      else 0 := by
  by_cases hj : j ≤ 41
  · rw [ite_eq_left hj, finiteRootPolynomial_coeff_of_le j z hj]
  · rw [ite_eq_right hj]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [finiteRootPolynomial_natDegree]
      omega)

theorem rootPolynomial_base_coeff (j : Nat) (z : ℍ) :
    (rootPolynomial baseState z).coeff j =
      (if 0 < j then (finiteRootPolynomial z).coeff (j - 1) else 0) -
        rootValue baseState none z * (finiteRootPolynomial z).coeff j := by
  rw [rootPolynomial_base_eq]
  cases j with
  | zero => simp [Polynomial.coeff_mul]
  | succ j =>
      rw [Polynomial.coeff_X_sub_C_mul]
      simp

theorem lead_pow_48_mul_cusp_pow_72 (z : ℍ) :
    degree41Lead z ^ 48 * degree41Cusp z ^ 72 = degree41Cusp z ^ 70 := by
  exact lead_cusp_power_cancel z 48 70 (by norm_num)

theorem baseScale_finite_previous (j : Nat) (z : ℍ)
    (hj0 : 0 < j) (hj42 : j ≤ 42) :
    baseScale j z * (finiteRootPolynomial z).coeff (j - 1) =
      degree41Cusp z ^ 70 *
        Degree41TaylorKernel.fullTranslationValue (j - 1) (degree41Cusp z) := by
  have hjprev : j - 1 ≤ 41 := by omega
  rw [finiteRootPolynomial_coeff_of_le (j - 1) z hjprev]
  have hexp : 41 - (j - 1) = 42 - j := by omega
  rw [hexp]
  have ha : degree41Lead z ^ (j + 6) * degree41Lead z ^ (42 - j) =
      degree41Lead z ^ 48 := by
    rw [← pow_add]
    congr 1
    omega
  calc
    baseScale j z *
        (degree41Lead z ^ (42 - j) *
          Degree41TaylorKernel.fullTranslationValue (j - 1) (degree41Cusp z)) =
      (degree41Lead z ^ 48 * degree41Cusp z ^ 72) *
        Degree41TaylorKernel.fullTranslationValue (j - 1) (degree41Cusp z) := by
          rw [baseScale]
          rw [show degree41Lead z ^ (j + 6) * degree41Cusp z ^ 72 *
              (degree41Lead z ^ (42 - j) *
                Degree41TaylorKernel.fullTranslationValue (j - 1) (degree41Cusp z)) =
              (degree41Lead z ^ (j + 6) * degree41Lead z ^ (42 - j)) *
                degree41Cusp z ^ 72 *
                Degree41TaylorKernel.fullTranslationValue (j - 1) (degree41Cusp z) by ring,
            ha]
    _ = _ := by rw [lead_pow_48_mul_cusp_pow_72]

theorem baseScale_exceptional_finite (j : Nat) (z : ℍ) (hj42 : j ≤ 42) :
    baseScale j z *
        (rootValue baseState none z * (finiteRootPolynomial z).coeff j) =
      Degree41Analytic.oddProduct (degree41Cusp z ^ 1681) *
        Degree41TaylorKernel.fullTranslationValue j (degree41Cusp z) := by
  by_cases hj41 : j ≤ 41
  · rw [finiteRootPolynomial_coeff_of_le j z hj41,
      rootValue_base_none_cusp]
    have ha : degree41Lead z ^ (j + 6) * degree41Lead z ^ 1681 *
        degree41Lead z ^ (41 - j) = degree41Lead z ^ 1728 := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc
      baseScale j z *
          (degree41Lead z ^ 1681 *
              Degree41Analytic.oddProduct (degree41Cusp z ^ 1681) *
            (degree41Lead z ^ (41 - j) *
              Degree41TaylorKernel.fullTranslationValue j (degree41Cusp z))) =
        (degree41Lead z ^ 1728 * degree41Cusp z ^ 72) *
          (Degree41Analytic.oddProduct (degree41Cusp z ^ 1681) *
            Degree41TaylorKernel.fullTranslationValue j (degree41Cusp z)) := by
              rw [baseScale]
              rw [show degree41Lead z ^ (j + 6) * degree41Cusp z ^ 72 *
                    (degree41Lead z ^ 1681 *
                        Degree41Analytic.oddProduct (degree41Cusp z ^ 1681) *
                      (degree41Lead z ^ (41 - j) *
                        Degree41TaylorKernel.fullTranslationValue j (degree41Cusp z))) =
                  (degree41Lead z ^ (j + 6) * degree41Lead z ^ 1681 *
                      degree41Lead z ^ (41 - j)) * degree41Cusp z ^ 72 *
                    (Degree41Analytic.oddProduct (degree41Cusp z ^ 1681) *
                      Degree41TaylorKernel.fullTranslationValue j (degree41Cusp z)) by ring,
                ha]
      _ = _ := by rw [degree41Lead_pow_1728_mul_cusp_pow_72]; simp
  · have hj : j = 42 := by omega
    subst j
    simp [finiteRootPolynomial_coeff,
      Degree41TaylorKernel.fullTranslationValue]

theorem baseScale_rootCoefficient (j : Nat) (z : ℍ) (hj42 : j ≤ 42) :
    baseScale j z * (rootPolynomial baseState z).coeff j =
      Degree41TaylorKernel.fullScaledRootValue j (degree41Cusp z) := by
  rw [rootPolynomial_base_coeff, mul_sub,
    baseScale_exceptional_finite j z hj42]
  by_cases hj0 : 0 < j
  · rw [ite_eq_left hj0, baseScale_finite_previous j z hj0 hj42,
      Degree41TaylorKernel.fullScaledRootValue, ite_eq_left hj0]
    ring
  · rw [ite_eq_right hj0, mul_zero, zero_sub,
      Degree41TaylorKernel.fullScaledRootValue, ite_eq_right hj0]
    ring

theorem baseScale_differenceCoefficient (j : Nat) (z : ℍ) (hj42 : j ≤ 42) :
    baseScale j z * differenceCoefficient j baseState z =
      Degree41TaylorKernel.fullScaledDifferenceValue j (degree41Cusp z) := by
  rw [differenceCoefficient, differencePolynomial, Polynomial.coeff_sub,
    mul_sub, baseScale_candidateCoefficient, baseScale_rootCoefficient j z hj42]
  rfl

end Degree41Analytic
