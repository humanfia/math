import Submission.SieveSelbergVaryingModulus

open scoped BigOperators

namespace Submission.SieveSelbergTransformExpansion

open Finset
open Submission.SieveExpansion
open Submission.SieveSelbergEulerConvolution
open Submission.SieveSelbergNormalization
open Submission.SieveSelbergVaryingModulus

lemma coprimeMoebiusLogTransform_eq_realCoefficientSum
    (scale : ℝ) (bound modulus : ℕ) :
    coprimeMoebiusLogTransform scale bound modulus =
      ∑ value ∈ Icc 1 bound,
        (realCoprimeMoebiusCoefficient modulus value / value) *
          Real.log (scale / value) := by
  rw [coprimeMoebiusLogTransform, coprimeDivisorSupport,
    divisorSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro value hValue
  rw [realCoprimeMoebiusCoefficient_apply]
  by_cases hCoprime : modulus.Coprime value
  · rw [if_pos hCoprime, if_pos hCoprime]
  · rw [if_neg hCoprime, if_neg hCoprime, zero_div, zero_mul]

lemma real_div_nat_mul
    (scale : ℝ) (left right : ℕ) :
    scale / (left * right : ℕ) =
      (scale / left) / right := by
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem coprimeMoebiusLogTransform_mul_squarefree
    {modulus factorsProduct : ℕ}
    (hCoprime : modulus.Coprime factorsProduct)
    (hSquarefree : Squarefree factorsProduct)
    (scale : ℝ) (bound : ℕ) :
    coprimeMoebiusLogTransform scale bound (modulus * factorsProduct) =
      ∑ factor ∈ Icc 1 bound,
        (factoredZetaCoefficient factorsProduct.primeFactors factor / factor) *
          coprimeMoebiusLogTransform (scale / factor)
            (bound / factor) modulus := by
  let leftSupport :=
    (Icc 1 bound).sigma fun value => value.divisorsAntidiagonal
  let rightSupport :=
    (Icc 1 bound).sigma fun factor => Icc 1 (bound / factor)
  let toRight :
      (Sigma fun _ : ℕ => ℕ × ℕ) → (Sigma fun _ : ℕ => ℕ) :=
    fun entry => ⟨entry.2.1, entry.2.2⟩
  let toLeft :
      (Sigma fun _ : ℕ => ℕ) → (Sigma fun _ : ℕ => ℕ × ℕ) :=
    fun entry => ⟨entry.1 * entry.2, (entry.1, entry.2)⟩
  rw [coprimeMoebiusLogTransform_eq_realCoefficientSum]
  calc
    (∑ value ∈ Icc 1 bound,
        (realCoprimeMoebiusCoefficient (modulus * factorsProduct) value /
            value) *
          Real.log (scale / value)) =
      ∑ value ∈ Icc 1 bound,
        ∑ pair ∈ value.divisorsAntidiagonal,
          reciprocalScale
              (factoredZetaCoefficient factorsProduct.primeFactors) pair.1 *
            reciprocalScale (realCoprimeMoebiusCoefficient modulus) pair.2 *
              Real.log (scale / value) := by
        apply Finset.sum_congr rfl
        intro value hValue
        rw [← reciprocalScale_apply,
          ← factoredZeta_mul_realCoprimeMoebiusCoefficient
            hCoprime hSquarefree,
          reciprocalScale_mul, ArithmeticFunction.mul_apply,
          Finset.sum_mul]
    _ = ∑ entry ∈ leftSupport,
        reciprocalScale
            (factoredZetaCoefficient factorsProduct.primeFactors) entry.2.1 *
          reciprocalScale (realCoprimeMoebiusCoefficient modulus) entry.2.2 *
            Real.log (scale / entry.1) := by
      exact Finset.sum_sigma' (Icc 1 bound)
        (fun value => value.divisorsAntidiagonal)
        (fun value pair =>
          reciprocalScale
              (factoredZetaCoefficient factorsProduct.primeFactors) pair.1 *
            reciprocalScale (realCoprimeMoebiusCoefficient modulus) pair.2 *
              Real.log (scale / value))
    _ = ∑ entry ∈ rightSupport,
        reciprocalScale
            (factoredZetaCoefficient factorsProduct.primeFactors) entry.1 *
          (reciprocalScale (realCoprimeMoebiusCoefficient modulus) entry.2 *
            Real.log ((scale / entry.1) / entry.2)) := by
      apply Finset.sum_nbij' toRight toLeft
      · intro entry hEntry
        rw [Finset.mem_sigma] at hEntry ⊢
        have hValue := mem_Icc.mp hEntry.1
        have hPair := Nat.mem_divisorsAntidiagonal.mp hEntry.2
        have hProductNonzero : entry.2.1 * entry.2.2 ≠ 0 := by
          rw [hPair.1]
          exact Nat.ne_of_gt hValue.1
        have hFirstPositive : 0 < entry.2.1 :=
          Nat.pos_of_ne_zero (left_ne_zero_of_mul hProductNonzero)
        have hSecondPositive : 0 < entry.2.2 :=
          Nat.pos_of_ne_zero (right_ne_zero_of_mul hProductNonzero)
        constructor
        · exact mem_Icc.mpr ⟨hFirstPositive,
            (Nat.le_mul_of_pos_right _ hSecondPositive).trans
              (hPair.1.le.trans hValue.2)⟩
        · exact mem_Icc.mpr ⟨hSecondPositive,
            (Nat.le_div_iff_mul_le hFirstPositive).mpr
              (by simpa [Nat.mul_comm] using hPair.1.le.trans hValue.2)⟩
      · intro entry hEntry
        rw [Finset.mem_sigma] at hEntry ⊢
        have hFactor := mem_Icc.mp hEntry.1
        have hValue := mem_Icc.mp hEntry.2
        have hProductPositive : 0 < entry.1 * entry.2 :=
          Nat.mul_pos hFactor.1 hValue.1
        constructor
        · exact mem_Icc.mpr ⟨hProductPositive,
            (by simpa [Nat.mul_comm] using
              (Nat.le_div_iff_mul_le hFactor.1).mp hValue.2)⟩
        · exact Nat.mem_divisorsAntidiagonal.mpr
            ⟨rfl, hProductPositive.ne'⟩
      · intro entry hEntry
        rcases entry with ⟨value, pair⟩
        rcases pair with ⟨factor, remaining⟩
        simp only [toRight, toLeft]
        have hPair := Nat.mem_divisorsAntidiagonal.mp
          (Finset.mem_sigma.mp hEntry).2
        exact Sigma.ext hPair.1 (heq_of_eq rfl)
      · intro entry hEntry
        rcases entry with ⟨factor, remaining⟩
        rfl
      · intro entry hEntry
        have hPair := Nat.mem_divisorsAntidiagonal.mp
          (Finset.mem_sigma.mp hEntry).2
        simp only [toRight]
        rw [← hPair.1, real_div_nat_mul]
        ring
    _ = ∑ factor ∈ Icc 1 bound,
        reciprocalScale
            (factoredZetaCoefficient factorsProduct.primeFactors) factor *
          (∑ value ∈ Icc 1 (bound / factor),
            reciprocalScale (realCoprimeMoebiusCoefficient modulus) value *
              Real.log ((scale / factor) / value)) := by
      exact (Finset.sum_sigma' (Icc 1 bound)
        (fun factor => Icc 1 (bound / factor))
        (fun factor value =>
          reciprocalScale
              (factoredZetaCoefficient factorsProduct.primeFactors) factor *
            (reciprocalScale (realCoprimeMoebiusCoefficient modulus) value *
              Real.log ((scale / factor) / value)))).symm.trans (by
                apply Finset.sum_congr rfl
                intro factor hFactor
                rw [Finset.mul_sum])
    _ = ∑ factor ∈ Icc 1 bound,
        (factoredZetaCoefficient factorsProduct.primeFactors factor / factor) *
          coprimeMoebiusLogTransform (scale / factor)
            (bound / factor) modulus := by
      apply Finset.sum_congr rfl
      intro factor hFactor
      rw [reciprocalScale_apply,
        coprimeMoebiusLogTransform_eq_realCoefficientSum]
      apply congrArg
      apply Finset.sum_congr rfl
      intro value hValue
      rw [reciprocalScale_apply]

theorem coprimeMoebiusLogTransform_mul_squarefree_eq_smoothSum
    {modulus factorsProduct : ℕ}
    (hCoprime : modulus.Coprime factorsProduct)
    (hSquarefree : Squarefree factorsProduct)
    (scale : ℝ) (bound : ℕ) :
    coprimeMoebiusLogTransform scale bound (modulus * factorsProduct) =
      ∑ factor ∈ (Icc 1 bound).filter
          (fun factor => factor ∈
            Nat.factoredNumbers factorsProduct.primeFactors),
        (factor : ℝ)⁻¹ *
          coprimeMoebiusLogTransform (scale / factor)
            (bound / factor) modulus := by
  rw [coprimeMoebiusLogTransform_mul_squarefree
    hCoprime hSquarefree, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro factor hFactor
  rw [factoredZetaCoefficient_apply]
  by_cases hFactored :
      factor ∈ Nat.factoredNumbers factorsProduct.primeFactors
  · simp [hFactored]
  · simp [hFactored]

end Submission.SieveSelbergTransformExpansion
