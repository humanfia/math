import Submission.SieveSelbergTransformExpansion
import Mathlib.NumberTheory.EulerProduct.Basic

open scoped BigOperators Topology

namespace Submission.SieveSelbergSmoothMass

open Finset Filter
open Submission.SieveSelbergNormalization
open Submission.SieveSelbergTransformExpansion

noncomputable def factoredReciprocalMass (factors : Finset ℕ) : ℝ :=
  ∑' value : Nat.factoredNumbers factors, ((value : ℕ) : ℝ)⁻¹

lemma summable_factoredReciprocal (factors : Finset ℕ) :
    Summable fun value : Nat.factoredNumbers factors =>
      ((value : ℕ) : ℝ)⁻¹ := by
  let reciprocal : ℕ → ℝ := fun value => (value : ℝ)⁻¹
  have hOne : reciprocal 1 = 1 := by simp [reciprocal]
  have hMul : ∀ {left right : ℕ}, left.Coprime right →
      reciprocal (left * right) = reciprocal left * reciprocal right := by
    intro left right hCoprime
    simp [reciprocal, mul_comm]
  have hLocal : ∀ {prime : ℕ}, prime.Prime →
      Summable fun exponent : ℕ => ‖reciprocal (prime ^ exponent)‖ := by
    intro prime hPrime
    have hNormInv : ‖(prime : ℝ)⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg prime)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hPrime.one_lt)
    simpa [reciprocal, Nat.cast_pow, inv_pow, norm_pow] using
      (summable_geometric_iff_norm_lt_one.mpr hNormInv)
  exact (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hOne hMul hLocal factors).1.of_norm

theorem factoredReciprocalMass_eq_primeProduct
    (factors : Finset ℕ) (hPrimes : ∀ prime ∈ factors, prime.Prime) :
    factoredReciprocalMass factors =
      ∏ prime ∈ factors, (1 - (prime : ℝ)⁻¹)⁻¹ := by
  let reciprocal : ℕ → ℝ := fun value => (value : ℝ)⁻¹
  have hOne : reciprocal 1 = 1 := by simp [reciprocal]
  have hMul : ∀ {left right : ℕ}, left.Coprime right →
      reciprocal (left * right) = reciprocal left * reciprocal right := by
    intro left right hCoprime
    simp [reciprocal, mul_comm]
  have hLocal : ∀ {prime : ℕ}, prime.Prime →
      Summable fun exponent : ℕ => ‖reciprocal (prime ^ exponent)‖ := by
    intro prime hPrime
    have hNormInv : ‖(prime : ℝ)⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg prime)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hPrime.one_lt)
    simpa [reciprocal, Nat.cast_pow, inv_pow, norm_pow] using
      (summable_geometric_iff_norm_lt_one.mpr hNormInv)
  have hEuler :=
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      hOne hMul hLocal factors).2
  rw [Finset.filter_eq_self.mpr hPrimes] at hEuler
  have hLocalMass : ∀ prime ∈ factors,
      (∑' exponent : ℕ, reciprocal (prime ^ exponent)) =
        (1 - (prime : ℝ)⁻¹)⁻¹ := by
    intro prime hPrime
    have hNormInv : ‖(prime : ℝ)⁻¹‖ < 1 := by
      have hPrimeData := hPrimes prime hPrime
      rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg prime)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hPrimeData.one_lt)
    calc
      (∑' exponent : ℕ, reciprocal (prime ^ exponent)) =
          ∑' exponent : ℕ, ((prime : ℝ)⁻¹) ^ exponent := by
        apply tsum_congr
        intro exponent
        simp [reciprocal, Nat.cast_pow, inv_pow]
      _ = (1 - (prime : ℝ)⁻¹)⁻¹ :=
        tsum_geometric_of_norm_lt_one hNormInv
  rw [factoredReciprocalMass]
  calc
    (∑' value : Nat.factoredNumbers factors,
        ((value : ℕ) : ℝ)⁻¹) =
        ∏ prime ∈ factors,
          ∑' exponent : ℕ, reciprocal (prime ^ exponent) := by
      simpa [reciprocal] using hEuler.tsum_eq
    _ = ∏ prime ∈ factors, (1 - (prime : ℝ)⁻¹)⁻¹ :=
      Finset.prod_congr rfl hLocalMass

lemma real_totient_eq_mul_primeFactors (value : ℕ) :
    (Nat.totient value : ℝ) =
      (value : ℝ) *
        ∏ prime ∈ value.primeFactors, (1 - (prime : ℝ)⁻¹) := by
  have hRational := Nat.totient_eq_mul_prod_factors value
  have hReal := congrArg (algebraMap ℚ ℝ) hRational
  simpa only [map_natCast, map_mul, map_prod, map_sub, map_one,
    map_inv₀] using hReal

theorem factoredReciprocalMass_primeFactors
    {value : ℕ} (hValue : 0 < value) :
    factoredReciprocalMass value.primeFactors =
      (value : ℝ) / Nat.totient value := by
  rw [factoredReciprocalMass_eq_primeProduct value.primeFactors
    (fun prime hPrime => (Nat.mem_primeFactors.mp hPrime).1)]
  have hTotient := real_totient_eq_mul_primeFactors value
  have hValueNe : (value : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hValue.ne'
  have hTotientNe : (Nat.totient value : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hValue))
  have hProductNe :
      (∏ prime ∈ value.primeFactors,
        (1 - (prime : ℝ)⁻¹)) ≠ 0 := by
    intro hProduct
    rw [hProduct, mul_zero] at hTotient
    exact hTotientNe hTotient
  rw [Finset.prod_inv_distrib]
  rw [hTotient]
  field_simp

noncomputable def factoredReciprocalPartialSum
    (bound : ℕ) (factors : Finset ℕ) : ℝ :=
  ∑ value ∈ (Icc 1 bound).filter
      (fun value => value ∈ Nat.factoredNumbers factors),
    (value : ℝ)⁻¹

lemma factoredReciprocalPartialSum_nonnegative
    (bound : ℕ) (factors : Finset ℕ) :
    0 ≤ factoredReciprocalPartialSum bound factors := by
  unfold factoredReciprocalPartialSum
  positivity

lemma factoredReciprocalPartialSum_le_mass
    (bound : ℕ) (factors : Finset ℕ) :
    factoredReciprocalPartialSum bound factors ≤
      factoredReciprocalMass factors := by
  let naturalSupport := (Icc 1 bound).filter
    (fun value => value ∈ Nat.factoredNumbers factors)
  let supportEmbedding : {value // value ∈ naturalSupport} ↪
      Nat.factoredNumbers factors :=
    ⟨fun value =>
      ⟨value, (Finset.mem_filter.mp value.property).2⟩,
      fun left right hEqual => by
        apply Subtype.ext
        exact congrArg (fun value : Nat.factoredNumbers factors =>
          (value : ℕ)) hEqual⟩
  let support : Finset (Nat.factoredNumbers factors) :=
    naturalSupport.attach.map supportEmbedding
  have hRewrite :
      factoredReciprocalPartialSum bound factors =
        ∑ value ∈ support, ((value : ℕ) : ℝ)⁻¹ := by
    unfold factoredReciprocalPartialSum support naturalSupport
    rw [sum_map]
    change (∑ value ∈ (Icc 1 bound).filter
        (fun value => value ∈ Nat.factoredNumbers factors), (value : ℝ)⁻¹) =
      ∑ value ∈ ((Icc 1 bound).filter
        (fun value => value ∈ Nat.factoredNumbers factors)).attach,
          ((value : ℕ) : ℝ)⁻¹
    exact (Finset.sum_attach
      ((Icc 1 bound).filter
        (fun value => value ∈ Nat.factoredNumbers factors))
      (fun value => (value : ℝ)⁻¹)).symm
  rw [hRewrite, factoredReciprocalMass]
  exact (summable_factoredReciprocal factors).sum_le_tsum support
    (fun value hValue => by positivity)

theorem tendsto_factoredReciprocalPartialSum
    (factors : Finset ℕ) :
    Tendsto (fun bound => factoredReciprocalPartialSum bound factors)
      atTop (𝓝 (factoredReciprocalMass factors)) := by
  let reciprocal : ℕ → ℝ := fun value => (value : ℝ)⁻¹
  let restrictedReciprocal : ℕ → ℝ :=
    (Nat.factoredNumbers factors).indicator reciprocal
  have hSummable : Summable restrictedReciprocal := by
    exact summable_subtype_iff_indicator.mp
      (summable_factoredReciprocal factors)
  have hRange := hSummable.hasSum.tendsto_sum_nat
  have hShifted :
      Tendsto
        (fun bound : ℕ =>
          ∑ value ∈ range (bound + 1), restrictedReciprocal value)
        atTop (𝓝 (∑' value : ℕ, restrictedReciprocal value)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 hRange
  have hMass :
      (∑' value : ℕ, restrictedReciprocal value) =
        factoredReciprocalMass factors := by
    unfold factoredReciprocalMass restrictedReciprocal reciprocal
    exact (_root_.tsum_subtype (Nat.factoredNumbers factors)
      (fun value : ℕ => (value : ℝ)⁻¹)).symm
  rw [hMass] at hShifted
  apply hShifted.congr'
  filter_upwards [] with bound
  unfold factoredReciprocalPartialSum restrictedReciprocal reciprocal
  simp_rw [Set.indicator_apply]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext value
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hBound, hFactored⟩
      exact ⟨⟨Nat.pos_of_ne_zero hFactored.1, Nat.le_of_lt_succ hBound⟩,
        hFactored⟩
    · rintro ⟨⟨hPositive, hBound⟩, hFactored⟩
      exact ⟨Nat.lt_succ_of_le hBound, hFactored⟩
  · intro value hValue
    rfl

theorem coprimeMoebiusLogTransform_mul_squarefree_sub_smoothMain
    {modulus factorsProduct : ℕ}
    (hCoprime : modulus.Coprime factorsProduct)
    (hSquarefree : Squarefree factorsProduct)
    (scale : ℝ) (bound : ℕ) :
    coprimeMoebiusLogTransform scale bound (modulus * factorsProduct) -
        ((modulus : ℝ) / Nat.totient modulus) *
          factoredReciprocalPartialSum bound factorsProduct.primeFactors =
      ∑ factor ∈ (Icc 1 bound).filter
          (fun factor => factor ∈
            Nat.factoredNumbers factorsProduct.primeFactors),
        (factor : ℝ)⁻¹ *
          (coprimeMoebiusLogTransform (scale / factor)
              (bound / factor) modulus -
            (modulus : ℝ) / Nat.totient modulus) := by
  rw [coprimeMoebiusLogTransform_mul_squarefree_eq_smoothSum
    hCoprime hSquarefree]
  unfold factoredReciprocalPartialSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro factor hFactor
  ring

theorem abs_coprimeMoebiusLogTransform_mul_squarefree_sub_smoothMain_le
    {modulus factorsProduct : ℕ}
    (hCoprime : modulus.Coprime factorsProduct)
    (hSquarefree : Squarefree factorsProduct)
    (scale : ℝ) (bound : ℕ) :
    |coprimeMoebiusLogTransform scale bound (modulus * factorsProduct) -
        ((modulus : ℝ) / Nat.totient modulus) *
          factoredReciprocalPartialSum bound factorsProduct.primeFactors| ≤
      ∑ factor ∈ (Icc 1 bound).filter
          (fun factor => factor ∈
            Nat.factoredNumbers factorsProduct.primeFactors),
        (factor : ℝ)⁻¹ *
          |coprimeMoebiusLogTransform (scale / factor)
              (bound / factor) modulus -
            (modulus : ℝ) / Nat.totient modulus| := by
  rw [coprimeMoebiusLogTransform_mul_squarefree_sub_smoothMain
    hCoprime hSquarefree]
  calc
    |∑ factor ∈ (Icc 1 bound).filter
          (fun factor => factor ∈
            Nat.factoredNumbers factorsProduct.primeFactors),
        (factor : ℝ)⁻¹ *
          (coprimeMoebiusLogTransform (scale / factor)
              (bound / factor) modulus -
            (modulus : ℝ) / Nat.totient modulus)| ≤
      ∑ factor ∈ (Icc 1 bound).filter
          (fun factor => factor ∈
            Nat.factoredNumbers factorsProduct.primeFactors),
        |(factor : ℝ)⁻¹ *
          (coprimeMoebiusLogTransform (scale / factor)
              (bound / factor) modulus -
            (modulus : ℝ) / Nat.totient modulus)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro factor hFactor
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg factor))]

theorem fixedModulus_mul_factoredReciprocalMass
    {modulus factorsProduct : ℕ}
    (hModulus : 0 < modulus) (hFactors : 0 < factorsProduct)
    (hCoprime : modulus.Coprime factorsProduct) :
    ((modulus : ℝ) / Nat.totient modulus) *
        factoredReciprocalMass factorsProduct.primeFactors =
      ((modulus * factorsProduct : ℕ) : ℝ) /
        Nat.totient (modulus * factorsProduct) := by
  rw [factoredReciprocalMass_primeFactors hFactors,
    Nat.totient_mul hCoprime]
  push_cast
  have hTotientModulus : (Nat.totient modulus : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hModulus))
  have hTotientFactors : (Nat.totient factorsProduct : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hFactors))
  field_simp

end Submission.SieveSelbergSmoothMass
