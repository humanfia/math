import Submission.Helpers
import Mathlib.FieldTheory.Galois.Infinite

open NumberField

namespace Submission.CyclotomicRepresentation

theorem exists_int_polynomial_eval_zeta_eq
    {K : Type*} [Field K] [NumberField K] [alg : Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) :
    ∃ f : Polynomial ℤ, f.natDegree < n.totient ∧
      Polynomial.eval₂ (algebraMap ℤ K) (IsCyclotomicExtension.zeta n ℚ K) f = β := by
  have halg : alg = (DivisionRing.toRatAlgebra : Algebra ℚ K) := Subsingleton.elim _ _
  cases halg
  let ζ : K := IsCyclotomicExtension.zeta n ℚ K
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ K
  let betaO : NumberField.RingOfIntegers K := ⟨β, hβ_int⟩
  obtain ⟨f, hfdeg, hf⟩ := hζ.integralPowerBasis.exists_eq_aeval betaO
  refine ⟨f, ?_, ?_⟩
  · simpa using hfdeg
  · have hval := congrArg (fun x : NumberField.RingOfIntegers K => (x : K)) hf
    have hz : (algebraMap (𝓞 K) K) hζ.toInteger = IsCyclotomicExtension.zeta n ℚ K := rfl
    simp [betaO, hz, Polynomial.aeval_def] at hval
    exact hval.symm

theorem exists_int_polynomial_all_embeddings
    {K : Type*} [Field K] [NumberField K] [alg : Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) :
    ∃ f : Polynomial ℤ, f.natDegree < n.totient ∧
      ∀ σ : K →+* ℂ,
        Polynomial.eval₂ (algebraMap ℤ ℂ) (σ (IsCyclotomicExtension.zeta n ℚ K)) f = σ β := by
  obtain ⟨f, hfdeg, hf⟩ := exists_int_polynomial_eval_zeta_eq n hβ_int
  refine ⟨f, hfdeg, fun σ => ?_⟩
  have hmap := congrArg σ hf
  rw [Polynomial.hom_eval₂] at hmap
  have hcomp : σ.comp (algebraMap ℤ K) = algebraMap ℤ ℂ := by
    ext z
    simp
  rw [hcomp] at hmap
  exact hmap

theorem adjoin_beta_fixingSubgroup_normal
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (β : K) : (IntermediateField.adjoin ℚ {β}).fixingSubgroup.Normal := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  letI : IsMulCommutative (K ≃ₐ[ℚ] K) :=
    isMulCommutative_iff.mpr fun σ τ => Helpers.cyclotomic_aut_comm (K := K) n σ τ
  infer_instance

/-- The coefficient block of `f` whose exponents are congruent to `r` modulo `p`. -/
noncomputable def residuePart {R : Type*} [CommRing R]
    (p r : ℕ) (f : Polynomial R) : Polynomial R :=
  ∑ i ∈ f.support,
    if i % p = r then Polynomial.C (f.coeff i) * Polynomial.X ^ (i / p) else 0

lemma eval_residuePart {R : Type*} [CommRing R]
    (p r : ℕ) (f : Polynomial R) (x : R) :
    (residuePart p r f).eval x =
      ∑ i ∈ f.support, if i % p = r then f.coeff i * x ^ (i / p) else 0 := by
  classical
  rw [residuePart, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i % p = r
  · simp [h]
  · simp [h]

/-- Evaluation after splitting a polynomial into its exponent classes modulo `p`. -/
lemma eval_eq_sum_residuePart {R : Type*} [CommRing R]
    {p : ℕ} (hp : 0 < p) (f : Polynomial R) (x : R) :
    f.eval x =
      ∑ r ∈ Finset.range p, x ^ r * (residuePart p r f).eval (x ^ p) := by
  classical
  calc
    f.eval x = ∑ i ∈ f.support, f.coeff i * x ^ i := by
      conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
      rw [Polynomial.eval_finsetSum]
      simp
    _ = ∑ r ∈ Finset.range p, x ^ r * (residuePart p r f).eval (x ^ p) := by
      simp only [eval_residuePart]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_eq_single (i % p)]
      · rw [if_pos rfl]
        calc
          f.coeff i * x ^ i = f.coeff i * x ^ (i % p + p * (i / p)) := by
            rw [Nat.mod_add_div]
          _ = x ^ (i % p) * (f.coeff i * x ^ (p * (i / p))) := by
            rw [pow_add]
            ring
          _ = x ^ (i % p) * (f.coeff i * (x ^ p) ^ (i / p)) := by
            rw [pow_mul]
      · intro r hr hne
        rw [if_neg hne.symm]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (Nat.mod_lt i hp))).elim

lemma eval₂_residuePart {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p r : ℕ) (f : Polynomial R) (x : S) :
    (residuePart p r f).eval₂ φ x =
      ∑ i ∈ f.support, if i % p = r then φ (f.coeff i) * x ^ (i / p) else 0 := by
  classical
  rw [residuePart, Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i % p = r
  · simp [h]
  · simp [h]

/-- The residue-class decomposition with coefficients mapped to a second ring. -/
lemma eval₂_eq_sum_residuePart {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {p : ℕ} (hp : 0 < p) (f : Polynomial R) (x : S) :
    f.eval₂ φ x =
      ∑ r ∈ Finset.range p, x ^ r * (residuePart p r f).eval₂ φ (x ^ p) := by
  classical
  calc
    f.eval₂ φ x = ∑ i ∈ f.support, φ (f.coeff i) * x ^ i := by
      conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
      rw [Polynomial.eval₂_finsetSum]
      simp
    _ = ∑ r ∈ Finset.range p, x ^ r * (residuePart p r f).eval₂ φ (x ^ p) := by
      simp only [eval₂_residuePart]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_eq_single (i % p)]
      · rw [if_pos rfl]
        calc
          φ (f.coeff i) * x ^ i =
              φ (f.coeff i) * x ^ (i % p + p * (i / p)) := by
            rw [Nat.mod_add_div]
          _ = x ^ (i % p) * (φ (f.coeff i) * x ^ (p * (i / p))) := by
            rw [pow_add]
            ring
          _ = x ^ (i % p) * (φ (f.coeff i) * (x ^ p) ^ (i / p)) := by
            rw [pow_mul]
      · intro r hr hne
        rw [if_neg hne.symm]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (Nat.mod_lt i hp))).elim

lemma isIntegral_eval₂_intPolynomial {A : Type*} [CommRing A] [Algebra ℤ A]
    {x : A} (hx : IsIntegral ℤ x) (f : Polynomial ℤ) :
    IsIntegral ℤ (f.eval₂ (algebraMap ℤ A) x) := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  apply IsIntegral.sum
  intro i hi
  exact isIntegral_algebraMap.mul (hx.pow i)

lemma residuePart_eval₂_isIntegral {A : Type*} [CommRing A] [Algebra ℤ A]
    {x : A} (hx : IsIntegral ℤ x) (p r : ℕ) (f : Polynomial ℤ) :
    IsIntegral ℤ ((residuePart p r f).eval₂ (algebraMap ℤ A) x) :=
  isIntegral_eval₂_intPolynomial hx _

theorem exists_int_polynomial_residue_decomposition
    {K : Type*} [Field K] [NumberField K] [alg : Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) :
    ∃ f : Polynomial ℤ, f.natDegree < n.totient ∧
      ∀ (p : ℕ), 0 < p →
        ∑ r ∈ Finset.range p,
            (IsCyclotomicExtension.zeta n ℚ K) ^ r *
              (residuePart p r f).eval₂ (algebraMap ℤ K)
                ((IsCyclotomicExtension.zeta n ℚ K) ^ p) = β := by
  obtain ⟨f, hfdeg, hf⟩ := exists_int_polynomial_eval_zeta_eq n hβ_int
  refine ⟨f, hfdeg, fun p hp => ?_⟩
  rw [← eval₂_eq_sum_residuePart (algebraMap ℤ K) hp f
    (IsCyclotomicExtension.zeta n ℚ K), hf]

end Submission.CyclotomicRepresentation
