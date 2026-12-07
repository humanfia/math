import Mathlib
namespace Submission.Obl.Mazur__x13_reduced_value_unit
open UniqueFactorizationMonoid
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
/-- Pair the prime factors, leaving the unit undetermined. -/
theorem associated_square {x : R} (hx : x ≠ 0)
    (he : ∀ q : R, Prime q → q ∣ x → 2 ∣ multiplicity q x) :
    ∃ w : R, Associated (w^2) x := by
  classical
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)
  have h : ∀ q ∈ normalizedFactors x, 2 ∣ (normalizedFactors x).count q := by
    intro q hq
    have hp := prime_of_normalized_factor q hq
    have hm := he q hp (dvd_of_mem_normalizedFactors hq)
    simpa only [multiplicity_eq_count_normalizedFactors hp.irreducible,
      normalize_normalized_factor q hq] using hm
  obtain ⟨s, hs⟩ := Multiset.exists_smul_of_dvd_count _ h
  refine ⟨s.prod, ?_⟩
  simpa only [hs, Multiset.prod_nsmul] using prod_normalizedFactors hx
theorem even_of_product {q x y v : R} (hq : Prime q) (hx : x ≠ 0)
    (hy : ¬ q ∣ y) (he : x*y = v^2) : 2 ∣ multiplicity q x := by
  have hy0 : y ≠ 0 := fun h => hy (h ▸ dvd_zero _)
  have h := congrArg (multiplicity q) he
  rw [multiplicity_mul hq (.of_prime_left hq (mul_ne_zero hx hy0)),
    multiplicity_eq_zero_of_not_dvd hy, add_zero, multiplicity_pow hq] at h
  exact ⟨_, h⟩
/-- If only one prime above p divides an element, and its residue degree is
one, its multiplicity is the multiplicity of p in the absolute norm. -/
theorem even_of_unique_prime [Module.Free ℤ R] [Module.Finite ℤ R]
    {q x : R} (hq : Prime q) (hx : x ≠ 0) (hn : IsSquare (Ideal.span {x}).absNorm)
    {p : ℕ} (hp : p.Prime) (hNp : (Ideal.span {q}).absNorm = p)
    (huniq : ∀ Q : Ideal R, Q.IsMaximal → (p : R) ∈ Q → x ∈ Q → Q = Ideal.span {q}) :
    2 ∣ multiplicity q x := by
  let k := multiplicity q x
  obtain ⟨y, hy, hyq⟩ := (FiniteMultiplicity.of_prime_left hq hx).exists_eq_pow_mul_and_not_dvd
  change x = q^k * y at hy
  let m := (Ideal.span {y}).absNorm
  have hmp : ¬ p ∣ m := by
    intro hd
    obtain ⟨Q, hQ, hQu, hdQ⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp (.span {y}) hd
    have hpmem : (p : R) ∈ Q := by
      have hm : (p : ℤ) ∈ Q.under ℤ := hQu ▸ Ideal.subset_span (by simp)
      exact_mod_cast (show algebraMap ℤ R (p : ℤ) ∈ Q from hm)
    have hyQ : y ∈ Q := (Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_of_dvd hdQ)
    have hxQ : x ∈ Q := hy ▸ Q.mul_mem_left _ hyQ
    rw [huniq Q hQ hpmem hxQ, Ideal.mem_span_singleton] at hyQ
    exact hyq hyQ
  have hN : (Ideal.span {x}).absNorm = p^k*m := by
    conv_lhs => rw [hy, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      map_mul, map_pow, hNp]
  obtain ⟨n, hn⟩ := hn
  have he : p^k*m = n^2 := hN.symm.trans (by simpa only [sq] using hn)
  have hm0 : m ≠ 0 := fun h => hmp (h ▸ dvd_zero _)
  have h := congrArg (multiplicity p) he
  rw [multiplicity_mul hp.prime (.of_prime_left hp.prime (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm0)),
    multiplicity_pow_self_of_prime hp.prime, multiplicity_eq_zero_of_not_dvd hmp,
    add_zero, multiplicity_pow hp.prime] at h
  exact ⟨_, h⟩
end
end Submission.Obl.Mazur__x13_reduced_value_unit
