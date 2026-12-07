import Submission.ChenTheorem.DyadicInterval.UnorderedTripleSequence

set_option autoImplicit false

open Finset
open scoped Classical

namespace Chen.DyadicInterval

/-!
# Primitive-conductor reduction for the switched sequence

For a squarefree ambient modulus, the complementary factor to a primitive
conductor is coprime to that conductor.  A lifted character therefore agrees
with its primitive source precisely on terms coprime to the complementary
factor.  The resulting restriction separates across the grouped pair and the
last prime.
-/

/-- The primitive twist after deleting terms that meet the complementary
ambient-modulus factor. -/
noncomputable def unorderedRestrictedFactorTwist {h : ℕ}
    (x k : ℕ) (ψ : DirichletCharacter ℂ h) : ℂ :=
  ∑ q ∈ unorderedFactorTriples x,
    if (unorderedFactorArgument q).Coprime k then
      ψ (unorderedFactorArgument q)
    else 0

/-- Pointwise description of a primitive character lifted to a squarefree
ambient modulus. -/
theorem primitiveLift_apply_eq_if_coprime_cofactor
    {d : ℕ} [NeZero d]
    (z : Σ h : ↥d.divisors,
      {ψ : DirichletCharacter ℂ h.1 // ψ.IsPrimitive})
    (m : ℕ) :
    Chen.primitiveLift d z m =
      if m.Coprime (d / z.1.1) then z.2.1 m else 0 := by
  have hd : 0 < d := NeZero.pos d
  have hzDvd : z.1.1 ∣ d := Nat.dvd_of_mem_divisors z.1.2
  have hprod : z.1.1 * (d / z.1.1) = d := Nat.mul_div_cancel' hzDvd
  by_cases hmCofactor : m.Coprime (d / z.1.1)
  · rw [ite_eq_left hmCofactor]
    by_cases hmConductor : m.Coprime z.1.1
    · apply Chen.BombieriVinogradov.primitiveLift_apply_of_coprime
      rw [← hprod]
      exact Nat.coprime_mul_iff_right.mpr ⟨hmConductor, hmCofactor⟩
    · have hsourceZero : z.2.1 m = 0 := by
        have hnotIsCoprime :
            ¬IsCoprime (m : ℤ) (z.1.1 : ℤ) := by
          simpa only [Nat.isCoprime_iff_coprime] using hmConductor
        have hz :=
          (DirichletCharacter.apply_eq_zero_iff z.2.1 (m : ℤ)).2
            hnotIsCoprime
        simpa only [Int.cast_natCast] using hz
      have hliftZero : Chen.primitiveLift d z m = 0 := by
        have hmAmbient : ¬m.Coprime d := by
          intro hm
          exact hmConductor
            (by
              rw [← hprod] at hm
              exact (Nat.coprime_mul_iff_right.mp hm).1)
        have hnotIsCoprime : ¬IsCoprime (m : ℤ) (d : ℤ) := by
          simpa only [Nat.isCoprime_iff_coprime] using hmAmbient
        have hz :=
          (DirichletCharacter.apply_eq_zero_iff
            (Chen.primitiveLift d z) (m : ℤ)).2 hnotIsCoprime
        simpa only [Int.cast_natCast] using hz
      rw [hliftZero, hsourceZero]
  · rw [ite_eq_right hmCofactor]
    have hmAmbient : ¬m.Coprime d := by
      intro hm
      apply hmCofactor
      rw [← hprod] at hm
      exact (Nat.coprime_mul_iff_right.mp hm).2
    have hnotIsCoprime : ¬IsCoprime (m : ℤ) (d : ℤ) := by
      simpa only [Nat.isCoprime_iff_coprime] using hmAmbient
    have hz :=
      (DirichletCharacter.apply_eq_zero_iff
        (Chen.primitiveLift d z) (m : ℤ)).2 hnotIsCoprime
    simpa only [Int.cast_natCast] using hz

/-- Exact conductor reduction of the ambient switched twist. -/
theorem unorderedFactorTwist_primitiveLift_eq_restricted
    {d : ℕ} [NeZero d]
    (x : ℕ)
    (z : Σ h : ↥d.divisors,
      {ψ : DirichletCharacter ℂ h.1 // ψ.IsPrimitive}) :
    unorderedFactorTwist x (Chen.primitiveLift d z) =
      unorderedRestrictedFactorTwist x (d / z.1.1) z.2.1 := by
  unfold unorderedFactorTwist unorderedRestrictedFactorTwist
  apply Finset.sum_congr rfl
  intro q hq
  exact primitiveLift_apply_eq_if_coprime_cofactor
    z (unorderedFactorArgument q)

/-- Pair coefficient after deleting prime pairs that meet a complementary
ambient-modulus factor. -/
noncomputable def unorderedRestrictedPairCoefficient
    (x k u : ℕ) : ℂ :=
  if u.Coprime k then unorderedPairCoefficient x u else 0

/-- Last-prime coefficient after the same coprimality restriction. -/
noncomputable def unorderedRestrictedLastCoefficient
    (x k n : ℕ) : ℂ :=
  if n.Coprime k then unorderedLastPrimeCoefficient x n else 0

theorem unorderedFirstPair_fst_lt_snd
    {x : ℕ} {q : ℕ × ℕ} (hq : q ∈ unorderedFirstPairs x) :
    q.1 < q.2 := by
  rcases (Finset.mem_filter.mp hq).2 with
    ⟨_hqPrime, _hqPrime', _hqLower, hqUpper, hqLower'⟩
  exact_mod_cast hqUpper.trans_lt hqLower'

/-- The ranges of the two prime factors make their product representation
unique. -/
theorem unorderedFirstPair_product_injective
    {x : ℕ} {q r : ℕ × ℕ}
    (hq : q ∈ unorderedFirstPairs x)
    (hr : r ∈ unorderedFirstPairs x)
    (hprod : q.1 * q.2 = r.1 * r.2) : q = r := by
  rcases (Finset.mem_filter.mp hq).2 with
    ⟨hqPrime, hqPrime', _hqLower, _hqUpper, _hqLower'⟩
  rcases (Finset.mem_filter.mp hr).2 with
    ⟨hrPrime, hrPrime', _hrLower, _hrUpper, _hrLower'⟩
  have hdiv : q.1 ∣ r.1 * r.2 := by
    rw [← hprod]
    exact dvd_mul_right q.1 q.2
  rcases hqPrime.dvd_mul.mp hdiv with hsame | hcross
  · have hfirst : q.1 = r.1 :=
      (Nat.prime_dvd_prime_iff_eq hqPrime hrPrime).mp hsame
    have hsecond : q.2 = r.2 :=
      Nat.mul_left_cancel hqPrime.pos (by simpa only [hfirst] using hprod)
    exact Prod.ext hfirst hsecond
  · have hfirst : q.1 = r.2 :=
      (Nat.prime_dvd_prime_iff_eq hqPrime hrPrime').mp hcross
    have hsecond : q.2 = r.1 :=
      Nat.mul_left_cancel hqPrime.pos (by
        calc
          q.1 * q.2 = r.1 * r.2 := hprod
          _ = q.1 * r.1 := by rw [hfirst]; ring)
    have hqOrder := unorderedFirstPair_fst_lt_snd hq
    have hrOrder := unorderedFirstPair_fst_lt_snd hr
    omega

theorem unorderedPairMultiplicity_le_one (x u : ℕ) :
    unorderedPairMultiplicity x u ≤ 1 := by
  unfold unorderedPairMultiplicity
  rw [Finset.card_le_one_iff]
  intro q r hq hr
  exact unorderedFirstPair_product_injective
    (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1
    ((Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm)

theorem unorderedPairCoefficient_eq_zero_of_le_one
    (x : ℕ) {u : ℕ} (hu : u ≤ 1) :
    unorderedPairCoefficient x u = 0 := by
  unfold unorderedPairCoefficient unorderedPairMultiplicity
  have hempty :
      (unorderedFirstPairs x).filter (fun q => q.1 * q.2 = u) = ∅ := by
    ext q
    constructor
    · intro hqFiltered
      rcases Finset.mem_filter.mp hqFiltered with ⟨hq, hprodEq⟩
      rcases (Finset.mem_filter.mp hq).2 with
        ⟨hqPrime, hqPrime', _hqLower, _hqUpper, _hqLower'⟩
      have hprod : 4 ≤ q.1 * q.2 :=
        Nat.mul_le_mul hqPrime.two_le hqPrime'.two_le
      omega
    · intro hqEmpty
      simp at hqEmpty
  rw [hempty]
  simp

theorem unorderedLastPrimeCoefficient_eq_zero_of_le_one
    (x : ℕ) {n : ℕ} (hn : n ≤ 1) :
    unorderedLastPrimeCoefficient x n = 0 := by
  unfold unorderedLastPrimeCoefficient
  rw [ite_eq_right]
  intro hnMem
  have hnPrime : n.Prime := (Finset.mem_filter.mp hnMem).2.1
  exact (not_le_of_gt hnPrime.one_lt) hn

@[simp] theorem norm_unorderedRestrictedPairCoefficient
    (x k u : ℕ) :
    ‖unorderedRestrictedPairCoefficient x k u‖ =
      if u.Coprime k then unorderedPairMultiplicity x u else 0 := by
  unfold unorderedRestrictedPairCoefficient
  split_ifs <;> simp

@[simp] theorem norm_unorderedRestrictedLastCoefficient
    (x k n : ℕ) :
    ‖unorderedRestrictedLastCoefficient x k n‖ =
      if n.Coprime k ∧ n ∈ unorderedLastPrimes x then 1 else 0 := by
  unfold unorderedRestrictedLastCoefficient
  by_cases hcop : n.Coprime k
  · rw [ite_eq_left hcop, norm_unorderedLastPrimeCoefficient]
    by_cases hn : n ∈ unorderedLastPrimes x <;> simp [hcop, hn]
  · simp [hcop]

/-- The restricted twist is still a separated bilinear sum. -/
theorem unorderedRestrictedFactorTwist_eq_grouped
    {h : ℕ} (x k : ℕ) (ψ : DirichletCharacter ℂ h) :
    unorderedRestrictedFactorTwist x k ψ =
      ∑ u ∈ Icc 1 (x * x),
        ∑ n ∈ unorderedLastPrimes x,
          if u * n ∈ tripleSupport x then
            unorderedRestrictedPairCoefficient x k u *
              unorderedRestrictedLastCoefficient x k n * ψ (u * n)
          else 0 := by
  unfold unorderedRestrictedFactorTwist unorderedFactorTriples
  rw [Finset.sum_filter, Finset.sum_product]
  let F : ℕ → ℂ := fun u =>
    ∑ n ∈ unorderedLastPrimes x,
      if u * n ∈ tripleSupport x then
        if (u * n).Coprime k then ψ (u * n) else 0
      else 0
  have hpair := sum_unorderedFirstPairs_eq_pairCoefficient x F
  have htoF :
      (∑ q ∈ unorderedFirstPairs x,
        ∑ n ∈ unorderedLastPrimes x,
          if unorderedFactorArgument (q, n) ∈ tripleSupport x then
            if (unorderedFactorArgument (q, n)).Coprime k then
              ψ (unorderedFactorArgument (q, n))
            else 0
          else 0) =
        ∑ q ∈ unorderedFirstPairs x, F (q.1 * q.2) := by
    apply Finset.sum_congr rfl
    intro q hq
    simp only [F, unorderedFactorArgument, Nat.cast_mul]
  rw [htoF]
  rw [hpair]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hsupport : u * n ∈ tripleSupport x
  · rw [ite_eq_left hsupport, ite_eq_left hsupport]
    by_cases huCop : u.Coprime k
    · by_cases hnCop : n.Coprime k
      · have hprodCop : (u * n).Coprime k :=
          Nat.coprime_mul_iff_left.mpr ⟨huCop, hnCop⟩
        rw [ite_eq_left hprodCop]
        unfold unorderedRestrictedPairCoefficient
          unorderedRestrictedLastCoefficient unorderedLastPrimeCoefficient
        rw [ite_eq_left huCop, ite_eq_left hnCop, ite_eq_left hn, map_mul]
        ring
      · have hprodCop : ¬(u * n).Coprime k := fun hc =>
          hnCop (Nat.coprime_mul_iff_left.mp hc).2
        rw [ite_eq_right hprodCop]
        unfold unorderedRestrictedPairCoefficient
          unorderedRestrictedLastCoefficient
        rw [ite_eq_left huCop, ite_eq_right hnCop]
        simp
    · have hprodCop : ¬(u * n).Coprime k := fun hc =>
        huCop (Nat.coprime_mul_iff_left.mp hc).1
      rw [ite_eq_right hprodCop]
      unfold unorderedRestrictedPairCoefficient
      rw [ite_eq_right huCop]
      simp
  · rw [ite_eq_right hsupport, ite_eq_right hsupport, mul_zero]

end Chen.DyadicInterval
