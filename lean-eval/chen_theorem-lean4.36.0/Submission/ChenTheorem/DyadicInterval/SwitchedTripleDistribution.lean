import Submission.ChenTheorem.DyadicInterval.IntervalRosserAsymptotics
import Submission.ChenTheorem.Lemma9.BombieriVinogradov.Maximal
import Submission.ChenTheorem.Lemma9.BombieriVinogradov.Imprimitive
import Submission.ChenTheorem.Lemma9.BombieriVinogradov.SmallConductorEstimate
import Submission.ChenTheorem.Lemma6.DivisorSquareMeanProof

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

/-!
# The switched triple sequence

This file packages the finite sequence in Steps 99--105 of the accepted
argument.  A term records the multiplicity with which an integer in the
shifted dyadic interval is a product of the ordered prime triples introduced
in `ChenWeight`.
-/

/-- The first shifted integer occurring in the dyadic interval. -/
def lowerTripleEndpoint (x : ℕ) : ℕ := lowerEndpoint x + 2

/-- The finite support of the switched triple sequence. -/
def tripleSupport (x : ℕ) : Finset ℕ := Icc (lowerTripleEndpoint x) x

/-- The triple sequence `aₓ(m)`, including its representation multiplicity. -/
noncomputable def tripleSequence (x m : ℕ) : ℕ :=
  if m ∈ tripleSupport x then tripleMultiplicity x m else 0

/-- Total mass `M` of the triple sequence. -/
noncomputable def tripleMass (x : ℕ) : ℝ :=
  ∑ m ∈ tripleSupport x, (tripleSequence x m : ℝ)

/-- The mass `M_d` restricted to integers coprime to `d`. -/
noncomputable def tripleCoprimeMass (x d : ℕ) : ℝ :=
  ∑ m ∈ tripleSupport x,
    if m.Coprime d then (tripleSequence x m : ℝ) else 0

/-- The mass in the residue class `2 (mod d)`. -/
noncomputable def tripleResidueMass (x d : ℕ) : ℝ :=
  ∑ m ∈ tripleSupport x,
    if m ≡ 2 [MOD d] then (tripleSequence x m : ℝ) else 0

/-- The progression remainder used by the upper Rosser sieve. -/
noncomputable def tripleProgressionRemainder (x d : ℕ) : ℝ :=
  tripleResidueMass x d - tripleCoprimeMass x d / (Nat.totient d : ℝ)

@[simp] theorem tripleSequence_of_mem {x m : ℕ} (hm : m ∈ tripleSupport x) :
    tripleSequence x m = tripleMultiplicity x m := by
  simp [tripleSequence, hm]

@[simp] theorem tripleSequence_of_not_mem {x m : ℕ}
    (hm : m ∉ tripleSupport x) : tripleSequence x m = 0 := by
  simp [tripleSequence, hm]

theorem tripleSequence_nonneg (x m : ℕ) : (0 : ℝ) ≤ tripleSequence x m := by
  positivity

theorem tripleMass_nonneg (x : ℕ) : 0 ≤ tripleMass x := by
  unfold tripleMass
  positivity

theorem tripleCoprimeMass_nonneg (x d : ℕ) : 0 ≤ tripleCoprimeMass x d := by
  unfold tripleCoprimeMass
  exact Finset.sum_nonneg fun m _ => by split_ifs <;> positivity

theorem tripleResidueMass_nonneg (x d : ℕ) : 0 ≤ tripleResidueMass x d := by
  unfold tripleResidueMass
  exact Finset.sum_nonneg fun m _ => by split_ifs <;> positivity

theorem tripleMass_eq_sum_multiplicity (x : ℕ) :
    tripleMass x =
      ∑ m ∈ tripleSupport x, (tripleMultiplicity x m : ℝ) := by
  unfold tripleMass
  apply Finset.sum_congr rfl
  intro m hm
  rw [tripleSequence_of_mem hm]

/-- Translation by two identifies the interval supporting `A₃` with the
support of the switched sequence. -/
theorem A₃_eq_sum_tripleSequence {x : ℕ} (hx : 2 ≤ x) :
    A₃ x = ∑ m ∈ tripleSupport x,
      ArithmeticFunction.vonMangoldt (m - 2) * tripleSequence x m := by
  unfold A₃
  rw [tripleSupport, lowerTripleEndpoint]
  refine Finset.sum_bij (fun n _ => n + 2) ?_ ?_ ?_ ?_
  · intro n hn
    have hnData := Finset.mem_Icc.mp hn
    apply Finset.mem_Icc.mpr
    constructor
    · omega
    · calc
        n + 2 ≤ upperEndpoint x + 2 := Nat.add_le_add_right hnData.2 2
        _ = x := upperEndpoint_add_two hx
  · intro a ha b hb hab
    omega
  · intro m hm
    have hmData := Finset.mem_Icc.mp hm
    refine ⟨m - 2, ?_, ?_⟩
    · apply Finset.mem_Icc.mpr
      constructor
      · omega
      · unfold upperEndpoint
        omega
    · omega
  · intro n hn
    have hnData := Finset.mem_Icc.mp hn
    rw [tripleSequence_of_mem]
    · congr 1
    · apply Finset.mem_Icc.mpr
      constructor
      · unfold lowerTripleEndpoint
        omega
      · calc
          n + 2 ≤ upperEndpoint x + 2 := Nat.add_le_add_right hnData.2 2
          _ = x := upperEndpoint_add_two hx

/-- Expanding the residue and coprimality pieces gives the exact remainder
identity used by the sieve in Step 106. -/
theorem tripleResidueMass_eq_main_add_remainder (x d : ℕ) :
    tripleResidueMass x d =
      tripleMass x / (Nat.totient d : ℝ) +
        tripleProgressionRemainder x d +
        (tripleCoprimeMass x d - tripleMass x) /
          (Nat.totient d : ℝ) := by
  unfold tripleProgressionRemainder
  ring

private def tripleDivisorEncoding (q : (ℕ × ℕ) × ℕ) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  ((q.1.1, q.1.2 * q.2), (q.1.2, q.1.1 * q.2))

/-- A triple factorization is encoded by two ordinary divisor pairs.  This
gives the divisor-square majorant needed for all elementary mass estimates. -/
theorem tripleMultiplicity_le_divisor_square (x m : ℕ) :
    tripleMultiplicity x m ≤ m.divisorsAntidiagonal.card ^ 2 := by
  unfold tripleMultiplicity
  calc
    (orderedTriples x m).card ≤
        (m.divisorsAntidiagonal ×ˢ m.divisorsAntidiagonal).card := by
      apply Finset.card_le_card_of_injOn tripleDivisorEncoding
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with
          ⟨hqa, hqb, hqc, _haLower, _haUpper, _hbLower, _hbc, hmEq⟩
        have hm0 : m ≠ 0 := by
          rw [hmEq]
          exact Nat.mul_ne_zero (Nat.mul_ne_zero hqa.ne_zero hqb.ne_zero)
            hqc.ne_zero
        apply Finset.mem_product.mpr
        constructor
        · apply Nat.mem_divisorsAntidiagonal.mpr
          refine ⟨?_, hm0⟩
          change q.1.1 * (q.1.2 * q.2) = m
          simpa [mul_assoc] using hmEq.symm
        · apply Nat.mem_divisorsAntidiagonal.mpr
          refine ⟨?_, hm0⟩
          change q.1.2 * (q.1.1 * q.2) = m
          simpa [mul_left_comm, mul_comm, mul_assoc] using hmEq.symm
      · intro q hq r hr hqr
        rcases q with ⟨⟨a, b⟩, c⟩
        rcases r with ⟨⟨a', b'⟩, c'⟩
        simp only [tripleDivisorEncoding, Prod.mk.injEq] at hqr ⊢
        rcases hqr with ⟨⟨ha, _hbc⟩, hb, hac⟩
        subst a'
        subst b'
        have haPrime := ((Finset.mem_filter.mp hq).2.1)
        have hc : c = c' := Nat.mul_left_cancel haPrime.pos hac
        exact ⟨⟨rfl, rfl⟩, hc⟩
    _ = m.divisorsAntidiagonal.card ^ 2 := by
      rw [Finset.card_product]
      ring

/-- The total switched mass has the standard `x (log x)^3` divisor-square
majorant. -/
theorem tripleMass_le_divisor_square_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      tripleMass x ≤ C * (x : ℝ) * Real.log (x : ℝ) ^ 3 := by
  obtain ⟨C, hC, hmean⟩ := Chen.lemma6_divisorSquareMean
  refine ⟨C, hC, ?_⟩
  intro x hx
  rw [tripleMass_eq_sum_multiplicity]
  calc
    (∑ m ∈ tripleSupport x, (tripleMultiplicity x m : ℝ)) ≤
        ∑ m ∈ tripleSupport x,
          (m.divisorsAntidiagonal.card : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      exact_mod_cast tripleMultiplicity_le_divisor_square x m
    _ ≤ ∑ m ∈ Icc 1 x,
          (m.divisorsAntidiagonal.card : ℝ) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        have hmData := Finset.mem_Icc.mp hm
        exact Finset.mem_Icc.mpr ⟨by
          unfold lowerTripleEndpoint at hmData
          omega, hmData.2⟩
      · intro m hm hnot
        positivity
    _ ≤ C * (x : ℝ) * Real.log (x : ℝ) ^ 3 := hmean x hx

/-- Moduli in the two assertions of the switched-distribution lemma. -/
noncomputable def tripleDistributionModuli (x : ℕ) : Finset ℕ :=
  (Ico 1 (sieveLevel x)).filter fun d => Odd d ∧ Squarefree d

/-- The second, purely coprimality, error in Lemma 29. -/
noncomputable def tripleCoprimalityDefect (x : ℕ) : ℝ :=
  ∑ d ∈ tripleDistributionModuli x,
    (tripleMass x - tripleCoprimeMass x d) / (Nat.totient d : ℝ)

theorem tripleMass_sub_coprime_eq (x d : ℕ) :
    tripleMass x - tripleCoprimeMass x d =
      ∑ m ∈ tripleSupport x,
        if m.Coprime d then 0 else (tripleSequence x m : ℝ) := by
  unfold tripleMass tripleCoprimeMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  split_ifs <;> ring

theorem tripleCoprimalityDefect_eq (x : ℕ) :
    tripleCoprimalityDefect x =
      ∑ m ∈ tripleSupport x, (tripleSequence x m : ℝ) *
        ∑ d ∈ tripleDistributionModuli x,
          if m.Coprime d then 0 else (Nat.totient d : ℝ)⁻¹ := by
  unfold tripleCoprimalityDefect
  simp_rw [tripleMass_sub_coprime_eq, Finset.sum_div, div_eq_mul_inv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs <;> ring

private theorem not_coprime_triple_implies_factor_dvd
    {x m d : ℕ} {q : (ℕ × ℕ) × ℕ}
    (hq : q ∈ orderedTriples x m) (hcop : ¬m.Coprime d) :
    q.1.1 ∣ d ∨ q.1.2 ∣ d ∨ q.2 ∣ d := by
  rcases (Finset.mem_filter.mp hq).2 with
    ⟨hqaPrime, hqbPrime, hqcPrime, _haLower, _haUpper, _hbLower, _hbc, hmEq⟩
  by_contra hnone
  push Not at hnone
  have hqa : q.1.1.Coprime d := hqaPrime.coprime_iff_not_dvd.mpr hnone.1
  have hqb : q.1.2.Coprime d := hqbPrime.coprime_iff_not_dvd.mpr hnone.2.1
  have hqc : q.2.Coprime d := hqcPrime.coprime_iff_not_dvd.mpr hnone.2.2
  apply hcop
  rw [hmEq]
  exact (hqa.mul_left hqb).mul_left hqc

private theorem reciprocalTotientMass_dvd_le
    {R q : ℕ} (hq : q.Prime) :
    (∑ d ∈ Icc 1 R,
        if q ∣ d then (Nat.totient d : ℝ)⁻¹ else 0) ≤
      (2 / (q : ℝ)) * (harmonic R : ℝ) ^ 2 := by
  have hweight :=
    Chen.BombieriVinogradov.primitiveConductorWeight_le_invTotient_mul_harmonic_sq
      R q hq.pos
  have hrewrite :
      (∑ d ∈ Icc 1 R,
          if q ∣ d then (Nat.totient d : ℝ)⁻¹ else 0) =
        Chen.BombieriVinogradov.primitiveConductorWeight R q := by
    unfold Chen.BombieriVinogradov.primitiveConductorWeight
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := by
      have hdOne := (Finset.mem_Icc.mp hd).1
      omega
    simp [Nat.mem_divisors, hd0]
  rw [hrewrite]
  calc
    Chen.BombieriVinogradov.primitiveConductorWeight R q ≤
        (Nat.totient q : ℝ)⁻¹ * (harmonic R : ℝ) ^ 2 := hweight
    _ = (1 / ((q : ℝ) - 1)) * (harmonic R : ℝ) ^ 2 := by
      rw [Nat.totient_prime hq]
      norm_num [Nat.cast_sub hq.one_le]
    _ ≤ (2 / (q : ℝ)) * (harmonic R : ℝ) ^ 2 := by
      have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      have hden : (0 : ℝ) < q - 1 := by linarith
      have hqpos : (0 : ℝ) < q := by positivity
      have hinv : 1 / ((q : ℝ) - 1) ≤ 2 / q := by
        rw [div_le_div_iff₀ hden hqpos]
        linarith
      exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

private theorem triple_factor_reciprocal_le
    {x m : ℕ} {q : (ℕ × ℕ) × ℕ}
    (hx : 1 ≤ x) (hq : q ∈ orderedTriples x m) :
    2 / (q.1.1 : ℝ) + 2 / (q.1.2 : ℝ) + 2 / (q.2 : ℝ) ≤
      6 / (x : ℝ) ^ ((1 : ℝ) / 8) := by
  rcases (Finset.mem_filter.mp hq).2 with
    ⟨_haPrime, _hbPrime, _hcPrime, haLower, haUpper, hbLower, hbc, _hmEq⟩
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hpow : (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 8) := by positivity
  have ha : (x : ℝ) ^ ((1 : ℝ) / 8) < q.1.1 := haLower
  have hab : (x : ℝ) ^ ((1 : ℝ) / 8) < q.1.2 :=
    haLower.trans (haUpper.trans_lt hbLower)
  have hac : (x : ℝ) ^ ((1 : ℝ) / 8) < q.2 :=
    hab.trans_le (by exact_mod_cast hbc)
  have hia : 2 / (q.1.1 : ℝ) ≤ 2 / (x : ℝ) ^ ((1 : ℝ) / 8) := by
    exact div_le_div_of_nonneg_left (by norm_num) hpow ha.le
  have hib : 2 / (q.1.2 : ℝ) ≤ 2 / (x : ℝ) ^ ((1 : ℝ) / 8) := by
    exact div_le_div_of_nonneg_left (by norm_num) hpow hab.le
  have hic : 2 / (q.2 : ℝ) ≤ 2 / (x : ℝ) ^ ((1 : ℝ) / 8) := by
    exact div_le_div_of_nonneg_left (by norm_num) hpow hac.le
  calc
    2 / (q.1.1 : ℝ) + 2 / (q.1.2 : ℝ) + 2 / (q.2 : ℝ) ≤
        2 / (x : ℝ) ^ ((1 : ℝ) / 8) +
          2 / (x : ℝ) ^ ((1 : ℝ) / 8) +
          2 / (x : ℝ) ^ ((1 : ℝ) / 8) := by linarith
    _ = 6 / (x : ℝ) ^ ((1 : ℝ) / 8) := by ring

private theorem noncoprime_reciprocalTotientSum_le
    {x m : ℕ} (hx : 1 ≤ x) (hm : m ∈ tripleSupport x)
    (hmass : 0 < tripleSequence x m) :
    (∑ d ∈ tripleDistributionModuli x,
        if m.Coprime d then 0 else (Nat.totient d : ℝ)⁻¹) ≤
      (6 / (x : ℝ) ^ ((1 : ℝ) / 8)) *
        (harmonic (sieveLevel x) : ℝ) ^ 2 := by
  rw [tripleSequence_of_mem hm] at hmass
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hmass
  rcases (Finset.mem_filter.mp hq).2 with
    ⟨hqaPrime, hqbPrime, hqcPrime, _haLower, _haUpper, _hbLower, _hbc, _hmEq⟩
  calc
    (∑ d ∈ tripleDistributionModuli x,
        if m.Coprime d then 0 else (Nat.totient d : ℝ)⁻¹) ≤
        ∑ d ∈ tripleDistributionModuli x,
          ((if q.1.1 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0) +
            (if q.1.2 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0) +
            (if q.2 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0)) := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases hcop : m.Coprime d
      · rw [ite_eq_left hcop]
        positivity
      · simp only [hcop, ite_false]
        have hqaNonneg : 0 ≤
            (if q.1.1 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0) := by
          split_ifs <;> positivity
        have hqbNonneg : 0 ≤
            (if q.1.2 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0) := by
          split_ifs <;> positivity
        have hqcNonneg : 0 ≤
            (if q.2 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0) := by
          split_ifs <;> positivity
        rcases not_coprime_triple_implies_factor_dvd hq hcop with ha | hb | hc
        · rw [ite_eq_left ha]
          linarith
        · rw [ite_eq_left hb]
          linarith
        · rw [ite_eq_left hc]
          linarith
    _ ≤
        (∑ d ∈ Icc 1 (sieveLevel x),
            if q.1.1 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0) +
          (∑ d ∈ Icc 1 (sieveLevel x),
            if q.1.2 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0) +
          (∑ d ∈ Icc 1 (sieveLevel x),
            if q.2 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hsubset : tripleDistributionModuli x ⊆ Icc 1 (sieveLevel x) := by
        intro d hd
        have hdIco := (Finset.mem_filter.mp hd).1
        simp only [Finset.mem_Ico] at hdIco
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have ha := Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun d hd hnot => by split_ifs <;> positivity :
          ∀ d ∈ Icc 1 (sieveLevel x), d ∉ tripleDistributionModuli x →
            0 ≤ (if q.1.1 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0))
      have hb := Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun d hd hnot => by split_ifs <;> positivity :
          ∀ d ∈ Icc 1 (sieveLevel x), d ∉ tripleDistributionModuli x →
            0 ≤ (if q.1.2 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0))
      have hc := Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun d hd hnot => by split_ifs <;> positivity :
          ∀ d ∈ Icc 1 (sieveLevel x), d ∉ tripleDistributionModuli x →
            0 ≤ (if q.2 ∣ d then (Nat.totient d : ℝ)⁻¹ else 0))
      exact add_le_add (add_le_add ha hb) hc
    _ ≤
        ((2 / (q.1.1 : ℝ)) + (2 / (q.1.2 : ℝ)) + (2 / (q.2 : ℝ))) *
          (harmonic (sieveLevel x) : ℝ) ^ 2 := by
      have ha := reciprocalTotientMass_dvd_le (R := sieveLevel x) hqaPrime
      have hb := reciprocalTotientMass_dvd_le (R := sieveLevel x) hqbPrime
      have hc := reciprocalTotientMass_dvd_le (R := sieveLevel x) hqcPrime
      calc
        _ ≤ (2 / (q.1.1 : ℝ)) * (harmonic (sieveLevel x) : ℝ) ^ 2 +
              (2 / (q.1.2 : ℝ)) * (harmonic (sieveLevel x) : ℝ) ^ 2 +
              (2 / (q.2 : ℝ)) * (harmonic (sieveLevel x) : ℝ) ^ 2 :=
          add_le_add (add_le_add ha hb) hc
        _ = ((2 / (q.1.1 : ℝ)) + (2 / (q.1.2 : ℝ)) +
              (2 / (q.2 : ℝ))) * (harmonic (sieveLevel x) : ℝ) ^ 2 := by ring
    _ ≤ (6 / (x : ℝ) ^ ((1 : ℝ) / 8)) *
          (harmonic (sieveLevel x) : ℝ) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (triple_factor_reciprocal_le hx hq) (sq_nonneg _)

private theorem sieveLevel_one_le {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ sieveLevel x := by
  unfold sieveLevel LinearSieve.powerSieveCutoff
  apply Nat.le_floor
  simpa only [Nat.cast_one] using
    (Real.one_le_rpow (by exact_mod_cast hx) (by norm_num) :
      (1 : ℝ) ≤ (x : ℝ) ^ ((4999 : ℝ) / 10000))

private theorem sieveLevel_le_self {x : ℕ} (hx : 1 ≤ x) :
    sieveLevel x ≤ x := by
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hfloor : (sieveLevel x : ℝ) ≤
      (x : ℝ) ^ ((4999 : ℝ) / 10000) := by
    unfold sieveLevel LinearSieve.powerSieveCutoff
    exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hpow : (x : ℝ) ^ ((4999 : ℝ) / 10000) ≤ x :=
    Real.rpow_le_self_of_one_le hxR (by norm_num)
  exact_mod_cast hfloor.trans hpow

theorem tripleCoprimalityDefect_nonneg (x : ℕ) :
    0 ≤ tripleCoprimalityDefect x := by
  rw [tripleCoprimalityDefect_eq]
  exact Finset.sum_nonneg fun m hm => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun d hd => by split_ifs <;> positivity)

/-- The elementary second assertion in the switched-distribution lemma,
before its fixed power saving is converted into an arbitrary logarithmic
saving. -/
theorem tripleCoprimalityDefect_le_polylog :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      1 ≤ Real.log (x : ℝ) →
        tripleCoprimalityDefect x ≤
          24 * C * (x : ℝ) * Real.log (x : ℝ) ^ 5 /
            (x : ℝ) ^ ((1 : ℝ) / 8) := by
  obtain ⟨C, hC, hmass⟩ := tripleMass_le_divisor_square_mean
  refine ⟨C, hC, ?_⟩
  intro x hx hlog
  have hxOne : 1 ≤ x := by omega
  let F : ℝ := (6 / (x : ℝ) ^ ((1 : ℝ) / 8)) *
    (harmonic (sieveLevel x) : ℝ) ^ 2
  have hF : 0 ≤ F := by
    dsimp only [F]
    positivity
  have hpoint : ∀ m ∈ tripleSupport x,
      (tripleSequence x m : ℝ) *
          (∑ d ∈ tripleDistributionModuli x,
            if m.Coprime d then 0 else (Nat.totient d : ℝ)⁻¹) ≤
        (tripleSequence x m : ℝ) * F := by
    intro m hm
    by_cases hzero : tripleSequence x m = 0
    · simp [hzero]
    · apply mul_le_mul_of_nonneg_left
        (noncoprime_reciprocalTotientSum_le hxOne hm
          (Nat.pos_of_ne_zero hzero))
        (by positivity)
  have hsum : tripleCoprimalityDefect x ≤ tripleMass x * F := by
    rw [tripleCoprimalityDefect_eq]
    calc
      _ ≤ ∑ m ∈ tripleSupport x, (tripleSequence x m : ℝ) * F := by
        exact Finset.sum_le_sum fun m hm => hpoint m hm
      _ = tripleMass x * F := by
        rw [← Finset.sum_mul]
        rfl
  have hharm : (harmonic (sieveLevel x) : ℝ) ≤
      2 * Real.log (x : ℝ) :=
    Chen.BombieriVinogradov.harmonic_cast_le_two_mul_log
      (sieveLevel x) x (sieveLevel_one_le hxOne)
      (sieveLevel_le_self hxOne) hlog
  calc
    tripleCoprimalityDefect x ≤ tripleMass x * F := hsum
    _ ≤ (C * (x : ℝ) * Real.log (x : ℝ) ^ 3) * F := by
      exact mul_le_mul_of_nonneg_right (hmass x hx) hF
    _ ≤ (C * (x : ℝ) * Real.log (x : ℝ) ^ 3) *
        ((6 / (x : ℝ) ^ ((1 : ℝ) / 8)) *
          (2 * Real.log (x : ℝ)) ^ 2) := by
      dsimp only [F]
      have hmainNonneg : 0 ≤
          C * (x : ℝ) * Real.log (x : ℝ) ^ 3 := by positivity
      have hharmNonneg : 0 ≤ (harmonic (sieveLevel x) : ℝ) := by
        exact_mod_cast (show 0 ≤ harmonic (sieveLevel x) by
          rw [harmonic]
          positivity)
      apply mul_le_mul_of_nonneg_left _ hmainNonneg
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ hharmNonneg hharm 2
    _ = 24 * C * (x : ℝ) * Real.log (x : ℝ) ^ 5 /
        (x : ℝ) ^ ((1 : ℝ) / 8) := by ring

/-- The second assertion of Lemma 29 with an arbitrary fixed logarithmic
saving. -/
theorem eventually_tripleCoprimalityDefect_le (A : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      tripleCoprimalityDefect x ≤
        (x : ℝ) / Real.log (x : ℝ) ^ A := by
  obtain ⟨C, hC, hpoly⟩ := tripleCoprimalityDefect_le_polylog
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  have habsorb := Chen.eventually_const_mul_log_pow_le_rpow
    (24 * C) (A + 5) (show (0 : ℝ) < 1 / 8 by norm_num)
  filter_upwards [eventually_ge_atTop 2, hlog, habsorb] with
      x hx hlog habsorb
  have hxpos : (0 : ℝ) < x := by positivity
  have hlogpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hxpowpos : 0 < (x : ℝ) ^ ((1 : ℝ) / 8) :=
    Real.rpow_pos_of_pos hxpos _
  apply (hpoly x hx hlog).trans
  apply (le_div_iff₀ (pow_pos hlogpos A)).2
  calc
    (24 * C * (x : ℝ) * Real.log (x : ℝ) ^ 5 /
          (x : ℝ) ^ ((1 : ℝ) / 8)) * Real.log (x : ℝ) ^ A =
        ((x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 8)) *
          (24 * C * Real.log (x : ℝ) ^ (A + 5)) := by
      rw [pow_add]
      ring
    _ ≤ ((x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 8)) *
          (x : ℝ) ^ ((1 : ℝ) / 8) := by
      exact mul_le_mul_of_nonneg_left habsorb
        (div_nonneg hxpos.le hxpowpos.le)
    _ = (x : ℝ) := by field_simp [hxpowpos.ne']

end Chen.DyadicInterval
