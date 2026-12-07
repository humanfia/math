import Submission.ChenTheorem.DyadicInterval.SwitchedSmallConductor

set_option maxRecDepth 4000

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

open Chen.BombieriVinogradov

/-!
# Full switched-distribution assembly

The primitive-conductor character mean is split at a polylogarithmic
threshold.  The small part uses Siegel--Walfisz and the large part uses the
maximal bilinear estimate.  The remaining reciprocal-totient sum costs two
logarithms.
-/

theorem unorderedRestrictedConductorMean_eq_add
    (x k P Q : ℕ) (hPQ : P ≤ Q) :
    unorderedRestrictedConductorMean x k 0 Q =
      unorderedRestrictedConductorMean x k 0 P +
        unorderedRestrictedConductorMean x k P Q := by
  let F : ℕ → ℝ := fun h =>
    (Nat.totient h : ℝ)⁻¹ *
      unorderedRestrictedConductorNormSum x k h
  rw [unorderedRestrictedConductorMean,
    unorderedRestrictedConductorMean,
    unorderedRestrictedConductorMean]
  change (∑ h ∈ Ioc 0 Q, F h) =
    (∑ h ∈ Ioc 0 P, F h) + ∑ h ∈ Ioc P Q, F h
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le P) hPQ]

/-- Any fixed polylogarithmic threshold eventually lies below the sieve
level `x^(4999/10000)`. -/
theorem eventually_bvPolylogCutoff_le_sieveLevel (R : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      bvPolylogCutoff R x ≤ sieveLevel x := by
  have habsorb := Chen.eventually_const_mul_log_pow_le_rpow
    (3 ^ R : ℝ) R (show (0 : ℝ) < 4999 / 10000 by norm_num)
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [habsorb, hlog, eventually_ge_atTop 1] with
      x habsorb hlog hx
  have hcut := bvPolylogCutoff_cast_le R hx hlog
  unfold sieveLevel LinearSieve.powerSieveCutoff
  apply Nat.le_floor
  exact hcut.trans habsorb

/-- For one complementary factor, all primitive conductors up to the sieve
level have arbitrary logarithmic saving, with three spare logarithms for the
outer reciprocal-totient sum. -/
theorem unorderedRestrictedConductorMean_all_bound (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ k : ℕ, 1 ≤ k → k ≤ sieveLevel x →
        unorderedRestrictedConductorMean x k 0 (sieveLevel x) ≤
          C * (x : ℝ) / Real.log (x : ℝ) ^ (A + 3) := by
  let R : ℕ := A + 8
  let K : ℕ := A + 3 + R
  obtain ⟨C, hC, hsmall⟩ :=
    unorderedRestrictedConductorMean_low_bound K R (by
      dsimp only [R]
      omega)
  have hlarge := eventually_unorderedRestrictedConductorMean_high A
  have hcut := eventually_bvPolylogCutoff_le_sieveLevel R
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  refine ⟨C * 3 ^ R + 3,
    add_pos (mul_pos hC (pow_pos (by norm_num) R)) (by norm_num), ?_⟩
  filter_upwards [hsmall, hlarge, hcut, hlog, eventually_ge_atTop 2] with
      x hsmall hlarge hcut hlog hx
  intro k hk hkLevel
  have hxOne : 1 ≤ x := by omega
  have hlogPos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hPcast := bvPolylogCutoff_cast_le R hxOne hlog
  have hsmall' :
      unorderedRestrictedConductorMean x k 0 (bvPolylogCutoff R x) ≤
        (C * 3 ^ R) * (x : ℝ) /
          Real.log (x : ℝ) ^ (A + 3) := by
    calc
      unorderedRestrictedConductorMean x k 0 (bvPolylogCutoff R x) ≤
          C * (bvPolylogCutoff R x : ℝ) * (x : ℝ) /
            Real.log (x : ℝ) ^ K := hsmall k hk hkLevel
      _ ≤ C * (3 ^ R * Real.log (x : ℝ) ^ R) * (x : ℝ) /
            Real.log (x : ℝ) ^ K := by
        gcongr
      _ = (C * 3 ^ R) * (x : ℝ) /
            Real.log (x : ℝ) ^ (A + 3) := by
        dsimp only [K]
        rw [pow_add]
        field_simp [hlogPos.ne']
        ring
  calc
    unorderedRestrictedConductorMean x k 0 (sieveLevel x) =
        unorderedRestrictedConductorMean x k 0 (bvPolylogCutoff R x) +
          unorderedRestrictedConductorMean x k
            (bvPolylogCutoff R x) (sieveLevel x) :=
      unorderedRestrictedConductorMean_eq_add x k
        (bvPolylogCutoff R x) (sieveLevel x) hcut
    _ ≤ (C * 3 ^ R) * (x : ℝ) /
          Real.log (x : ℝ) ^ (A + 3) +
        3 * (x : ℝ) / Real.log (x : ℝ) ^ (A + 3) :=
      add_le_add hsmall' (hlarge k)
    _ = (C * 3 ^ R + 3) * (x : ℝ) /
          Real.log (x : ℝ) ^ (A + 3) := by ring

theorem sieveLevel_one_le' {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ sieveLevel x := by
  unfold sieveLevel LinearSieve.powerSieveCutoff
  apply Nat.le_floor
  simpa only [Nat.cast_one] using
    (Real.one_le_rpow (by exact_mod_cast hx) (by norm_num) :
      (1 : ℝ) ≤ (x : ℝ) ^ ((4999 : ℝ) / 10000))

/-- The entire primitive-source mean is negligible to every logarithmic
order. -/
theorem eventually_unorderedPrimitiveSourceMean_le (A : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      unorderedPrimitiveSourceMean x (sieveLevel x) ≤
        (x : ℝ) / Real.log (x : ℝ) ^ A := by
  obtain ⟨C, hC, hinner⟩ :=
    unorderedRestrictedConductorMean_all_bound A
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  have hconstant : ∀ᶠ x : ℕ in atTop,
      4 * C ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 * C))
  filter_upwards [hinner, hlog, hconstant, eventually_ge_atTop 2] with
      x hinner hlog hconstant hx
  let Q := sieveLevel x
  let B : ℝ := C * (x : ℝ) / Real.log (x : ℝ) ^ (A + 3)
  have hxOne : 1 ≤ x := by omega
  have hQOne : 1 ≤ Q := sieveLevel_one_le' hxOne
  have hQx : Q ≤ x := sieveLevel_le_nat x hxOne
  have hlogPos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hharm : (harmonic Q : ℝ) ≤ 2 * Real.log (x : ℝ) :=
    harmonic_cast_le_two_mul_log Q x hQOne hQx hlog
  have hharmNonneg : 0 ≤ (harmonic Q : ℝ) := by
    rw [← Chen.lemma6_sum_Icc_inv_eq_harmonic]
    positivity
  calc
    unorderedPrimitiveSourceMean x (sieveLevel x) ≤
        ∑ k ∈ Icc 1 Q, (Nat.totient k : ℝ)⁻¹ *
          ∑ h ∈ Icc 1 Q, (Nat.totient h : ℝ)⁻¹ *
            unorderedRestrictedConductorNormSum x k h := by
      simpa only [Q] using
        unorderedPrimitiveSourceMean_le_rectangular x (sieveLevel x)
    _ = ∑ k ∈ Icc 1 Q, (Nat.totient k : ℝ)⁻¹ *
          unorderedRestrictedConductorMean x k 0 Q := by
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
    _ ≤ ∑ k ∈ Icc 1 Q, (Nat.totient k : ℝ)⁻¹ * B := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (hinner k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = reciprocalTotientSum Q * B := by
      rw [reciprocalTotientSum, Finset.sum_mul]
    _ ≤ (harmonic Q : ℝ) ^ 2 * B :=
      mul_le_mul_of_nonneg_right
        (reciprocalTotientSum_le_harmonic_sq Q) hB
    _ ≤ (2 * Real.log (x : ℝ)) ^ 2 * B := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hharmNonneg hharm 2) hB
    _ = 4 * C * (x : ℝ) /
          Real.log (x : ℝ) ^ (A + 1) := by
      dsimp only [B]
      rw [show A + 3 = (A + 1) + 2 by omega, pow_add]
      field_simp [hlogPos.ne']
      ring
    _ ≤ (x : ℝ) / Real.log (x : ℝ) ^ A := by
      rw [div_le_div_iff₀ (pow_pos hlogPos (A + 1))
        (pow_pos hlogPos A)]
      calc
        (4 * C * (x : ℝ)) * Real.log (x : ℝ) ^ A ≤
            Real.log (x : ℝ) * (x : ℝ) *
              Real.log (x : ℝ) ^ A := by
          gcongr
        _ = (x : ℝ) * Real.log (x : ℝ) ^ (A + 1) := by
          rw [pow_succ]
          ring

/-- First assertion of the switched-distribution lemma for the symmetrized
triple sequence. -/
theorem eventually_sum_abs_unorderedFactorRemainder_le (A : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      (∑ d ∈ tripleDistributionModuli x,
        |unorderedFactorRemainder x d|) ≤
          (x : ℝ) / Real.log (x : ℝ) ^ A := by
  filter_upwards [eventually_unorderedPrimitiveSourceMean_le A] with x hx
  have hsubset : tripleDistributionModuli x ⊆ Icc 1 (sieveLevel x) := by
    intro d hd
    have hdData := Finset.mem_filter.mp hd
    have hdRange := Finset.mem_Ico.mp hdData.1
    exact Finset.mem_Icc.mpr ⟨hdRange.1, hdRange.2.le⟩
  have hodd : ∀ d ∈ tripleDistributionModuli x, Odd d := by
    intro d hd
    exact (Finset.mem_filter.mp hd).2.1
  calc
    (∑ d ∈ tripleDistributionModuli x,
        |unorderedFactorRemainder x d|) ≤
        unorderedAllCharacterMean x (sieveLevel x) :=
      sum_abs_unorderedFactorRemainder_le_allCharacterMean
        x (sieveLevel x) (tripleDistributionModuli x) hsubset hodd
    _ = unorderedPrimitiveSourceMean x (sieveLevel x) :=
      unorderedAllCharacterMean_eq_primitiveSourceMean x (sieveLevel x)
    _ ≤ (x : ℝ) / Real.log (x : ℝ) ^ A := hx

/-- Coprimality defect for the symmetrized triple sequence. -/
noncomputable def unorderedFactorCoprimalityDefect (x : ℕ) : ℝ :=
  ∑ d ∈ tripleDistributionModuli x,
    (unorderedFactorMass x - unorderedFactorCoprimeMass x d) /
      (Nat.totient d : ℝ)

theorem unorderedTripleMultiplicity_le_two_mul (x m : ℕ) :
    unorderedTripleMultiplicity x m ≤ 2 * tripleMultiplicity x m := by
  have hsym := unordered_add_diagonal_eq_two_mul_ordered x m
  omega

theorem unorderedFactorMass_sub_coprime_eq (x d : ℕ) :
    unorderedFactorMass x - unorderedFactorCoprimeMass x d =
      ∑ m ∈ tripleSupport x,
        if m.Coprime d then 0 else
          (unorderedTripleMultiplicity x m : ℝ) := by
  rw [unorderedFactorMass_eq, unorderedFactorCoprimeMass_eq,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hcop : m.Coprime d
  · rw [ite_eq_left hcop, ite_eq_left hcop]
    ring
  · rw [ite_eq_right hcop, ite_eq_right hcop]
    ring

theorem unorderedFactorMass_sub_coprime_le_two_mul (x d : ℕ) :
    unorderedFactorMass x - unorderedFactorCoprimeMass x d ≤
      2 * (tripleMass x - tripleCoprimeMass x d) := by
  rw [unorderedFactorMass_sub_coprime_eq, tripleMass_sub_coprime_eq,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  by_cases hcop : m.Coprime d
  · rw [ite_eq_left hcop, ite_eq_left hcop]
    norm_num
  · rw [ite_eq_right hcop, ite_eq_right hcop]
    rw [tripleSequence_of_mem hm]
    exact_mod_cast unorderedTripleMultiplicity_le_two_mul x m

theorem unorderedFactorCoprimalityDefect_le_two_mul (x : ℕ) :
    unorderedFactorCoprimalityDefect x ≤
      2 * tripleCoprimalityDefect x := by
  unfold unorderedFactorCoprimalityDefect tripleCoprimalityDefect
  calc
    (∑ d ∈ tripleDistributionModuli x,
        (unorderedFactorMass x - unorderedFactorCoprimeMass x d) /
          (Nat.totient d : ℝ)) ≤
        ∑ d ∈ tripleDistributionModuli x,
          (2 * (tripleMass x - tripleCoprimeMass x d)) /
            (Nat.totient d : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact div_le_div_of_nonneg_right
        (unorderedFactorMass_sub_coprime_le_two_mul x d)
        (Nat.cast_nonneg _)
    _ = 2 * ∑ d ∈ tripleDistributionModuli x,
          (tripleMass x - tripleCoprimeMass x d) /
            (Nat.totient d : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring

/-- Second assertion of the switched-distribution lemma for the symmetrized
triple sequence. -/
theorem eventually_unorderedFactorCoprimalityDefect_le (A : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      unorderedFactorCoprimalityDefect x ≤
        (x : ℝ) / Real.log (x : ℝ) ^ A := by
  have hordered := eventually_tripleCoprimalityDefect_le (A + 1)
  have hlog : ∀ᶠ x : ℕ in atTop, 2 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  filter_upwards [hordered, hlog, eventually_ge_atTop 2] with
      x hordered hlog hx
  have hlogPos : 0 < Real.log (x : ℝ) := by linarith
  calc
    unorderedFactorCoprimalityDefect x ≤
        2 * tripleCoprimalityDefect x :=
      unorderedFactorCoprimalityDefect_le_two_mul x
    _ ≤ 2 * ((x : ℝ) / Real.log (x : ℝ) ^ (A + 1)) :=
      mul_le_mul_of_nonneg_left hordered (by norm_num)
    _ = (2 * (x : ℝ)) / Real.log (x : ℝ) ^ (A + 1) := by ring
    _ ≤ (x : ℝ) / Real.log (x : ℝ) ^ A := by
      rw [div_le_div_iff₀ (pow_pos hlogPos (A + 1))
        (pow_pos hlogPos A)]
      rw [pow_succ]
      nlinarith [show (0 : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) ^ A by
        positivity]

end Chen.DyadicInterval
