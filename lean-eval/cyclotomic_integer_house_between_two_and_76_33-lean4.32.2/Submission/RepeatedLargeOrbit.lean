import Submission.PhaseGeometry
import Submission.ShiftedSmallHouse

namespace Submission.RepeatedLargeOrbit

open NumberField
open scoped ZMod

lemma star_residueCoeff_eq_neg_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) (r : ZMod p) :
    star (Cassels.residueCoeff p m f ι r) =
      Cassels.residueCoeff p m f ι (-r) := by
  let Φ : ZMod p → ℂ := Cassels.residueCoeff p m f ι
  have hfourier_real (k : ZMod p) :
      star (∑ j : ZMod p,
        AddChar.zmodChar p (Cassels.phaseRoot_isPrimitive p m ι).pow_eq_one
          (-(j * k)) * Φ j) =
        ∑ j : ZMod p,
          AddChar.zmodChar p (Cassels.phaseRoot_isPrimitive p m ι).pow_eq_one
            (-(j * k)) * Φ j := by
    rw [← Cassels.embedding_phaseAut_eq_fourier p m hpm f hβ ι k]
    exact Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield
      hβ_real (ι.comp (Cassels.phaseAut p m hpm (-k).val).toRingHom)
  simpa only [Φ] using Cassels.star_eq_neg_of_zmod_fourier_real
    (Cassels.phaseRoot_isPrimitive p m ι) Φ hfourier_real r

theorem house_le_two_of_support_card_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp_three : 3 ≤ p) (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hcard : (Finset.univ.filter fun r : ZMod p =>
      Cassels.residueBlock (K := K) p m f r ≠ 0).card = 2) :
    house β ≤ 2 := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let z : K := IsCyclotomicExtension.zeta (p * m) ℚ K
  let block : ZMod p → K := Cassels.residueBlock (K := K) p m f
  let weight : ZMod p → K := fun r => z ^ r.val
  let support : Finset (ZMod p) := Finset.univ.filter fun r => block r ≠ 0
  have hp_two : p ≠ 2 := by omega
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp_two
  have hneg (r : ZMod p) : -r ∈ support ↔ r ∈ support := by
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, block]
    exact Cassels.residueBlock_neg_ne_iff_of_real
      p m hpm f hβ hβ_real r
  have hcard' : support.card = 2 := by simpa only [support, block] using hcard
  obtain ⟨r, hr0, hsupport⟩ :=
    Cassels.neg_stable_finset_card_two hp_two support hneg hcard'
  have hrneg : r ≠ -r := by
    intro hr
    have : -r = r := hr.symm
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two r).mp this)
  have houtside (s : ZMod p) (hs : s ∉ support) : block s = 0 := by
    by_contra hblock
    exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblock⟩)
  have hformula : β = ∑ s ∈ support, weight s * block s := by
    rw [← hβ, Cassels.sum_range_eq_sum_zmod]
    change (∑ s : ZMod p, weight s * block s) = _
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s _ hs
    rw [houtside s hs, mul_zero]
  have hweight (s : ZMod p) : IsOfFinOrder (weight s) := by
    exact ((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).isOfFinOrder
      (NeZero.ne (p * m))).pow
  have hblock_house (s : ZMod p) (hs : s ∈ support) (hs0 : s ≠ 0) :
      house (block s) ^ 2 < 2 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ (block s)‖₊)
    have hhouse : house (block s) = ‖σ (block s)‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    let Φ : ZMod p → ℂ := Cassels.residueCoeff p m f σ
    let ω : ℂ := Cassels.phaseRoot p m σ
    have hω : IsPrimitiveRoot ω p := Cassels.phaseRoot_isPrimitive p m σ
    obtain ⟨k, hk⟩ :=
      PhaseGeometry.exists_fourier_pair_norm_ge_seventeen_tenths
        hp_odd hp_three hω s hs0 (Φ s)
    let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hω.pow_eq_one
    have hΦzero (t : ZMod p) (ht : t ∉ support) : Φ t = 0 := by
      dsimp [Φ, Cassels.residueCoeff]
      change σ (z ^ t.val * block t) = 0
      rw [houtside t ht, mul_zero, map_zero]
    have hs_cases : s = r ∨ s = -r := by
      rw [hsupport] at hs
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hs
    have hsum :
        (∑ t : ZMod p, χ (-(t * k)) * Φ t) =
          χ (-(s * k)) * Φ s + χ (-((-s) * k)) * Φ (-s) := by
      calc
        (∑ t : ZMod p, χ (-(t * k)) * Φ t) =
            ∑ t ∈ support, χ (-(t * k)) * Φ t := by
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro t _ ht
              rw [hΦzero t ht, mul_zero]
        _ = χ (-(s * k)) * Φ s + χ (-((-s) * k)) * Φ (-s) := by
          rw [hsupport]
          rcases hs_cases with rfl | hsneg
          · simp [hrneg]
          · rw [hsneg]
            simp [hrneg, add_comm]
    have hstar : star (Φ s) = Φ (-s) := by
      simpa only [Φ] using star_residueCoeff_eq_neg_of_real
        p m hpm f hβ hβ_real σ s
    have hχstar : star (χ (-(s * k))) = χ (-((-s) * k)) := by
      dsimp [χ]
      rw [PeriodEnergy.star_zmodChar hω]
      congr 1
      ring
    have hpair :
        χ (-(s * k)) * Φ s + χ (-((-s) * k)) * Φ (-s) =
          χ (-(s * k)) * Φ s + star (χ (-(s * k)) * Φ s) := by
      rw [← hstar, ← hχstar]
      rw [show star (χ (-(s * k)) * Φ s) =
        star (χ (-(s * k))) * star (Φ s) by
          exact map_mul (starRingEnd ℂ) _ _]
    have hembed := Cassels.embedding_phaseAut_eq_fourier
      p m hpm f hβ σ k
    change σ (Cassels.phaseAut p m hpm (-k).val β) =
      ∑ t : ZMod p, χ (-(t * k)) * Φ t at hembed
    have hnorm_upper :
        ‖χ (-(s * k)) * Φ s + star (χ (-(s * k)) * Φ s)‖ <
          (76 : ℝ) / 33 := by
      rw [← hpair, ← hsum, ← hembed]
      exact (NumberField.norm_embedding_le_house
        (Cassels.phaseAut p m hpm (-k).val β) σ).trans_lt
          (by simpa only [Helpers.house_algEquiv] using hβ_upper)
    have hΦsq : ‖Φ s‖ ^ 2 = ‖σ (block s)‖ ^ 2 := by
      simpa only [Φ, Complex.normSq_eq_norm_sq] using
        Cassels.normSq_residueCoeff p m f σ s
    rw [hhouse]
    have hΦnonneg := norm_nonneg (Φ s)
    have hpairnonneg := norm_nonneg
      (χ (-(s * k)) * Φ s + star (χ (-(s * k)) * Φ s))
    rw [← hΦsq]
    nlinarith
  have hr_mem : r ∈ support := by simp [hsupport]
  have hneg_mem : -r ∈ support := by simp [hsupport]
  have hr_order : IsOfFinOrder (block r) := by
    have hhouse := hblock_house r hr_mem hr0
    let τ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
    have hsqrt_sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hlt : house (block r) < Real.sqrt 2 := by
      nlinarith [NumberField.house_nonneg (block r), Real.sqrt_nonneg 2]
    have hmoment := OrbitMoments.absolute_second_moment_lt_sq_of_house_lt hlt τ
    rw [hsqrt_sq] at hmoment
    rcases Cassels.isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
        (p * m) (Cassels.residueBlock_isIntegral (K := K) p m f r)
        (Finset.mem_filter.mp hr_mem).2 τ hmoment with hroot | htwo
    · exact hroot
    · exact ShortSums.isOfFinOrder_of_isSumOfTwoRootsOfUnity_of_house_sq_lt_two
        (Finset.mem_filter.mp hr_mem).2 htwo hhouse
  have hneg0 : -r ≠ 0 := neg_ne_zero.mpr hr0
  have hneg_order : IsOfFinOrder (block (-r)) := by
    have hhouse := hblock_house (-r) hneg_mem hneg0
    let τ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
    have hsqrt_sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hlt : house (block (-r)) < Real.sqrt 2 := by
      nlinarith [NumberField.house_nonneg (block (-r)), Real.sqrt_nonneg 2]
    have hmoment := OrbitMoments.absolute_second_moment_lt_sq_of_house_lt hlt τ
    rw [hsqrt_sq] at hmoment
    rcases Cassels.isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
        (p * m) (Cassels.residueBlock_isIntegral (K := K) p m f (-r))
        (Finset.mem_filter.mp hneg_mem).2 τ hmoment with hroot | htwo
    · exact hroot
    · exact ShortSums.isOfFinOrder_of_isSumOfTwoRootsOfUnity_of_house_sq_lt_two
        (Finset.mem_filter.mp hneg_mem).2 htwo hhouse
  apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
  refine ⟨weight r * block r, weight (-r) * block (-r),
    (hweight r).mul hr_order, (hweight (-r)).mul hneg_order, ?_⟩
  rw [hformula, hsupport]
  simp [hrneg]

theorem cosine_of_support_card_three
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp_three : 3 ≤ p) (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (hcard : (Finset.univ.filter fun r : ZMod p =>
      Cassels.residueBlock (K := K) p m f r ≠ 0).card = 3) :
    house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let z : K := IsCyclotomicExtension.zeta (p * m) ℚ K
  let block : ZMod p → K := Cassels.residueBlock (K := K) p m f
  let weight : ZMod p → K := fun r => z ^ r.val
  let moment : ZMod p → ℝ := fun r =>
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (block r))‖ ^ 2
  let support : Finset (ZMod p) := Finset.univ.filter fun r => block r ≠ 0
  have hp_two : p ≠ 2 := by omega
  have hneg (r : ZMod p) : -r ∈ support ↔ r ∈ support := by
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, block]
    exact Cassels.residueBlock_neg_ne_iff_of_real p m hpm f hβ hβ_real r
  have hcard' : support.card = 3 := by simpa only [support, block] using hcard
  obtain ⟨r, hr0, hsupport⟩ :=
    Cassels.neg_stable_finset_card_three hp_two support hneg hcard'
  have hrneg : r ≠ -r := by
    intro hr
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two r).mp hr.symm)
  have hzero_mem : (0 : ZMod p) ∈ support := by simp [hsupport]
  have hr_mem : r ∈ support := by simp [hsupport]
  have hneg_mem : -r ∈ support := by simp [hsupport]
  have houtside (s : ZMod p) (hs : s ∉ support) : block s = 0 := by
    by_contra hblock
    exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblock⟩)
  have hformula : β = ∑ s ∈ support, weight s * block s := by
    rw [← hβ, Cassels.sum_range_eq_sum_zmod]
    change (∑ s : ZMod p, weight s * block s) = _
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s _ hs
    rw [houtside s hs, mul_zero]
  have hweight (s : ZMod p) : IsOfFinOrder (weight s) := by
    exact ((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).isOfFinOrder
      (NeZero.ne (p * m))).pow
  have hmoment_neg (s : ZMod p) : moment (-s) = moment s := by
    simpa only [moment, block] using
      Cassels.residueBlock_moment_neg_eq_of_real p m hpm f hβ hβ_real ι s
  have hmoment_total :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 =
        ∑ s : ZMod p, moment s := by
    simpa only [moment, block] using
      Cassels.absolute_moment_eq_sum_residueBlocks p m hpm f hβ ι
  have hsum_support : ∑ s : ZMod p, moment s = ∑ s ∈ support, moment s := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s _ hs
    simp [moment, houtside s hs]
  have heach (s : ZMod p) (hs : s ∈ support) : 1 ≤ moment s := by
    exact OrbitMoments.one_le_absolute_second_moment
      (Cassels.residueBlock_isIntegral (K := K) p m f s)
      (Finset.mem_filter.mp hs).2 ι
  have htotal :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 =
        moment 0 + moment r + moment (-r) := by
    rw [hmoment_total, hsum_support, hsupport]
    have hzero_not : (0 : ZMod p) ∉ ({r, -r} : Finset (ZMod p)) := by
      simp [hr0, Ne.symm hr0]
    rw [Finset.sum_insert hzero_not]
    simp [hrneg]
    ring
  have hr_moment : moment r < (3 : ℝ) / 2 := by
    rw [hmoment_neg] at htotal
    nlinarith [heach 0 hzero_mem]
  have hneg_moment : moment (-r) < (3 : ℝ) / 2 := by
    simpa only [hmoment_neg] using hr_moment
  have hzero_moment : moment 0 < 2 := by
    rw [hmoment_neg] at htotal
    nlinarith [heach r hr_mem]
  have hr_order : IsOfFinOrder (block r) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (p * m)
      (Cassels.residueBlock_isIntegral (K := K) p m f r)
      (Finset.mem_filter.mp hr_mem).2 ι
    simpa only [moment] using hr_moment
  have hneg_order : IsOfFinOrder (block (-r)) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (p * m)
      (Cassels.residueBlock_isIntegral (K := K) p m f (-r))
      (Finset.mem_filter.mp hneg_mem).2 ι
    simpa only [moment] using hneg_moment
  have hterm_r : IsOfFinOrder (weight r * block r) :=
    (hweight r).mul hr_order
  have hterm_neg : IsOfFinOrder (weight (-r) * block (-r)) :=
    (hweight (-r)).mul hneg_order
  have hzero_house : house (block 0) ^ 2 < 2 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ (block 0)‖₊)
    have hhouse : house (block 0) = ‖σ (block 0)‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    let Φ : ZMod p → ℂ := Cassels.residueCoeff p m f σ
    let ω : ℂ := Cassels.phaseRoot p m σ
    have hω : IsPrimitiveRoot ω p := Cassels.phaseRoot_isPrimitive p m σ
    let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hω.pow_eq_one
    have hΦzero (t : ZMod p) (ht : t ∉ support) : Φ t = 0 := by
      dsimp [Φ, Cassels.residueCoeff]
      change σ (z ^ t.val * block t) = 0
      rw [houtside t ht, mul_zero, map_zero]
    have hstar (t : ZMod p) : star (Φ t) = Φ (-t) := by
      simpa only [Φ] using star_residueCoeff_eq_neg_of_real
        p m hpm f hβ hβ_real σ t
    have hphase (k : ZMod p) :
        σ (Cassels.phaseAut p m hpm (-k).val β) =
          Φ 0 + (χ (-(r * k)) * Φ r +
            star (χ (-(r * k)) * Φ r)) := by
      have hembed := Cassels.embedding_phaseAut_eq_fourier p m hpm f hβ σ k
      change σ (Cassels.phaseAut p m hpm (-k).val β) =
        ∑ t : ZMod p, χ (-(t * k)) * Φ t at hembed
      rw [hembed]
      calc
        (∑ t : ZMod p, χ (-(t * k)) * Φ t) =
            ∑ t ∈ support, χ (-(t * k)) * Φ t := by
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro t _ ht
              rw [hΦzero t ht, mul_zero]
        _ = Φ 0 + χ (-(r * k)) * Φ r + χ (-((-r) * k)) * Φ (-r) := by
          rw [hsupport]
          have hzero_not : (0 : ZMod p) ∉ ({r, -r} : Finset (ZMod p)) := by
            simp [hr0, Ne.symm hr0]
          rw [Finset.sum_insert hzero_not]
          simp [hrneg]
          ring
        _ = Φ 0 + (χ (-(r * k)) * Φ r +
            star (χ (-(r * k)) * Φ r)) := by
          have hχstar : star (χ (-(r * k))) = χ (-((-r) * k)) := by
            dsimp [χ]
            rw [PeriodEnergy.star_zmodChar hω]
            congr 1
            ring
          rw [← hstar r, ← hχstar]
          rw [show star (χ (-(r * k)) * Φ r) =
            star (χ (-(r * k))) * star (Φ r) by
              exact map_mul (starRingEnd ℂ) _ _]
          ring
    have hΦr_norm : ‖Φ r‖ = 1 := by
      have hterm : IsOfFinOrder (z ^ r.val * block r) := by
        simpa only [weight] using hterm_r
      obtain ⟨d, hd, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hterm
      have hmap : (σ (z ^ r.val * block r)) ^ d = 1 := by
        rw [← map_pow, hpow, map_one]
      have hnorm := Complex.norm_eq_one_of_pow_eq_one hmap hd.ne'
      change ‖σ (z ^ r.val * block r)‖ = 1
      exact hnorm
    obtain ⟨kpos, hkpos⟩ := PhaseGeometry.exists_fourier_pair_re_ge_one
      hp_three hω r hr0 (Φ r)
    obtain ⟨kneg, hkneg⟩ := PhaseGeometry.exists_fourier_pair_re_ge_one
      hp_three hω r hr0 (-Φ r)
    let pair : ZMod p → ℂ := fun k =>
      χ (-(r * k)) * Φ r + star (χ (-(r * k)) * Φ r)
    have hpair_pos : 1 ≤ (pair kpos).re := by
      simpa only [pair, χ, hΦr_norm] using hkpos
    have hpair_neg : (pair kneg).re ≤ -1 := by
      have hnegpair :
          χ (-(r * kneg)) * (-Φ r) +
              star (χ (-(r * kneg)) * (-Φ r)) = -pair kneg := by
        change χ (-(r * kneg)) * (-Φ r) +
            star (χ (-(r * kneg)) * (-Φ r)) =
          -(χ (-(r * kneg)) * Φ r + star (χ (-(r * kneg)) * Φ r))
        rw [mul_neg]
        rw [show star (-(χ (-(r * kneg)) * Φ r)) =
          -star (χ (-(r * kneg)) * Φ r) by
            exact map_neg (starRingEnd ℂ) _]
        ring
      rw [hnegpair, Complex.neg_re] at hkneg
      have hneg_bound : 1 ≤ -(pair kneg).re := by
        simpa only [norm_neg, hΦr_norm] using hkneg
      linarith
    have hnorm_phase (k : ZMod p) : ‖Φ 0 + pair k‖ < (76 : ℝ) / 33 := by
      rw [← hphase]
      exact (NumberField.norm_embedding_le_house
        (Cassels.phaseAut p m hpm (-k).val β) σ).trans_lt
          (by simpa only [Helpers.house_algEquiv] using hβ_bounds.2)
    have hre_le_norm (w : ℂ) : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have hupper : (Φ 0).re < (43 : ℝ) / 33 := by
      have habs := hre_le_norm (Φ 0 + pair kpos)
      have hnorm := hnorm_phase kpos
      have hsum_upper : (Φ 0 + pair kpos).re < (76 : ℝ) / 33 :=
        (le_trans (le_abs_self _) habs).trans_lt hnorm
      simp only [Complex.add_re] at hsum_upper
      nlinarith
    have hlower : -(43 : ℝ) / 33 < (Φ 0).re := by
      have habs := hre_le_norm (Φ 0 + pair kneg)
      have hnorm := hnorm_phase kneg
      have hneg_sum_lt : -(Φ 0 + pair kneg).re < (76 : ℝ) / 33 :=
        (le_trans (neg_le_abs _) habs).trans_lt hnorm
      simp only [Complex.add_re] at hneg_sum_lt
      nlinarith
    have hΦ0im : (Φ 0).im = 0 := by
      have hs := congrArg Complex.im (hstar 0)
      simp only [neg_zero] at hs
      change -(Φ 0).im = (Φ 0).im at hs
      linarith
    have hΦ0sq : ‖Φ 0‖ ^ 2 = (Φ 0).re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hΦ0im]
      ring
    have hcoeff_sq : ‖Φ 0‖ ^ 2 = ‖σ (block 0)‖ ^ 2 := by
      simpa only [Φ, Complex.normSq_eq_norm_sq] using
        Cassels.normSq_residueCoeff p m f σ 0
    rw [hhouse, ← hcoeff_sq, hΦ0sq]
    nlinarith
  have hzero_order : IsOfFinOrder (block 0) := by
    rcases Cassels.isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
        (p * m) (Cassels.residueBlock_isIntegral (K := K) p m f 0)
        (Finset.mem_filter.mp hzero_mem).2 ι
        (by simpa only [moment] using hzero_moment) with hroot | htwo
    · exact hroot
    · exact ShortSums.isOfFinOrder_of_isSumOfTwoRootsOfUnity_of_house_sq_lt_two
        (Finset.mem_filter.mp hzero_mem).2 htwo hzero_house
  have hzero_real : star (ι (block 0)) = ι (block 0) := by
    have hs := star_residueCoeff_eq_neg_of_real
      p m hpm f hβ hβ_real ι 0
    change star (ι (Cassels.residueBlock (K := K) p m f 0)) =
      ι (Cassels.residueBlock (K := K) p m f 0)
    simpa only [Cassels.residueCoeff, Cassels.residueBlock, ZMod.val_zero,
      pow_zero, one_mul, neg_zero] using hs
  have hzero_sign : block 0 = 1 ∨ block 0 = -1 :=
    ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
      ι hzero_order hzero_real
  have hpair_sum : Cassels.IsSumOfTwoRootsOfUnity (β - block 0) := by
    refine ⟨weight r * block r, weight (-r) * block (-r),
      hterm_r, hterm_neg, ?_⟩
    rw [hformula, hsupport]
    have hzero_not : (0 : ZMod p) ∉ ({r, -r} : Finset (ZMod p)) := by
      simp [hr0, Ne.symm hr0]
    rw [Finset.sum_insert hzero_not]
    simp [hrneg, weight, block]
  apply ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
    hβ_int hβ_real hβ_bounds
  rcases hzero_sign with hzero | hzero
  · left
    simpa only [hzero] using Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
      hpair_sum
  · right
    have : β + 1 = β - block 0 := by rw [hzero]; ring
    rw [this]
    exact Cassels.house_le_two_of_isSumOfTwoRootsOfUnity hpair_sum

theorem repeated_odd_prime_step
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp_three : 3 ≤ p) (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4) :
    β ∈ Cassels.lowerCyclotomicField (K := K) p m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  classical
  let block : ZMod p → K := Cassels.residueBlock (K := K) p m f
  let support : Finset (ZMod p) := Finset.univ.filter fun r => block r ≠ 0
  have hsparse : support.Nonempty ∧ support.card ≤ 3 := by
    simpa only [support, block] using
      Cassels.repeated_support_nonempty_and_card_le_three_of_moment_lt_four
        p m hpm f hβ hβ_ne ι hM
  have hcases : support.card = 1 ∨ support.card = 2 ∨ support.card = 3 := by
    have hpos : 0 < support.card := Finset.card_pos.mpr hsparse.1
    omega
  rcases hcases with hone | htwo | hthree
  · left
    have hp_two : p ≠ 2 := by omega
    have hneg (r : ZMod p) : -r ∈ support ↔ r ∈ support := by
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, block]
      exact Cassels.residueBlock_neg_ne_iff_of_real p m hpm f hβ hβ_real r
    have hsupport : support = {0} :=
      Cassels.neg_stable_finset_card_one hp_two support hneg hone
    have hzero (s : ZMod p) (hs : s ≠ 0) : block s = 0 := by
      have hsnot : s ∉ support := by simp [hsupport, hs]
      by_contra hne
      exact hsnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hβzero : β = block 0 := by
      rw [← hβ, Cassels.sum_range_eq_sum_zmod]
      calc
        (∑ s : ZMod p,
            IsCyclotomicExtension.zeta (p * m) ℚ K ^ s.val * block s) =
            IsCyclotomicExtension.zeta (p * m) ℚ K ^ (0 : ZMod p).val *
              block 0 := by
                rw [Finset.sum_eq_single 0]
                · intro s _ hs
                  rw [hzero s hs, mul_zero]
                · intro h
                  exact (h (Finset.mem_univ 0)).elim
        _ = block 0 := by simp
    rw [hβzero]
    exact Cassels.residueBlock_mem_lower p m f 0
  · right
    left
    exact house_le_two_of_support_card_two p m hp_three hpm f hβ hβ_real
      hβ_bounds.2 (by simpa only [support, block] using htwo)
  · right
    right
    exact cosine_of_support_card_three p m hp_three hpm f hβ hβ_int hβ_real
      hβ_bounds ι hM (by simpa only [support, block] using hthree)

end Submission.RepeatedLargeOrbit
