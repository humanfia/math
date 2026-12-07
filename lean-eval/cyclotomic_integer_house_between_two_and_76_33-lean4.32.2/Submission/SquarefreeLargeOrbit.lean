import Submission.PhaseGeometry
import Submission.PhaseFour
import Submission.SquarefreeBounds
import Submission.SquarefreeThirteen
import Submission.SquarefreeThirteenFive
import Submission.ShiftedSmallHouse

namespace Submission.SquarefreeLargeOrbit

open NumberField
open scoped ZMod
open AddChar ZMod

lemma embedding_shifted_squarefreePhaseAut_eq_difference_fourier
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ) (r₀ q : ZMod p) (hq : q ≠ 0) :
    ∃ hk : q + Cassels.excludedPhase p m ≠ Cassels.excludedPhase p m,
      ι (Cassels.squarefreePhaseAut p m hpm
          (q + Cassels.excludedPhase p m) hk β) =
        ∑ r : ZMod p,
          AddChar.zmodChar p (Cassels.phaseRoot_isPrimitive p m ι).pow_eq_one
              (-(r * q)) *
            ι (Cassels.squarefreeCoeff (K := K) p m f r -
              Cassels.squarefreeCoeff (K := K) p m f r₀) := by
  classical
  let χ : AddChar (ZMod p) ℂ :=
    AddChar.zmodChar p (Cassels.phaseRoot_isPrimitive p m ι).pow_eq_one
  let e : ZMod p := Cassels.excludedPhase p m
  have hk : q + e ≠ e := by
    intro h
    apply hq
    exact add_right_cancel (h.trans (zero_add e).symm)
  refine ⟨hk, ?_⟩
  have hembed := Cassels.embedding_squarefreePhaseAut_eq_fourier
    p m hpm f hβ ι (q + e) hk
  change ι (Cassels.squarefreePhaseAut p m hpm (q + e) hk β) =
      ∑ r : ZMod p, χ (-(r * (q + e))) *
        Cassels.residueCoeff p m f ι r at hembed
  rw [hembed]
  have hterm (r : ZMod p) :
      χ (-(r * (q + e))) * Cassels.residueCoeff p m f ι r =
        χ (-(r * q)) *
          ι (Cassels.squarefreeCoeff (K := K) p m f r) := by
    rw [Cassels.embedding_squarefreeCoeff]
    change χ (-(r * (q + e))) * Cassels.residueCoeff p m f ι r =
      χ (-(r * q)) * (χ (-(r * e)) * Cassels.residueCoeff p m f ι r)
    rw [← mul_assoc, ← map_add_eq_mul]
    congr 2
    ring
  simp_rw [hterm]
  have hχ_primitive : χ.IsPrimitive := by
    simpa [χ] using AddChar.zmodChar_primitive_of_primitive_root p
      (Cassels.phaseRoot_isPrimitive p m ι)
  have hcharsum : ∑ r : ZMod p, χ (-(r * q)) = 0 := by
    simpa [mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (hχ_primitive (neg_ne_zero.mpr hq))
  simp_rw [map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hcharsum, zero_mul, sub_zero]

theorem support_card_four_differences_isOfFinOrder_of_seventeen_le
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp : 17 ≤ p) (hpm : p.Coprime m) {β : K}
    (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 4) :
    ∀ r ∈ D, IsOfFinOrder
      (Cassels.squarefreeCoeff (K := K) p m f r -
        Cassels.squarefreeCoeff (K := K) p m f r₀) := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let moment : ZMod p → ZMod p → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff r - coeff s))‖ ^ 2
  let mu : ZMod p → ℝ := fun r => moment r r₀
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g β)‖ ^ 2
  have hp_two : p ≠ 2 := by omega
  obtain ⟨r, s, hr0, hs0, hrs, hrns, hD⟩ :=
    Cassels.neg_stable_finset_card_four hp_two D hDneg hDcard
  have hrneg : r ≠ -r := by
    intro h
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two r).mp h.symm)
  have hsneg : s ≠ -s := by
    intro h
    exact hs0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two s).mp h.symm)
  have htotal : 2 * ((p : ℝ) - 1) * M =
      ∑ x : ZMod p, ∑ y : ZMod p, moment x y := by
    simpa only [M, G, moment, coeff] using
      Cassels.squarefree_absolute_moment_pairwise p m hpm f hβ ι
  have htotal_lt :
      (∑ x : ZMod p, ∑ y : ZMod p, moment x y) <
        8 * ((p : ℝ) - 1) := by
    rw [← htotal]
    change M < 4 at hM
    have hpR : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    nlinarith
  have hnonneg (x y : ZMod p) : 0 ≤ moment x y := by
    dsimp [moment]
    positivity
  have hsymm (x y : ZMod p) : moment x y = moment y x := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff x - coeff y = -(coeff y - coeff x) by ring,
      map_neg, map_neg, norm_neg]
  have hsupport (x : ZMod p) (hx : x ∈ D) : coeff x ≠ coeff r₀ := by
    rw [hDdef] at hx
    simpa only [coeff] using (Finset.mem_filter.mp hx).2
  have hmu_lower (x : ZMod p) (hx : x ∈ D) : 1 ≤ mu x := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) p m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) p m f r₀))
      (sub_ne_zero.mpr (hsupport x hx)) ι
  have hr₀_not : r₀ ∉ D := by simp [hDdef]
  have hneg_r₀_not : -r₀ ∉ D := by
    intro hneg
    exact hr₀_not ((hDneg r₀).mp (by simpa using hneg))
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    by_contra hne
    apply hneg_r₀_not
    rw [hDdef]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
  have hmu_neg (x : ZMod p) : mu (-x) = mu x := by
    have h := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
      p m hpm f hβ hβ_real ι x r₀
    simpa only [mu, moment, coeff, G, hbase_neg] using h
  let C : Finset (ZMod p) := Finset.univ \ D
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hCcard : C.card = p - 4 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hbase (x : ZMod p) (hx : x ∈ C) : coeff x = coeff r₀ := by
    have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
    rw [hDdef] at hxD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff,
      coeff] using hxD
  let P : Finset (ZMod p × ZMod p) := C.product D ∪ D.product C
  have hPdisjoint : Disjoint (C.product D) (D.product C) := by
    rw [Finset.disjoint_left]
    intro z hzCD hzDC
    obtain ⟨hzC, -⟩ := Finset.mem_product.mp hzCD
    obtain ⟨hzD, -⟩ := Finset.mem_product.mp hzDC
    exact (Finset.disjoint_left.mp hCD hzC hzD).elim
  have hPsum :
      ∑ z ∈ P, moment z.1 z.2 =
        (2 : ℝ) * C.card * ∑ x ∈ D, mu x := by
    have hfirst : ∑ z ∈ C.product D, moment z.1 z.2 =
        (C.card : ℝ) * ∑ x ∈ D, mu x := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product C D (fun z => moment z.1 z.2)]
      calc
        ∑ x ∈ C, ∑ y ∈ D, moment x y =
            ∑ _x ∈ C, ∑ y ∈ D, mu y := by
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y _
              rw [hsymm]
              dsimp [moment, mu]
              rw [hbase x hx]
        _ = (C.card : ℝ) * ∑ y ∈ D, mu y := by simp
    have hsecond : ∑ z ∈ D.product C, moment z.1 z.2 =
        (C.card : ℝ) * ∑ x ∈ D, mu x := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product D C (fun z => moment z.1 z.2)]
      calc
        ∑ x ∈ D, ∑ y ∈ C, moment x y =
            ∑ x ∈ D, ∑ _y ∈ C, mu x := by
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro y hy
              dsimp [moment, mu]
              rw [hbase y hy]
        _ = (C.card : ℝ) * ∑ x ∈ D, mu x := by
          rw [Finset.mul_sum]
          simp
    change ∑ z ∈ C.product D ∪ D.product C, moment z.1 z.2 = _
    simp only [Finset.product_eq_sprod]
    rw [Finset.product_eq_sprod] at hfirst hsecond
    have hPdisjoint' : Disjoint (C ×ˢ D) (D ×ˢ C) := by
      simpa only [Finset.product_eq_sprod] using hPdisjoint
    calc
      ∑ z ∈ C ×ˢ D ∪ D ×ˢ C, moment z.1 z.2 =
          (∑ z ∈ C ×ˢ D, moment z.1 z.2) +
            ∑ z ∈ D ×ˢ C, moment z.1 z.2 :=
              Finset.sum_union hPdisjoint'
      _ = _ := by rw [hfirst, hsecond]; ring
  have hP_le_total :
      (∑ z ∈ P, moment z.1 z.2) ≤
        ∑ x : ZMod p, ∑ y : ZMod p, moment x y := by
    calc
      ∑ z ∈ P, moment z.1 z.2 ≤
          ∑ z ∈ (Finset.univ : Finset (ZMod p × ZMod p)),
            moment z.1 z.2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro z _ _
              exact hnonneg z.1 z.2
      _ = ∑ x : ZMod p, ∑ y : ZMod p, moment x y := by
        rw [Fintype.sum_prod_type]
  have hDsum : ∑ x ∈ D, mu x = 2 * mu r + 2 * mu s := by
    have hnrs : -r ≠ s := by
      intro h
      exact hrns (by simpa using congrArg Neg.neg h)
    have hnrns : -r ≠ -s := by
      intro h
      exact hrs (by simpa using congrArg Neg.neg h)
    rw [hD]
    simp [hrneg, hsneg, hrs, hrns, hnrs, hnrns, hmu_neg]
    ring
  have hr_mem : r ∈ D := by simp [hD]
  have hs_mem : s ∈ D := by simp [hD]
  have hmr : mu r < (3 : ℝ) / 2 := by
    rw [hPsum, hCcard, hDsum] at hP_le_total
    have hms_lower := hmu_lower s hs_mem
    have hpR : (17 : ℝ) ≤ p := by exact_mod_cast hp
    have hp_four : 4 ≤ p := by omega
    norm_num [Nat.cast_sub hp_four] at hP_le_total
    nlinarith [htotal_lt]
  have hms : mu s < (3 : ℝ) / 2 := by
    rw [hPsum, hCcard, hDsum] at hP_le_total
    have hmr_lower := hmu_lower r hr_mem
    have hpR : (17 : ℝ) ≤ p := by exact_mod_cast hp
    have hp_four : 4 ≤ p := by omega
    norm_num [Nat.cast_sub hp_four] at hP_le_total
    nlinarith [htotal_lt]
  have hroot (x : ZMod p) (hx : x ∈ D)
      (hxmoment : mu x < (3 : ℝ) / 2) :
      IsOfFinOrder (coeff x - coeff r₀) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (p * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) p m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) p m f r₀))
      (sub_ne_zero.mpr (hsupport x hx)) ι
    simpa only [mu, moment, coeff, G] using hxmoment
  have hrr := hroot r hr_mem hmr
  have hnr := hroot (-r) (by simp [hD]) (by simpa [hmu_neg] using hmr)
  have hss := hroot s hs_mem hms
  have hns := hroot (-s) (by simp [hD]) (by simpa [hmu_neg] using hms)
  intro x hx
  rw [hD] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hrr
  · exact hnr
  · exact hss
  · exact hns

theorem support_card_four_differences_isOfFinOrder_of_moment_budget
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : Nat.Coprime p m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (hcutoff : 13 ≤ p ∨ (11 ≤ p ∧
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10))
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 4) :
    ∀ r ∈ D, IsOfFinOrder
      (Cassels.squarefreeCoeff (K := K) p m f r -
        Cassels.squarefreeCoeff (K := K) p m f r₀) := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let moment : ZMod p → ZMod p → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff r - coeff s))‖ ^ 2
  let mu : ZMod p → ℝ := fun r => moment r r₀
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g β)‖ ^ 2
  have hp_eleven : 11 ≤ p := hcutoff.elim (fun h => by omega) And.left
  have hp_two : p ≠ 2 := by omega
  obtain ⟨r, s, hr0, hs0, hrs, hrns, hD⟩ :=
    Cassels.neg_stable_finset_card_four hp_two
      D hDneg hDcard
  have hrneg : r ≠ -r := by
    intro h
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two r).mp h.symm)
  have hsneg : s ≠ -s := by
    intro h
    exact hs0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two s).mp h.symm)
  have hnrs : -r ≠ s := by
    intro h
    exact hrns (by simpa using congrArg Neg.neg h)
  have hnrns : -r ≠ -s := by
    intro h
    exact hrs (by simpa using congrArg Neg.neg h)
  have htotal : 2 * ((p : ℝ) - 1) * M =
      ∑ x : ZMod p, ∑ y : ZMod p, moment x y := by
    simpa only [M, G, moment, coeff] using
      Cassels.squarefree_absolute_moment_pairwise p m hpm f hβ ι
  have htotal_lt :
      (∑ x : ZMod p, ∑ y : ZMod p, moment x y) <
        10 * (p : ℝ) - 32 := by
    rw [← htotal]
    change M < 4 at hM
    rcases hcutoff with hp13 | ⟨hp11, hMstrong⟩
    · have hpR : (13 : ℝ) ≤ p := by exact_mod_cast hp13
      nlinarith
    · change M < (39 : ℝ) / 10 at hMstrong
      have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp11
      nlinarith
  have hnonneg (x y : ZMod p) : 0 ≤ moment x y := by
    dsimp [moment]
    positivity
  have hsymm (x y : ZMod p) : moment x y = moment y x := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff x - coeff y = -(coeff y - coeff x) by ring,
      map_neg, map_neg, norm_neg]
  have hsupport (x : ZMod p) (hx : x ∈ D) : coeff x ≠ coeff r₀ := by
    rw [hDdef] at hx
    simpa only [coeff] using (Finset.mem_filter.mp hx).2
  have heach (x y : ZMod p) (hxy : coeff x ≠ coeff y) :
      1 ≤ moment x y := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) p m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) p m f y))
      (sub_ne_zero.mpr hxy) ι
  have hmu_lower (x : ZMod p) (hx : x ∈ D) : 1 ≤ mu x :=
    heach x r₀ (hsupport x hx)
  have hr₀_not : r₀ ∉ D := by simp [hDdef]
  have hneg_r₀_not : -r₀ ∉ D := by
    intro hneg
    exact hr₀_not ((hDneg r₀).mp (by simpa using hneg))
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    by_contra hne
    apply hneg_r₀_not
    rw [hDdef]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
  have hmu_neg (x : ZMod p) : mu (-x) = mu x := by
    have h := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
      p m hpm f hβ hβ_real ι x r₀
    simpa only [mu, moment, coeff, G, hbase_neg] using h
  let C : Finset (ZMod p) := Finset.univ \ D
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hCcard : C.card = p - 4 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hbase (x : ZMod p) (hx : x ∈ C) : coeff x = coeff r₀ := by
    have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
    rw [hDdef] at hxD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff,
      coeff] using hxD
  let P : Finset (ZMod p × ZMod p) := C.product D ∪ D.product C
  have hPdisjoint : Disjoint (C.product D) (D.product C) := by
    rw [Finset.disjoint_left]
    intro z hzCD hzDC
    obtain ⟨hzC, -⟩ := Finset.mem_product.mp hzCD
    obtain ⟨hzD, -⟩ := Finset.mem_product.mp hzDC
    exact (Finset.disjoint_left.mp hCD hzC hzD).elim
  have hPsum : ∑ z ∈ P, moment z.1 z.2 =
      (2 : ℝ) * C.card * ∑ x ∈ D, mu x := by
    have hfirst : ∑ z ∈ C.product D, moment z.1 z.2 =
        (C.card : ℝ) * ∑ x ∈ D, mu x := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product C D (fun z => moment z.1 z.2)]
      calc
        ∑ x ∈ C, ∑ y ∈ D, moment x y =
            ∑ _x ∈ C, ∑ y ∈ D, mu y := by
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y _
              rw [hsymm]
              dsimp [moment, mu]
              rw [hbase x hx]
        _ = (C.card : ℝ) * ∑ y ∈ D, mu y := by simp
    have hsecond : ∑ z ∈ D.product C, moment z.1 z.2 =
        (C.card : ℝ) * ∑ x ∈ D, mu x := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product D C (fun z => moment z.1 z.2)]
      calc
        ∑ x ∈ D, ∑ y ∈ C, moment x y =
            ∑ x ∈ D, ∑ _y ∈ C, mu x := by
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro y hy
              dsimp [moment, mu]
              rw [hbase y hy]
        _ = (C.card : ℝ) * ∑ x ∈ D, mu x := by
          rw [Finset.mul_sum]
          simp
    change ∑ z ∈ C.product D ∪ D.product C, moment z.1 z.2 = _
    simp only [Finset.product_eq_sprod]
    rw [Finset.product_eq_sprod] at hfirst hsecond
    have hPdisjoint' : Disjoint (C ×ˢ D) (D ×ˢ C) := by
      simpa only [Finset.product_eq_sprod] using hPdisjoint
    calc
      ∑ z ∈ C ×ˢ D ∪ D ×ˢ C, moment z.1 z.2 =
          (∑ z ∈ C ×ˢ D, moment z.1 z.2) +
            ∑ z ∈ D ×ˢ C, moment z.1 z.2 :=
              Finset.sum_union hPdisjoint'
      _ = _ := by rw [hfirst, hsecond]; ring
  have hP_le_total :
      (∑ z ∈ P, moment z.1 z.2) ≤
        ∑ x : ZMod p, ∑ y : ZMod p, moment x y := by
    calc
      ∑ z ∈ P, moment z.1 z.2 ≤
          ∑ z ∈ (Finset.univ : Finset (ZMod p × ZMod p)),
            moment z.1 z.2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro z _ _
              exact hnonneg z.1 z.2
      _ = ∑ x : ZMod p, ∑ y : ZMod p, moment x y := by
        rw [Fintype.sum_prod_type]
  have hDsum : ∑ x ∈ D, mu x = 2 * mu r + 2 * mu s := by
    rw [hD]
    simp [hrneg, hsneg, hrs, hrns, hnrs, hnrns, hmu_neg]
    ring
  have hr_mem : r ∈ D := by simp [hD]
  have hs_mem : s ∈ D := by simp [hD]
  have hpairs : mu r < (3 : ℝ) / 2 ∧ mu s < (3 : ℝ) / 2 := by
    by_cases heq : coeff r = coeff s ∨ coeff r = coeff (-s)
    · have hmurs : mu r = mu s := by
        rcases heq with heq | heq
        · dsimp [mu, moment]
          rw [heq]
        · have h : mu r = mu (-s) := by
            dsimp [mu, moment]
            rw [heq]
          exact h.trans (hmu_neg s)
      rw [hPsum, hDsum, hmurs, hCcard] at hP_le_total
      norm_num [Nat.cast_sub (by omega : 4 ≤ p)] at hP_le_total
      have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp_eleven
      constructor <;> nlinarith [htotal_lt]
    · push Not at heq
      let A : Finset (ZMod p) := {r, -r}
      let B : Finset (ZMod p) := {s, -s}
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
        rcases hxA with hxA | hxA <;> rcases hxB with hxB | hxB
        · exact (hrs (hxA.symm.trans hxB)).elim
        · exact (hrns (hxA.symm.trans hxB)).elim
        · exact (hnrs (hxA.symm.trans hxB)).elim
        · exact (hnrns (hxA.symm.trans hxB)).elim
      have hAsub : A ⊆ D := by
        intro x hx
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hD]
      have hBsub : B ⊆ D := by
        intro x hx
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hD]
      have hcross_ne (x : ZMod p) (hx : x ∈ A)
          (y : ZMod p) (hy : y ∈ B) : coeff x ≠ coeff y := by
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · simpa only [hx, hy] using heq.1
        · simpa only [hx, hy] using heq.2
        · intro h
          have h' : coeff (-r) = coeff s := by simpa only [hx, hy] using h
          exact heq.2 ((Cassels.squarefreeCoeff_neg_eq_iff_of_real
            p m hpm f hβ hβ_real r (-s)).mp
              (by simpa only [coeff, neg_neg] using h'))
        · intro h
          have h' : coeff (-r) = coeff (-s) := by simpa only [hx, hy] using h
          exact heq.1 ((Cassels.squarefreeCoeff_neg_eq_iff_of_real
            p m hpm f hβ hβ_real r s).mp
              (by simpa only [coeff] using h'))
      let Q : Finset (ZMod p × ZMod p) := A.product B ∪ B.product A
      have hQcard : Q.card = 8 := by
        have hcard := Cassels.card_cross_pairs A B hAB
        simpa [Q, A, B, hrneg, hsneg] using hcard
      have hQlower : 8 ≤ ∑ z ∈ Q, moment z.1 z.2 := by
        calc
          (8 : ℝ) = ∑ _z ∈ Q, (1 : ℝ) := by simp [hQcard]
          _ ≤ ∑ z ∈ Q, moment z.1 z.2 := by
            apply Finset.sum_le_sum
            intro z hz
            rcases Finset.mem_union.mp hz with hz | hz
            · obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp hz
              exact heach z.1 z.2 (hcross_ne z.1 hzA z.2 hzB)
            · obtain ⟨hzB, hzA⟩ := Finset.mem_product.mp hz
              exact heach z.1 z.2 (hcross_ne z.2 hzA z.1 hzB).symm
      have hPQ : Disjoint P Q := by
        rw [Finset.disjoint_left]
        intro z hzP hzQ
        have hzQD : z.1 ∈ D ∧ z.2 ∈ D := by
          rcases Finset.mem_union.mp hzQ with hz | hz
          · obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp hz
            exact ⟨hAsub hzA, hBsub hzB⟩
          · obtain ⟨hzB, hzA⟩ := Finset.mem_product.mp hz
            exact ⟨hBsub hzB, hAsub hzA⟩
        rcases Finset.mem_union.mp hzP with hz | hz
        · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hz
          exact (Finset.disjoint_left.mp hCD hzC hzQD.1).elim
        · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hz
          exact (Finset.disjoint_left.mp hCD hzC hzQD.2).elim
      have hPQtotal :
          (∑ z ∈ P, moment z.1 z.2) +
              ∑ z ∈ Q, moment z.1 z.2 ≤
            ∑ x : ZMod p, ∑ y : ZMod p, moment x y := by
        rw [← Finset.sum_union hPQ]
        calc
          ∑ z ∈ P ∪ Q, moment z.1 z.2 ≤
              ∑ z ∈ (Finset.univ : Finset (ZMod p × ZMod p)),
                moment z.1 z.2 := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.subset_univ _)
                  intro z _ _
                  exact hnonneg z.1 z.2
          _ = ∑ x : ZMod p, ∑ y : ZMod p, moment x y := by
            rw [Fintype.sum_prod_type]
      rw [hPsum, hDsum, hCcard] at hPQtotal
      norm_num [Nat.cast_sub (by omega : 4 ≤ p)] at hPQtotal
      have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp_eleven
      constructor
      · have hms_lower := hmu_lower s hs_mem
        nlinarith [hQlower, htotal_lt]
      · have hmr_lower := hmu_lower r hr_mem
        nlinarith [hQlower, htotal_lt]
  have hroot (x : ZMod p) (hx : x ∈ D)
      (hxmoment : mu x < (3 : ℝ) / 2) :
      IsOfFinOrder (coeff x - coeff r₀) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (p * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) p m f x).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) p m f r₀))
      (sub_ne_zero.mpr (hsupport x hx)) ι
    simpa only [mu, moment, coeff, G] using hxmoment
  have hrr := hroot r hr_mem hpairs.1
  have hnr := hroot (-r) (by simp [hD])
    (by simpa [hmu_neg] using hpairs.1)
  have hss := hroot s hs_mem hpairs.2
  have hns := hroot (-s) (by simp [hD])
    (by simpa [hmu_neg] using hpairs.2)
  intro x hx
  rw [hD] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hrr
  · exact hnr
  · exact hss
  · exact hns

theorem support_card_four_differences_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp : 13 ≤ p) (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 4) :
    ∀ r ∈ D, IsOfFinOrder
      (Cassels.squarefreeCoeff (K := K) p m f r -
        Cassels.squarefreeCoeff (K := K) p m f r₀) := by
  exact support_card_four_differences_isOfFinOrder_of_moment_budget
    p m hpm f hβ hβ_real ι hM (Or.inl hp)
      r₀ D hDdef hDneg hDcard

theorem support_card_four_differences_isOfFinOrder_eleven_le
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp : 11 ≤ p) (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 4) :
    ∀ r ∈ D, IsOfFinOrder
      (Cassels.squarefreeCoeff (K := K) p m f r -
        Cassels.squarefreeCoeff (K := K) p m f r₀) := by
  have hMfour : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4 := by
    norm_num at hM ⊢
    linarith
  exact support_card_four_differences_isOfFinOrder_of_moment_budget
    p m hpm f hβ hβ_real ι hMfour (Or.inr ⟨hp, hM⟩)
      r₀ D hDdef hDneg hDcard

theorem isSumOfAtMostFourRootsOfUnity_of_support_card_four
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp : 13 ≤ p) (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 4)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) p m r *
        (Cassels.squarefreeCoeff (K := K) p m f r -
          Cassels.squarefreeCoeff (K := K) p m f r₀)) :
    Cassels.IsSumOfAtMostFourRootsOfUnity β := by
  classical
  let term : ZMod p → K := fun r =>
    Cassels.squarefreeWeight (K := K) p m r *
      (Cassels.squarefreeCoeff (K := K) p m f r -
        Cassels.squarefreeCoeff (K := K) p m f r₀)
  have hdiff : ∀ r ∈ D, IsOfFinOrder
      (Cassels.squarefreeCoeff (K := K) p m f r -
        Cassels.squarefreeCoeff (K := K) p m f r₀) :=
    support_card_four_differences_isOfFinOrder
      p m hp hpm f hβ hβ_real ι hM r₀ D hDdef hDneg hDcard
  have hterm (r : ZMod p) (hr : r ∈ D) : IsOfFinOrder (term r) :=
    (Cassels.squarefreeWeight_isOfFinOrder (K := K) p m r).mul (hdiff r hr)
  let l : List K := D.toList.map term
  refine ⟨l, ?_, ?_, ?_⟩
  · simp [l, hDcard]
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    exact hterm r (by simpa using hr)
  · calc
      l.sum = ∑ r ∈ D, term r := by simp [l]
      _ = β := by simpa only [term] using hformula.symm

theorem not_support_card_four_of_house_lt_76_div_33_of_moment_budget
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33) (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (hcutoff : 13 ≤ p ∨ (11 ≤ p ∧
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10))
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 4) :
    False := by
  classical
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let diff : ZMod p → K := fun r => coeff r - coeff r₀
  let ω : ℂ := Cassels.phaseRoot p m ι
  let χ : AddChar (ZMod p) ℂ :=
    AddChar.zmodChar p (Cassels.phaseRoot_isPrimitive p m ι).pow_eq_one
  have hω : IsPrimitiveRoot ω p := Cassels.phaseRoot_isPrimitive p m ι
  have hp_eleven : 11 ≤ p := hcutoff.elim (fun h => by omega) And.left
  have hp_two : p ≠ 2 := by omega
  obtain ⟨r, s, hr0, hs0, hrs, hrns, hD⟩ :=
    Cassels.neg_stable_finset_card_four hp_two D hDneg hDcard
  have hrneg : r ≠ -r := by
    intro h
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two r).mp h.symm)
  have hsneg : s ≠ -s := by
    intro h
    exact hs0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two s).mp h.symm)
  have hnrs : -r ≠ s := by
    intro h
    exact hrns (by simpa using congrArg Neg.neg h)
  have hnrns : -r ≠ -s := by
    intro h
    exact hrs (by simpa using congrArg Neg.neg h)
  have hr_mem : r ∈ D := by simp [hD]
  have hs_mem : s ∈ D := by simp [hD]
  have hr₀_not : r₀ ∉ D := by simp [hDdef]
  have hneg_r₀_not : -r₀ ∉ D := by
    intro hneg
    exact hr₀_not ((hDneg r₀).mp (by simpa using hneg))
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    by_contra hne
    apply hneg_r₀_not
    rw [hDdef]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
  have houtside (t : ZMod p) (ht : t ∉ D) : diff t = 0 := by
    have heq : coeff t = coeff r₀ := by
      by_contra hne
      apply ht
      rw [hDdef]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
    change coeff t - coeff r₀ = 0
    rw [heq, sub_self]
  have hdiff : ∀ t ∈ D, IsOfFinOrder (diff t) := by
    simpa only [diff, coeff] using
      support_card_four_differences_isOfFinOrder_of_moment_budget
        p m hpm f hβ hβ_real ι hM hcutoff r₀ D hDdef hDneg hDcard
  have hroot_normSq {v : K} (hv : IsOfFinOrder v) :
      Complex.normSq (ι v) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    obtain ⟨k, hk, hvk⟩ := isOfFinOrder_iff_pow_eq_one.mp hv
    have hpow : (ι v) ^ k = 1 := by rw [← map_pow, hvk, map_one]
    rw [Complex.norm_eq_one_of_pow_eq_one hpow hk.ne']
    norm_num
  let z : ℂ := ι (diff r)
  let w : ℂ := ι (diff s)
  have hz : Complex.normSq z = 1 := hroot_normSq (hdiff r hr_mem)
  have hw : Complex.normSq w = 1 := hroot_normSq (hdiff s hs_mem)
  have hstar (t : ZMod p) : star (ι (diff t)) = ι (diff (-t)) := by
    have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
      p m hpm f hβ hβ_real ι t r₀
    change star (ι (diff t)) = ι (coeff (-t) - coeff (-r₀)) at h
    rw [hbase_neg] at h
    exact h
  have hupper (q : ZMod p) (hq : q ≠ 0) :
      ‖PhaseFour.pair hω r z q + PhaseFour.pair hω s w q‖ <
        (76 : ℝ) / 33 := by
    obtain ⟨hk, hembed⟩ :=
      embedding_shifted_squarefreePhaseAut_eq_difference_fourier
        p m hpm f hβ ι r₀ q hq
    change ι (Cassels.squarefreePhaseAut p m hpm
        (q + Cassels.excludedPhase p m) hk β) =
      ∑ t : ZMod p, χ (-(t * q)) * ι (diff t) at hembed
    have hsum :
        (∑ t : ZMod p, χ (-(t * q)) * ι (diff t)) =
          χ (-(r * q)) * ι (diff r) +
            χ (-((-r) * q)) * ι (diff (-r)) +
          (χ (-(s * q)) * ι (diff s) +
            χ (-((-s) * q)) * ι (diff (-s))) := by
      calc
        (∑ t : ZMod p, χ (-(t * q)) * ι (diff t)) =
            ∑ t ∈ D, χ (-(t * q)) * ι (diff t) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ D)
              intro t _ ht
              rw [houtside t ht, map_zero, mul_zero]
        _ = _ := by
          rw [hD]
          simp [hrneg, hsneg, hrs, hrns, hnrs, hnrns]
          ring
    have hpair :
        (∑ t : ZMod p, χ (-(t * q)) * ι (diff t)) =
          PhaseFour.pair hω r z q + PhaseFour.pair hω s w q := by
      rw [hsum]
      simp only [PhaseFour.pair, PhaseFour.phase, z, w, χ, ω]
      rw [hstar r, hstar s]
    rw [← hpair, ← hembed]
    exact (NumberField.norm_embedding_le_house
      (Cassels.squarefreePhaseAut p m hpm
        (q + Cassels.excludedPhase p m) hk β) ι).trans_lt
          (by simpa only [Helpers.house_algEquiv] using hβ_upper)
  exact PhaseFour.two_pair_norm_bound_contradiction hp_eleven hω r s z w
    hz hw hr0 hs0 hrs hrns hupper

theorem not_support_card_four_of_house_lt_76_div_33
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp : 13 ≤ p) (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33) (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 4) :
    False := by
  exact not_support_card_four_of_house_lt_76_div_33_of_moment_budget
    p m hpm f hβ hβ_real hβ_upper ι hM (Or.inl hp)
      r₀ D hDdef hDneg hDcard

theorem not_support_card_four_of_house_lt_76_div_33_eleven_le
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp : 11 ≤ p) (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33) (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 4) :
    False := by
  have hMfour : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4 := by
    norm_num at hM ⊢
    linarith
  exact not_support_card_four_of_house_lt_76_div_33_of_moment_budget
    p m hpm f hβ hβ_real hβ_upper ι hMfour (Or.inr ⟨hp, hM⟩)
      r₀ D hDdef hDneg hDcard

lemma negationStable_support_of_twice_card_lt_prime
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (f : Polynomial ℤ) (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hneg : ∀ r s : ZMod p,
      Cassels.squarefreeCoeff (K := K) p m f (-r) =
          Cassels.squarefreeCoeff (K := K) p m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) p m f r =
          Cassels.squarefreeCoeff (K := K) p m f s)
    (hsmall : 2 * D.card < p) : PeriodEnergy.NegationStable D := by
  classical
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let C : Finset (ZMod p) := Finset.univ \ D
  let N : Finset (ZMod p) := PeriodEnergy.dilate (-1) C
  have hCcard : C.card = p - D.card := by
    dsimp only [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card]
  have hNcard : N.card = C.card :=
    PeriodOrbit.dilate_card_eq (-1 : ZMod p) (neg_ne_zero.mpr one_ne_zero) C
  have hbase (r : ZMod p) (hr : r ∈ C) : coeff r = coeff r₀ := by
    have hrD : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rw [hDdef] at hrD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff,
      coeff] using hrD
  have hsupport (r : ZMod p) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    simpa only [coeff] using (Finset.mem_filter.mp hr).2
  have hNmem (r : ZMod p) : r ∈ N ↔ coeff r = coeff (-r₀) := by
    constructor
    · intro hr
      obtain ⟨s, hsC, hsr⟩ := Finset.mem_image.mp hr
      have hrs : r = -s := by simpa using hsr.symm
      rw [hrs]
      exact (hneg s r₀).mpr (hbase s hsC)
    · intro hr
      apply Finset.mem_image.mpr
      refine ⟨-r, ?_, by simp⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hnrD
      apply hsupport (-r) hnrD
      simpa using (hneg r (-r₀)).mpr hr
  have hClarge : p < C.card + N.card := by
    rw [hNcard, hCcard]
    omega
  have hinter : (C ∩ N).Nonempty :=
    Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ C) (Finset.subset_univ N) (by
        rw [Finset.card_univ, ZMod.card]
        exact hClarge)
  obtain ⟨x, hxinter⟩ := hinter
  obtain ⟨hxC, hxN⟩ := Finset.mem_inter.mp hxinter
  have hbase_neg : coeff (-r₀) = coeff r₀ :=
    ((hNmem x).mp hxN).symm.trans (hbase x hxC)
  intro r
  rw [hDdef]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : coeff (-r) = coeff (-r₀) ↔ coeff r = coeff r₀ := by
    simpa only [coeff] using hneg r r₀
  rw [hbase_neg] at heq
  exact not_congr heq

theorem house_le_two_of_negationStable_support_card_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp_seven : 7 ≤ p) (hpm : p.Coprime m) {β : K}
    (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 2)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) p m r *
        (Cassels.squarefreeCoeff (K := K) p m f r -
          Cassels.squarefreeCoeff (K := K) p m f r₀)) :
    house β ≤ 2 := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let diff : ZMod p → K := fun r => coeff r - coeff r₀
  let weight : ZMod p → K := Cassels.squarefreeWeight (K := K) p m
  have hp_two : p ≠ 2 := by omega
  obtain ⟨r, hr0, hD⟩ :=
    Cassels.neg_stable_finset_card_two hp_two D hDneg hDcard
  have hrneg : r ≠ -r := by
    intro hr
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two r).mp hr.symm)
  have hr₀_not : r₀ ∉ D := by simp [hDdef]
  have hneg_r₀_not : -r₀ ∉ D := by
    intro hneg
    exact hr₀_not ((hDneg r₀).mp (by simpa using hneg))
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    by_contra hne
    apply hneg_r₀_not
    rw [hDdef]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
  have houtside (s : ZMod p) (hs : s ∉ D) : diff s = 0 := by
    have heq : coeff s = coeff r₀ := by
      by_contra hne
      apply hs
      rw [hDdef]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
    change coeff s - coeff r₀ = 0
    rw [heq, sub_self]
  have hweight (s : ZMod p) : IsOfFinOrder (weight s) := by
    simpa only [weight] using
      Cassels.squarefreeWeight_isOfFinOrder (K := K) p m s
  have hdiff_house (s : ZMod p) (hs : s ∈ D) (hs0 : s ≠ 0) :
      house (diff s) ^ 2 < 2 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ (diff s)‖₊)
    have hhouse : house (diff s) = ‖σ (diff s)‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    let ω : ℂ := Cassels.phaseRoot p m σ
    have hω : IsPrimitiveRoot ω p := Cassels.phaseRoot_isPrimitive p m σ
    obtain ⟨q, hq, hqbound⟩ :=
      PhaseGeometry.exists_fourier_pair_norm_ge_seventeen_tenths_avoiding
        hp_seven hω s hs0 (σ (diff s)) 0
    let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hω.pow_eq_one
    obtain ⟨hk, hembed⟩ :=
      embedding_shifted_squarefreePhaseAut_eq_difference_fourier
        p m hpm f hβ σ r₀ q hq
    change σ (Cassels.squarefreePhaseAut p m hpm
        (q + Cassels.excludedPhase p m) hk β) =
      ∑ t : ZMod p, χ (-(t * q)) * σ (diff t) at hembed
    have hs_cases : s = r ∨ s = -r := by
      rw [hD] at hs
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hs
    have hsum :
        (∑ t : ZMod p, χ (-(t * q)) * σ (diff t)) =
          χ (-(s * q)) * σ (diff s) +
            χ (-((-s) * q)) * σ (diff (-s)) := by
      calc
        (∑ t : ZMod p, χ (-(t * q)) * σ (diff t)) =
            ∑ t ∈ D, χ (-(t * q)) * σ (diff t) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ D)
              intro t _ ht
              rw [houtside t ht, map_zero, mul_zero]
        _ = χ (-(s * q)) * σ (diff s) +
            χ (-((-s) * q)) * σ (diff (-s)) := by
          rw [hD]
          rcases hs_cases with rfl | hsneg
          · simp [hrneg]
          · rw [hsneg]
            simp [hrneg, add_comm]
    have hstar : star (σ (diff s)) = σ (diff (-s)) := by
      have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        p m hpm f hβ hβ_real σ s r₀
      change star (σ (diff s)) = σ (coeff (-s) - coeff (-r₀)) at h
      rw [hbase_neg] at h
      exact h
    have hχstar : star (χ (-(s * q))) = χ (-((-s) * q)) := by
      dsimp [χ]
      rw [PeriodEnergy.star_zmodChar hω]
      congr 1
      ring
    have hpair :
        χ (-(s * q)) * σ (diff s) + χ (-((-s) * q)) * σ (diff (-s)) =
          χ (-(s * q)) * σ (diff s) +
            star (χ (-(s * q)) * σ (diff s)) := by
      rw [← hstar, ← hχstar]
      rw [show star (χ (-(s * q)) * σ (diff s)) =
        star (χ (-(s * q))) * star (σ (diff s)) by
          exact map_mul (starRingEnd ℂ) _ _]
    let pair : ℂ := χ (-(s * q)) * σ (diff s) +
      star (χ (-(s * q)) * σ (diff s))
    have hnorm_upper : ‖pair‖ < (76 : ℝ) / 33 := by
      dsimp only [pair]
      rw [← hpair, ← hsum, ← hembed]
      exact (NumberField.norm_embedding_le_house
        (Cassels.squarefreePhaseAut p m hpm
          (q + Cassels.excludedPhase p m) hk β) σ).trans_lt
            (by simpa only [Helpers.house_algEquiv] using hβ_upper)
    change (17 : ℝ) / 10 * ‖σ (diff s)‖ ≤ ‖pair‖ at hqbound
    rw [hhouse]
    nlinarith [norm_nonneg (σ (diff s))]
  have hr_mem : r ∈ D := by simp [hD]
  have hneg_mem : -r ∈ D := by simp [hD]
  have hdiff_ne (s : ZMod p) (hs : s ∈ D) : diff s ≠ 0 := by
    intro hzero
    have heq : coeff s = coeff r₀ := sub_eq_zero.mp hzero
    rw [hDdef] at hs
    exact (Finset.mem_filter.mp hs).2 (by simpa only [coeff] using heq)
  have hdiff_order (s : ZMod p) (hs : s ∈ D) (hs0 : s ≠ 0) :
      IsOfFinOrder (diff s) := by
    have hhouse := hdiff_house s hs hs0
    let τ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
    have hsqrt_sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hlt : house (diff s) < Real.sqrt 2 := by
      nlinarith [NumberField.house_nonneg (diff s), Real.sqrt_nonneg 2]
    have hmoment := OrbitMoments.absolute_second_moment_lt_sq_of_house_lt hlt τ
    rw [hsqrt_sq] at hmoment
    have hint : IsIntegral ℤ (diff s) :=
      (Cassels.squarefreeCoeff_isIntegral (K := K) p m f s).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) p m f r₀)
    rcases Cassels.isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
        (p * m) hint (hdiff_ne s hs) τ hmoment with hroot | htwo
    · exact hroot
    · exact ShortSums.isOfFinOrder_of_isSumOfTwoRootsOfUnity_of_house_sq_lt_two
        (hdiff_ne s hs) htwo hhouse
  have hr_order : IsOfFinOrder (diff r) := hdiff_order r hr_mem hr0
  have hneg_order : IsOfFinOrder (diff (-r)) :=
    hdiff_order (-r) hneg_mem (neg_ne_zero.mpr hr0)
  apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
  refine ⟨weight r * diff r, weight (-r) * diff (-r),
    (hweight r).mul hr_order, (hweight (-r)).mul hneg_order, ?_⟩
  rw [hformula, hD]
  simp [hrneg, weight, diff, coeff]

lemma exists_negation_pair_with_moment_lt_two_of_support_card_three
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp_eleven : 11 ≤ p) (hpm : p.Coprime m) {β : K}
    (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 3) :
    ∃ r : ZMod p, r ≠ 0 ∧ D = {0, r, -r} ∧
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K,
          ‖ι (g (Cassels.squarefreeCoeff (K := K) p m f r -
            Cassels.squarefreeCoeff (K := K) p m f r₀))‖ ^ 2 < 2 := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let moment : ZMod p → ℝ := fun r =>
    (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g (coeff r - coeff r₀))‖ ^ 2
  let pairMoment : ZMod p → ZMod p → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g (coeff r - coeff s))‖ ^ 2
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g β)‖ ^ 2
  have hp_two : p ≠ 2 := by omega
  obtain ⟨r, hr0, hD⟩ :=
    Cassels.neg_stable_finset_card_three hp_two D hDneg hDcard
  have hrneg : r ≠ -r := by
    intro hr
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two r).mp hr.symm)
  have hzero_mem : (0 : ZMod p) ∈ D := by simp [hD]
  have hr_mem : r ∈ D := by simp [hD]
  have hr₀_not : r₀ ∉ D := by simp [hDdef]
  have hneg_r₀_not : -r₀ ∉ D := by
    intro hneg
    exact hr₀_not ((hDneg r₀).mp (by simpa using hneg))
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    by_contra hne
    apply hneg_r₀_not
    rw [hDdef]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
  have hbase (x : ZMod p) (hx : x ∈ (Finset.univ \ D : Finset (ZMod p))) :
      coeff x = coeff r₀ := by
    have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
    by_contra hne
    apply hxD
    rw [hDdef]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
  have hpair_nonneg (x y : ZMod p) : 0 ≤ pairMoment x y := by
    dsimp [pairMoment]
    positivity
  have hmoment_nonneg (x : ZMod p) : 0 ≤ moment x := by
    dsimp [moment]
    positivity
  have hpair_left (x : ZMod p)
      (hx : x ∈ (Finset.univ \ D : Finset (ZMod p))) (y : ZMod p) :
      pairMoment x y = moment y := by
    dsimp [pairMoment, moment]
    rw [hbase x hx]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show coeff r₀ - coeff y = -(coeff y - coeff r₀) by ring,
      map_neg, map_neg, norm_neg]
  have hpair_right (x : ZMod p) (y : ZMod p)
      (hy : y ∈ (Finset.univ \ D : Finset (ZMod p))) :
      pairMoment x y = moment x := by
    dsimp [pairMoment, moment]
    rw [hbase y hy]
  let C : Finset (ZMod p) := Finset.univ \ D
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hCcard : C.card = p - 3 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hleft :
      ∑ x ∈ C, ∑ y ∈ D, pairMoment x y =
        C.card * ∑ y ∈ D, moment y := by
    calc
      ∑ x ∈ C, ∑ y ∈ D, pairMoment x y =
          ∑ x ∈ C, ∑ y ∈ D, moment y := by
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y _
            exact hpair_left x (by simpa only [C] using hx) y
      _ = C.card * ∑ y ∈ D, moment y := by simp
  have hright :
      ∑ x ∈ D, ∑ y ∈ C, pairMoment x y =
        C.card * ∑ x ∈ D, moment x := by
    calc
      ∑ x ∈ D, ∑ y ∈ C, pairMoment x y =
          ∑ x ∈ D, ∑ _y ∈ C, moment x := by
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro y hy
            exact hpair_right x y (by simpa only [C] using hy)
      _ = C.card * ∑ x ∈ D, moment x := by
        rw [Finset.mul_sum]
        simp
  have hCDunion : C ∪ D = (Finset.univ : Finset (ZMod p)) := by
    dsimp [C]
    exact Finset.sdiff_union_of_subset (Finset.subset_univ D)
  have hcross_le :
      (∑ x ∈ C, ∑ y ∈ D, pairMoment x y) +
          (∑ x ∈ D, ∑ y ∈ C, pairMoment x y) ≤
        ∑ x : ZMod p, ∑ y : ZMod p, pairMoment x y := by
    have hleft_le :
        ∑ x ∈ C, ∑ y ∈ D, pairMoment x y ≤
          ∑ x ∈ C, ∑ y : ZMod p, pairMoment x y := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      intro y _ _
      exact hpair_nonneg x y
    have hright_le :
        ∑ x ∈ D, ∑ y ∈ C, pairMoment x y ≤
          ∑ x ∈ D, ∑ y : ZMod p, pairMoment x y := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      intro y _ _
      exact hpair_nonneg x y
    calc
      (∑ x ∈ C, ∑ y ∈ D, pairMoment x y) +
          (∑ x ∈ D, ∑ y ∈ C, pairMoment x y) ≤
          (∑ x ∈ C, ∑ y : ZMod p, pairMoment x y) +
            (∑ x ∈ D, ∑ y : ZMod p, pairMoment x y) :=
              add_le_add hleft_le hright_le
      _ = ∑ x : ZMod p, ∑ y : ZMod p, pairMoment x y := by
        rw [← Finset.sum_union hCD, hCDunion]
  have htotal : 2 * ((p : ℝ) - 1) * M =
      ∑ x : ZMod p, ∑ y : ZMod p, pairMoment x y := by
    simpa only [M, G, pairMoment, coeff] using
      Cassels.squarefree_absolute_moment_pairwise p m hpm f hβ ι
  have htotal_lt :
      (∑ x : ZMod p, ∑ y : ZMod p, pairMoment x y) <
        8 * ((p : ℝ) - 1) := by
    rw [← htotal]
    change M < 4 at hM
    have hpR : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    nlinarith
  have hmoment_neg : moment (-r) = moment r := by
    have hneg := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
      p m hpm f hβ hβ_real ι r r₀
    change (Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, ‖ι (g (coeff (-r) - coeff (-r₀)))‖ ^ 2 =
      (Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, ‖ι (g (coeff r - coeff r₀))‖ ^ 2 at hneg
    rw [hbase_neg] at hneg
    exact hneg
  have hzero_ne : coeff 0 ≠ coeff r₀ := by
    rw [hDdef] at hzero_mem
    simpa only [coeff] using (Finset.mem_filter.mp hzero_mem).2
  have hmoment_zero : 1 ≤ moment 0 := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) p m f 0).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) p m f r₀))
      (sub_ne_zero.mpr hzero_ne) ι
  have hcross :
      2 * ((p : ℝ) - 3) * (moment 0 + 2 * moment r) <
        8 * ((p : ℝ) - 1) := by
    have hDsum : ∑ y ∈ D, moment y = moment 0 + 2 * moment r := by
      rw [hD]
      have hzero_not : (0 : ZMod p) ∉ ({r, -r} : Finset (ZMod p)) := by
        simp [hr0, Ne.symm hr0]
      rw [Finset.sum_insert hzero_not]
      simp [hrneg, hmoment_neg]
      ring
    rw [hleft, hright, hCcard, hDsum] at hcross_le
    have hp_three : 3 ≤ p := by omega
    norm_num [Nat.cast_sub hp_three] at hcross_le
    nlinarith
  refine ⟨r, hr0, hD, ?_⟩
  change moment r < 2
  have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp_eleven
  nlinarith

theorem cosine_of_negationStable_support_card_three
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp_eleven : 11 ≤ p) (hpm : p.Coprime m) {β : K}
    (f : Polynomial ℤ)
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
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D) (hDcard : D.card = 3)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) p m r *
        (Cassels.squarefreeCoeff (K := K) p m f r -
          Cassels.squarefreeCoeff (K := K) p m f r₀)) :
    house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let diff : ZMod p → K := fun r => coeff r - coeff r₀
  let weight : ZMod p → K := Cassels.squarefreeWeight (K := K) p m
  let ω : (K →+* ℂ) → ℂ := fun σ => Cassels.phaseRoot p m σ
  let χ : (K →+* ℂ) → AddChar (ZMod p) ℂ := fun σ =>
    AddChar.zmodChar p (Cassels.phaseRoot_isPrimitive p m σ).pow_eq_one
  obtain ⟨r, hr0, hD, hr_moment⟩ :=
    exists_negation_pair_with_moment_lt_two_of_support_card_three
      p m hp_eleven hpm f hβ hβ_real ι hM r₀ D hDdef hDneg hDcard
  have hp_two : p ≠ 2 := by omega
  have hrneg : r ≠ -r := by
    intro hr
    exact hr0 ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two r).mp hr.symm)
  have hzero_mem : (0 : ZMod p) ∈ D := by simp [hD]
  have hr_mem : r ∈ D := by simp [hD]
  have hneg_mem : -r ∈ D := by simp [hD]
  have hr₀_not : r₀ ∉ D := by simp [hDdef]
  have hneg_r₀_not : -r₀ ∉ D := by
    intro hneg
    exact hr₀_not ((hDneg r₀).mp (by simpa using hneg))
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    by_contra hne
    apply hneg_r₀_not
    rw [hDdef]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
  have houtside (s : ZMod p) (hs : s ∉ D) : diff s = 0 := by
    have heq : coeff s = coeff r₀ := by
      by_contra hne
      apply hs
      rw [hDdef]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
    change coeff s - coeff r₀ = 0
    rw [heq, sub_self]
  have hdiff_ne (s : ZMod p) (hs : s ∈ D) : diff s ≠ 0 := by
    intro hzero
    have heq : coeff s = coeff r₀ := sub_eq_zero.mp hzero
    rw [hDdef] at hs
    exact (Finset.mem_filter.mp hs).2 (by simpa only [coeff] using heq)
  have hdiff_int (s : ZMod p) : IsIntegral ℤ (diff s) :=
    (Cassels.squarefreeCoeff_isIntegral (K := K) p m f s).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) p m f r₀)
  have hweight (s : ZMod p) : IsOfFinOrder (weight s) := by
    simpa only [weight] using
      Cassels.squarefreeWeight_isOfFinOrder (K := K) p m s
  have hstar (σ : K →+* ℂ) (s : ZMod p) :
      star (σ (diff s)) = σ (diff (-s)) := by
    have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
      p m hpm f hβ hβ_real σ s r₀
    change star (σ (diff s)) = σ (coeff (-s) - coeff (-r₀)) at h
    rw [hbase_neg] at h
    exact h
  have hphase (σ : K →+* ℂ) (s q : ZMod p)
      (hs : s = r ∨ s = -r) (hq : q ≠ 0) :
      ∃ hk : q + Cassels.excludedPhase p m ≠ Cassels.excludedPhase p m,
        σ (Cassels.squarefreePhaseAut p m hpm
            (q + Cassels.excludedPhase p m) hk β) =
          σ (diff 0) +
            (χ σ (-(s * q)) * σ (diff s) +
              star (χ σ (-(s * q)) * σ (diff s))) := by
    obtain ⟨hk, hembed⟩ :=
      embedding_shifted_squarefreePhaseAut_eq_difference_fourier
        p m hpm f hβ σ r₀ q hq
    refine ⟨hk, ?_⟩
    change σ (Cassels.squarefreePhaseAut p m hpm
        (q + Cassels.excludedPhase p m) hk β) =
      ∑ t : ZMod p, χ σ (-(t * q)) * σ (diff t) at hembed
    rw [hembed]
    calc
      (∑ t : ZMod p, χ σ (-(t * q)) * σ (diff t)) =
          ∑ t ∈ D, χ σ (-(t * q)) * σ (diff t) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ D)
            intro t _ ht
            rw [houtside t ht, map_zero, mul_zero]
      _ = σ (diff 0) + χ σ (-(s * q)) * σ (diff s) +
          χ σ (-((-s) * q)) * σ (diff (-s)) := by
        rw [hD]
        have hzero_not : (0 : ZMod p) ∉ ({r, -r} : Finset (ZMod p)) := by
          simp [hr0, Ne.symm hr0]
        rw [Finset.sum_insert hzero_not]
        rcases hs with rfl | hsneg
        · simp [hrneg]
          ring
        · rw [hsneg]
          simp [hrneg, add_comm]
          ring
      _ = σ (diff 0) +
          (χ σ (-(s * q)) * σ (diff s) +
            star (χ σ (-(s * q)) * σ (diff s))) := by
        have hχstar : star (χ σ (-(s * q))) = χ σ (-((-s) * q)) := by
          dsimp [χ]
          rw [PeriodEnergy.star_zmodChar
            (Cassels.phaseRoot_isPrimitive p m σ)]
          congr 1
          ring
        rw [show star (χ σ (-(s * q)) * σ (diff s)) =
          star (χ σ (-(s * q))) * star (σ (diff s)) by
            exact map_mul (starRingEnd ℂ) _ _, hχstar, hstar]
        ring
  have hphase_norm_lt (σ : K →+* ℂ) (s q : ZMod p)
      (hs : s = r ∨ s = -r) (hq : q ≠ 0) :
      ‖σ (diff 0) +
          (χ σ (-(s * q)) * σ (diff s) +
            star (χ σ (-(s * q)) * σ (diff s)))‖ <
        (76 : ℝ) / 33 := by
    obtain ⟨hk, hphase_eq⟩ := hphase σ s q hs hq
    rw [← hphase_eq]
    exact (NumberField.norm_embedding_le_house
      (Cassels.squarefreePhaseAut p m hpm
        (q + Cassels.excludedPhase p m) hk β) σ).trans_lt
          (by simpa only [Helpers.house_algEquiv] using hβ_bounds.2)
  have hpair_house (s : ZMod p) (hs : s = r ∨ s = -r) :
      house (diff s) ^ 2 < 2 := by
    have hs0 : s ≠ 0 := by
      rcases hs with rfl | rfl
      · exact hr0
      · exact neg_ne_zero.mpr hr0
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ (diff s)‖₊)
    have hhouse : house (diff s) = ‖σ (diff s)‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    have hω : IsPrimitiveRoot (ω σ) p := by
      exact Cassels.phaseRoot_isPrimitive p m σ
    obtain ⟨qpos, hqpos, hpos⟩ :=
      PhaseGeometry.exists_fourier_pair_re_ge_five_thirds_avoiding
        hp_eleven hω s hs0 (σ (diff s)) 0
    obtain ⟨qneg, hqneg, hneg⟩ :=
      PhaseGeometry.exists_fourier_pair_re_ge_five_thirds_avoiding
        hp_eleven hω s hs0 (-σ (diff s)) 0
    let pair : ZMod p → ℂ := fun q =>
      χ σ (-(s * q)) * σ (diff s) +
        star (χ σ (-(s * q)) * σ (diff s))
    have hpair_pos : (5 : ℝ) / 3 * ‖σ (diff s)‖ ≤ (pair qpos).re := by
      simpa only [pair] using hpos
    have hpair_neg : (pair qneg).re ≤ -(5 : ℝ) / 3 * ‖σ (diff s)‖ := by
      have hnegpair :
          χ σ (-(s * qneg)) * (-σ (diff s)) +
              star (χ σ (-(s * qneg)) * (-σ (diff s))) = -pair qneg := by
        change χ σ (-(s * qneg)) * (-σ (diff s)) +
            star (χ σ (-(s * qneg)) * (-σ (diff s))) =
          -(χ σ (-(s * qneg)) * σ (diff s) +
            star (χ σ (-(s * qneg)) * σ (diff s)))
        rw [mul_neg]
        rw [show star (-(χ σ (-(s * qneg)) * σ (diff s))) =
          -star (χ σ (-(s * qneg)) * σ (diff s)) by
            exact map_neg (starRingEnd ℂ) _]
        ring
      rw [hnegpair, Complex.neg_re, norm_neg] at hneg
      linarith
    have hpos_norm := hphase_norm_lt σ s qpos hs hqpos
    have hneg_norm := hphase_norm_lt σ s qneg hs hqneg
    have hpos_re :
        (σ (diff 0)).re + (pair qpos).re < (76 : ℝ) / 33 := by
      have habs := Complex.abs_re_le_norm (σ (diff 0) + pair qpos)
      have hre : (σ (diff 0) + pair qpos).re < (76 : ℝ) / 33 :=
        (le_trans (le_abs_self _) habs).trans_lt (by simpa only [pair] using hpos_norm)
      simpa only [Complex.add_re] using hre
    have hneg_re :
        -(76 : ℝ) / 33 < (σ (diff 0)).re + (pair qneg).re := by
      have habs := Complex.abs_re_le_norm (σ (diff 0) + pair qneg)
      have hre : -(76 : ℝ) / 33 < (σ (diff 0) + pair qneg).re := by
        have := (neg_le_abs (σ (diff 0) + pair qneg).re).trans
          habs |>.trans_lt (by simpa only [pair] using hneg_norm)
        linarith
      simpa only [Complex.add_re] using hre
    rw [hhouse]
    nlinarith [norm_nonneg (σ (diff s))]
  have hneg_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (diff (-r)))‖ ^ 2 < 2 := by
    have hneg := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
      p m hpm f hβ hβ_real ι r r₀
    change (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K,
          ‖ι (g (coeff (-r) - coeff (-r₀)))‖ ^ 2 =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff r - coeff r₀))‖ ^ 2 at hneg
    rw [hbase_neg] at hneg
    change (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (diff (-r)))‖ ^ 2 =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (diff r))‖ ^ 2 at hneg
    rw [hneg]
    simpa only [diff, coeff] using hr_moment
  have hpair_order (s : ZMod p) (hsD : s ∈ D)
      (hs : s = r ∨ s = -r)
      (hmoment : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (diff s))‖ ^ 2 < 2) :
      IsOfFinOrder (diff s) := by
    rcases Cassels.isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
        (p * m) (hdiff_int s) (hdiff_ne s hsD) ι hmoment with hroot | htwo
    · exact hroot
    · exact ShortSums.isOfFinOrder_of_isSumOfTwoRootsOfUnity_of_house_sq_lt_two
        (hdiff_ne s hsD) htwo (hpair_house s hs)
  have hr_order : IsOfFinOrder (diff r) :=
    hpair_order r hr_mem (Or.inl rfl) (by simpa only [diff, coeff] using hr_moment)
  have hneg_order : IsOfFinOrder (diff (-r)) :=
    hpair_order (-r) hneg_mem (Or.inr rfl) hneg_moment
  have hzero_house : house (diff 0) ^ 2 < 2 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ (diff 0)‖₊)
    have hhouse : house (diff 0) = ‖σ (diff 0)‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    have hω : IsPrimitiveRoot (ω σ) p := Cassels.phaseRoot_isPrimitive p m σ
    have hroot_norm : ‖σ (diff r)‖ = 1 := by
      obtain ⟨d, hd, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hr_order
      have hmap : (σ (diff r)) ^ d = 1 := by rw [← map_pow, hpow, map_one]
      exact Complex.norm_eq_one_of_pow_eq_one hmap hd.ne'
    obtain ⟨qpos, hqpos, hpos⟩ :=
      PhaseGeometry.exists_fourier_pair_re_ge_five_thirds_avoiding
        hp_eleven hω r hr0 (σ (diff r)) 0
    obtain ⟨qneg, hqneg, hneg⟩ :=
      PhaseGeometry.exists_fourier_pair_re_ge_five_thirds_avoiding
        hp_eleven hω r hr0 (-σ (diff r)) 0
    let pair : ZMod p → ℂ := fun q =>
      χ σ (-(r * q)) * σ (diff r) +
        star (χ σ (-(r * q)) * σ (diff r))
    have hpair_pos : (5 : ℝ) / 3 ≤ (pair qpos).re := by
      change (5 : ℝ) / 3 * ‖σ (diff r)‖ ≤ (pair qpos).re at hpos
      rw [hroot_norm] at hpos
      norm_num at hpos ⊢
      exact hpos
    have hpair_neg : (pair qneg).re ≤ -(5 : ℝ) / 3 := by
      have hnegpair :
          χ σ (-(r * qneg)) * (-σ (diff r)) +
              star (χ σ (-(r * qneg)) * (-σ (diff r))) = -pair qneg := by
        change χ σ (-(r * qneg)) * (-σ (diff r)) +
            star (χ σ (-(r * qneg)) * (-σ (diff r))) =
          -(χ σ (-(r * qneg)) * σ (diff r) +
            star (χ σ (-(r * qneg)) * σ (diff r)))
        rw [mul_neg]
        rw [show star (-(χ σ (-(r * qneg)) * σ (diff r))) =
          -star (χ σ (-(r * qneg)) * σ (diff r)) by
            exact map_neg (starRingEnd ℂ) _]
        ring
      rw [hnegpair, Complex.neg_re, norm_neg, hroot_norm] at hneg
      linarith
    have hpos_norm := hphase_norm_lt σ r qpos (Or.inl rfl) hqpos
    have hneg_norm := hphase_norm_lt σ r qneg (Or.inl rfl) hqneg
    have hupper : (σ (diff 0)).re < (76 : ℝ) / 33 - (5 : ℝ) / 3 := by
      have habs := Complex.abs_re_le_norm (σ (diff 0) + pair qpos)
      have hre : (σ (diff 0) + pair qpos).re < (76 : ℝ) / 33 :=
        (le_trans (le_abs_self _) habs).trans_lt (by simpa only [pair] using hpos_norm)
      simp only [Complex.add_re] at hre
      linarith
    have hlower : -(76 : ℝ) / 33 + (5 : ℝ) / 3 < (σ (diff 0)).re := by
      have habs := Complex.abs_re_le_norm (σ (diff 0) + pair qneg)
      have hre : -(76 : ℝ) / 33 < (σ (diff 0) + pair qneg).re := by
        have := (neg_le_abs (σ (diff 0) + pair qneg).re).trans
          habs |>.trans_lt (by simpa only [pair] using hneg_norm)
        linarith
      simp only [Complex.add_re] at hre
      linarith
    have hzero_im : (σ (diff 0)).im = 0 := by
      have hs := congrArg Complex.im (hstar σ 0)
      simp only [neg_zero] at hs
      change -(σ (diff 0)).im = (σ (diff 0)).im at hs
      linarith
    have hnorm_sq : ‖σ (diff 0)‖ ^ 2 = (σ (diff 0)).re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hzero_im]
      ring
    rw [hhouse, hnorm_sq]
    nlinarith
  have hzero_order : IsOfFinOrder (diff 0) := by
    have hsqrt_sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hlt : house (diff 0) < Real.sqrt 2 := by
      nlinarith [NumberField.house_nonneg (diff 0), Real.sqrt_nonneg 2]
    have hmoment := OrbitMoments.absolute_second_moment_lt_sq_of_house_lt hlt ι
    rw [hsqrt_sq] at hmoment
    rcases Cassels.isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
        (p * m) (hdiff_int 0) (hdiff_ne 0 hzero_mem) ι hmoment with hroot | htwo
    · exact hroot
    · exact ShortSums.isOfFinOrder_of_isSumOfTwoRootsOfUnity_of_house_sq_lt_two
        (hdiff_ne 0 hzero_mem) htwo hzero_house
  have hzero_real : star (ι (diff 0)) = ι (diff 0) := by
    simpa using hstar ι 0
  have hzero_sign : diff 0 = 1 ∨ diff 0 = -1 :=
    ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
      ι hzero_order hzero_real
  have hpair_sum : Cassels.IsSumOfTwoRootsOfUnity (β - diff 0) := by
    refine ⟨weight r * diff r, weight (-r) * diff (-r),
      (hweight r).mul hr_order, (hweight (-r)).mul hneg_order, ?_⟩
    rw [hformula, hD]
    have hzero_not : (0 : ZMod p) ∉ ({r, -r} : Finset (ZMod p)) := by
      simp [hr0, Ne.symm hr0]
    rw [Finset.sum_insert hzero_not]
    have hr_not : r ∉ ({-r} : Finset (ZMod p)) := by simp [hrneg]
    rw [Finset.sum_insert hr_not, Finset.sum_singleton]
    have hweight_zero : weight 0 = 1 := by
      simp [weight, Cassels.squarefreeWeight]
    change weight 0 * diff 0 +
        (weight r * diff r + weight (-r) * diff (-r)) - diff 0 =
      weight r * diff r + weight (-r) * diff (-r)
    rw [hweight_zero]
    ring
  apply ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
    hβ_int hβ_real hβ_bounds
  rcases hzero_sign with hzero | hzero
  · left
    simpa only [hzero] using Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
      hpair_sum
  · right
    have : β + 1 = β - diff 0 := by rw [hzero]; ring
    rw [this]
    exact Cassels.house_le_two_of_isSumOfTwoRootsOfUnity hpair_sum

end Submission.SquarefreeLargeOrbit
