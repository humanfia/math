import Submission.PeriodCases

namespace Submission.SquarefreeBounds

open NumberField
open scoped ZMod

theorem cross_pair_count_lt_eight_pred
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀) :
    2 * (p - D.card) * D.card < 8 * (p - 1) := by
  classical
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let moment : ZMod p → ZMod p → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ‖ι (u β)‖ ^ 2
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  have htotal : 2 * ((p : ℝ) - 1) * M =
      ∑ r : ZMod p, ∑ s : ZMod p, moment r s := by
    dsimp only [G, coeff, moment, M]
    convert Cassels.squarefree_absolute_moment_pairwise p m hpm f hβ ι using 1
  have htotal_lt :
      (∑ r : ZMod p, ∑ s : ZMod p, moment r s) <
        8 * ((p : ℝ) - 1) := by
    rw [← htotal]
    change M < 4 at hM
    have hp : (1 : ℝ) < p := by
      exact_mod_cast (Fact.out : p.Prime).one_lt
    nlinarith
  have heach (r s : ZMod p) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) p m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) p m f s))
      (sub_ne_zero.mpr hrs) ι
  have hnonneg (r s : ZMod p) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  let C : Finset (ZMod p) := Finset.univ \ D
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hCcard : C.card = p - D.card := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card]
  have hbase (r : ZMod p) (hr : r ∈ C) : coeff r = coeff r₀ := by
    have hrD : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rw [hDdef] at hrD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff,
      coeff] using hrD
  have hsupport (r : ZMod p) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    simpa only [coeff] using (Finset.mem_filter.mp hr).2
  let P : Finset (ZMod p × ZMod p) := C.product D ∪ D.product C
  have hPcard : P.card = 2 * (p - D.card) * D.card := by
    rw [show P.card = 2 * C.card * D.card from Cassels.card_cross_pairs C D hCD,
      hCcard]
  have hPdiff (z : ZMod p × ZMod p) (hz : z ∈ P) :
      coeff z.1 ≠ coeff z.2 := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hzC, hzD⟩ := Finset.mem_product.mp hz
      exact fun h => hsupport z.2 hzD (h.symm.trans (hbase z.1 hzC))
    · obtain ⟨hzD, hzC⟩ := Finset.mem_product.mp hz
      exact fun h => hsupport z.1 hzD (h.trans (hbase z.2 hzC))
  have hlower : (P.card : ℝ) ≤
      ∑ r : ZMod p, ∑ s : ZMod p, moment r s := by
    simpa using Cassels.sum_pairwise_lower_of_subset moment P 1
      (fun z hz => heach z.1 z.2 (hPdiff z hz)) hnonneg
  rw [hPcard] at hlower
  have hp_one : 1 ≤ p := (Fact.out : p.Prime).one_le
  have htotal_lt' :
      (∑ r : ZMod p, ∑ s : ZMod p, moment r s) <
        ((8 * (p - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp_one]
    simpa using htotal_lt
  have hreal :
      ((2 * (p - D.card) * D.card : ℕ) : ℝ) <
        ((8 * (p - 1) : ℕ) : ℝ) := by
    exact hlower.trans_lt htotal_lt'
  exact_mod_cast hreal

lemma partition_pair_count_lt_eight_pred
    {K : Type*} [Field K] {p : ℕ} [NeZero p]
    (coeff : ZMod p → K) (moment : ZMod p → ZMod p → ℝ)
    (D B : Finset (ZMod p)) (hBD : B ⊆ D)
    (hcross : ∀ x ∈ (Finset.univ \ D : Finset (ZMod p)),
      ∀ y ∈ D, coeff x ≠ coeff y)
    (hpart : ∀ x ∈ B, ∀ y ∈ D \ B, coeff x ≠ coeff y)
    (heach : ∀ r s : ZMod p, coeff r ≠ coeff s → 1 ≤ moment r s)
    (hnonneg : ∀ r s : ZMod p, 0 ≤ moment r s)
    (htotal : (∑ r : ZMod p, ∑ s : ZMod p, moment r s) <
      8 * ((p : ℝ) - 1)) :
    2 * (p - D.card) * D.card +
        2 * B.card * (D.card - B.card) < 8 * (p - 1) := by
  classical
  let C : Finset (ZMod p) := Finset.univ \ D
  let R : Finset (ZMod p) := D \ B
  let P : Finset (ZMod p × ZMod p) := C.product D ∪ D.product C
  let Q : Finset (ZMod p × ZMod p) := B.product R ∪ R.product B
  let U : Finset (ZMod p × ZMod p) := P ∪ Q
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hBR : Disjoint B R := Finset.disjoint_sdiff
  have hCcard : C.card = p - D.card := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card]
  have hRcard : R.card = D.card - B.card := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hBD]
  have hPcard : P.card = 2 * C.card * D.card :=
    Cassels.card_cross_pairs C D hCD
  have hQcard : Q.card = 2 * B.card * R.card :=
    Cassels.card_cross_pairs B R hBR
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    rcases Finset.mem_union.mp hzP with hzP | hzP <;>
      rcases Finset.mem_union.mp hzQ with hzQ | hzQ
    · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hzP
      obtain ⟨hzB, -⟩ := Finset.mem_product.mp hzQ
      exact (Finset.disjoint_left.mp hCD hzC (hBD hzB)).elim
    · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hzP
      obtain ⟨hzR, -⟩ := Finset.mem_product.mp hzQ
      exact (Finset.disjoint_left.mp hCD hzC
        (Finset.mem_sdiff.mp hzR).1).elim
    · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hzP
      obtain ⟨-, hzR⟩ := Finset.mem_product.mp hzQ
      exact (Finset.disjoint_left.mp hCD hzC
        (Finset.mem_sdiff.mp hzR).1).elim
    · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hzP
      obtain ⟨-, hzB⟩ := Finset.mem_product.mp hzQ
      exact (Finset.disjoint_left.mp hCD hzC (hBD hzB)).elim
  have hUcard : U.card = 2 * (p - D.card) * D.card +
      2 * B.card * (D.card - B.card) := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hPQ, hPcard, hQcard, hCcard, hRcard]
  have hUdiff (z : ZMod p × ZMod p) (hz : z ∈ U) :
      coeff z.1 ≠ coeff z.2 := by
    rcases Finset.mem_union.mp hz with hzP | hzQ
    · rcases Finset.mem_union.mp hzP with hz | hz
      · obtain ⟨hzC, hzD⟩ := Finset.mem_product.mp hz
        exact hcross z.1 hzC z.2 hzD
      · obtain ⟨hzD, hzC⟩ := Finset.mem_product.mp hz
        exact (hcross z.2 hzC z.1 hzD).symm
    · rcases Finset.mem_union.mp hzQ with hz | hz
      · obtain ⟨hzB, hzR⟩ := Finset.mem_product.mp hz
        exact hpart z.1 hzB z.2 hzR
      · obtain ⟨hzR, hzB⟩ := Finset.mem_product.mp hz
        exact (hpart z.2 hzB z.1 hzR).symm
  have hlower : (U.card : ℝ) ≤
      ∑ r : ZMod p, ∑ s : ZMod p, moment r s := by
    simpa using Cassels.sum_pairwise_lower_of_subset moment U 1
      (fun z hz => heach z.1 z.2 (hUdiff z hz)) hnonneg
  rw [hUcard] at hlower
  have hp_one : 1 ≤ p := NeZero.one_le
  have htotal' : (∑ r : ZMod p, ∑ s : ZMod p, moment r s) <
      ((8 * (p - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp_one]
    simpa using htotal
  exact_mod_cast hlower.trans_lt htotal'

theorem squarefree_support_card_one_mem_lower
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp_two : p ≠ 2) (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDcard : D.card = 1)
    (hneg : ∀ r s : ZMod p,
      Cassels.squarefreeCoeff (K := K) p m f (-r) =
          Cassels.squarefreeCoeff (K := K) p m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) p m f r =
          Cassels.squarefreeCoeff (K := K) p m f s)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) p m r *
        (Cassels.squarefreeCoeff (K := K) p m f r -
          Cassels.squarefreeCoeff (K := K) p m f r₀)) :
    β ∈ Cassels.lowerCyclotomicField (K := K) p m := by
  classical
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let C : Finset (ZMod p) := Finset.univ \ D
  have hCcard : C.card = p - 1 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hbase (r : ZMod p) (hr : r ∈ C) : coeff r = coeff r₀ := by
    have hrD : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rw [hDdef] at hrD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff,
      coeff] using hrD
  have hsupport (r : ZMod p) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    simpa only [coeff] using (Finset.mem_filter.mp hr).2
  let N : Finset (ZMod p) := PeriodEnergy.dilate (-1) C
  have hNcard : N.card = C.card :=
    PeriodOrbit.dilate_card_eq (-1 : ZMod p) (neg_ne_zero.mpr one_ne_zero) C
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
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    by_contra hne
    have hND : N ⊆ D := by
      intro r hrN
      rw [hDdef]
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (hNmem r).mp hrN |>.trans_ne hne⟩
    have hcard_le := Finset.card_le_card hND
    rw [hNcard, hCcard, hDcard] at hcard_le
    have hp_three : 3 ≤ p := by
      have hpPrime : p.Prime := Fact.out
      have hp_two_le : 2 ≤ p := hpPrime.two_le
      omega
    omega
  have hDneg : PeriodEnergy.NegationStable D := by
    intro r
    rw [hDdef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : coeff (-r) = coeff (-r₀) ↔ coeff r = coeff r₀ := by
      simpa only [coeff] using hneg r r₀
    rw [hbase_neg] at heq
    exact not_congr heq
  have hDzero : D = {0} :=
    Cassels.neg_stable_finset_card_one hp_two D hDneg hDcard
  have hzero_lower := Cassels.squarefreeCoeff_mem_lower (K := K) p m hpm f 0
  have hr₀_lower := Cassels.squarefreeCoeff_mem_lower (K := K) p m hpm f r₀
  rw [hformula, hDzero]
  simpa [Cassels.squarefreeWeight, Cassels.algebraicPhaseChar] using
    sub_mem hzero_lower hr₀_lower

theorem prime_le_nineteen_of_support_card_five
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hcard : D.card = 5) : p ≤ 19 := by
  have hproper : D.card < p := by
    have hr₀ : r₀ ∉ D := by simp [hDdef]
    simpa [Finset.card_univ, ZMod.card] using
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ D,
          fun h => hr₀ (h.symm ▸ Finset.mem_univ r₀)⟩))
  have hbound := cross_pair_count_lt_eight_pred
    p m hpm f hβ ι hM r₀ D hDdef
  rw [hcard] at hproper hbound
  have hp_le : p ≤ 20 := by omega
  by_contra hp
  push Not at hp
  have hpPrime : p.Prime := Fact.out
  have : p = 20 := by omega
  subst p
  norm_num at hpPrime

theorem prime_le_thirteen_of_support_card_six_or_seven
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hcard : D.card = 6 ∨ D.card = 7) : p ≤ 13 := by
  have hproper : D.card < p := by
    have hr₀ : r₀ ∉ D := by simp [hDdef]
    simpa [Finset.card_univ, ZMod.card] using
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ D,
          fun h => hr₀ (h.symm ▸ Finset.mem_univ r₀)⟩))
  have hbound := cross_pair_count_lt_eight_pred
    p m hpm f hβ ι hM r₀ D hDdef
  rcases hcard with hcard | hcard <;>
    rw [hcard] at hproper hbound
  all_goals
    have hp_le : p ≤ 15 := by omega
    by_contra hp
    push Not at hp
    have hpPrime : p.Prime := Fact.out
    interval_cases p <;> norm_num at hpPrime

theorem no_five_images_of_squarefree_support_card_five_of_seventeen_le
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (hp : 17 ≤ p) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < 4)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDcard : D.card = 5)
    (hneg : ∀ r s : ZMod p,
      Cassels.squarefreeCoeff (K := K) p m f (-r) =
          Cassels.squarefreeCoeff (K := K) p m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) p m f r =
          Cassels.squarefreeCoeff (K := K) p m f s)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) p m r *
        (Cassels.squarefreeCoeff (K := K) p m f r -
          Cassels.squarefreeCoeff (K := K) p m f r₀))
    (g a b c : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (hc_ne : c β ≠ β) (hcg_ne : c β ≠ g β)
    (hca_ne : c β ≠ a β) (hcb_ne : c β ≠ b β) : False := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod p → K := Cassels.squarefreeCoeff (K := K) p m f
  let moment : ZMod p → ZMod p → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ‖ι (u β)‖ ^ 2
  have htotal : 2 * ((p : ℝ) - 1) * M =
      ∑ r : ZMod p, ∑ s : ZMod p, moment r s := by
    dsimp only [G, coeff, moment, M]
    convert Cassels.squarefree_absolute_moment_pairwise p m hpm f hβ ι using 1
  have htotal_lt :
      (∑ r : ZMod p, ∑ s : ZMod p, moment r s) <
        8 * ((p : ℝ) - 1) := by
    rw [← htotal]
    change M < 4 at hM
    have hpR : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    nlinarith
  have heach (r s : ZMod p) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) p m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) p m f s))
      (sub_ne_zero.mpr hrs) ι
  have hnonneg (r s : ZMod p) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  have hsymm (r s : ZMod p) : moment r s = moment s r := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [show coeff r - coeff s = -(coeff s - coeff r) by ring]
    simp only [map_neg, norm_neg]
  let C : Finset (ZMod p) := Finset.univ \ D
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hCcard : C.card = p - D.card := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card]
  have hbase (r : ZMod p) (hr : r ∈ C) : coeff r = coeff r₀ := by
    have hrD : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rw [hDdef] at hrD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff,
      coeff] using hrD
  have hsupport (r : ZMod p) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    simpa only [coeff] using (Finset.mem_filter.mp hr).2
  have hcross : ∀ x ∈ C, ∀ y ∈ D, coeff x ≠ coeff y := by
    intro x hx y hy hxy
    exact hsupport y hy (hxy.symm.trans (hbase x hx))
  let N : Finset (ZMod p) := PeriodEnergy.dilate (-1) C
  have hNcard : N.card = C.card :=
    PeriodOrbit.dilate_card_eq (-1 : ZMod p) (by
      have hp_two : p ≠ 2 := by omega
      exact neg_ne_zero.mpr one_ne_zero) C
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
      have hne := hsupport (-r) hnrD
      apply hne
      simpa using (hneg r (-r₀)).mpr hr
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    have hClarge : p < C.card + N.card := by
      rw [hNcard, hCcard, hDcard]
      omega
    have hinter : (C ∩ N).Nonempty :=
      Finset.inter_nonempty_of_card_lt_card_add_card
        (Finset.subset_univ C) (Finset.subset_univ N) (by
          rw [Finset.card_univ, ZMod.card]
          exact hClarge)
    obtain ⟨x, hx⟩ := hinter
    obtain ⟨hxC, hxN⟩ := Finset.mem_inter.mp hx
    exact ((hNmem x).mp hxN).symm.trans (hbase x hxC)
  have hDneg : PeriodEnergy.NegationStable D := by
    intro r
    rw [hDdef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : coeff (-r) = coeff (-r₀) ↔ coeff r = coeff r₀ := by
      simpa only [coeff] using hneg r r₀
    rw [hbase_neg] at heq
    exact not_congr heq
  have hDnonempty : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hxD⟩ := hDnonempty
  have huniform (r : ZMod p) (hrD : r ∈ D) : coeff r = coeff x := by
    by_contra hrx
    let B : Finset (ZMod p) := D.filter fun t => coeff t = coeff x
    have hBD : B ⊆ D := Finset.filter_subset _ _
    have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hxD, rfl⟩
    have hrB : r ∉ B := by
      intro hrB
      exact hrx (Finset.mem_filter.mp hrB).2
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨x, hxB⟩
    have hBlt : B.card < D.card := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨hBD, fun h => hrB (h.symm ▸ hrD)⟩
    have hpart : ∀ u ∈ B, ∀ v ∈ D \ B, coeff u ≠ coeff v := by
      intro u hu v hv huv
      have hueq : coeff u = coeff x := (Finset.mem_filter.mp hu).2
      have hvnot : v ∉ B := (Finset.mem_sdiff.mp hv).2
      apply hvnot
      apply Finset.mem_filter.mpr
      exact ⟨(Finset.mem_sdiff.mp hv).1, huv.symm.trans hueq⟩
    have hbound := partition_pair_count_lt_eight_pred coeff moment D B hBD
      (by simpa only [C] using hcross) hpart heach hnonneg htotal_lt
    have hBcases : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 := by
      omega
    rcases hBcases with hB | hB | hB | hB <;>
      rw [hDcard, hB] at hbound <;> omega
  let d : K := coeff x - coeff r₀
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (hsupport x hxD)
  have hd_int : IsIntegral ℤ d :=
    (Cassels.squarefreeCoeff_isIntegral (K := K) p m f x).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) p m f r₀)
  let P : Finset (ZMod p × ZMod p) := C.product D ∪ D.product C
  have hPcard : P.card = 2 * (p - 5) * 5 := by
    rw [show P.card = 2 * C.card * D.card from
      Cassels.card_cross_pairs C D hCD, hCcard, hDcard]
  have hPmoment (z : ZMod p × ZMod p) (hz : z ∈ P) :
      moment x r₀ ≤ moment z.1 z.2 := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hzC, hzD⟩ := Finset.mem_product.mp hz
      simpa only [moment, hbase z.1 hzC, huniform z.2 hzD] using
        (hsymm x r₀).le
    · obtain ⟨hzD, hzC⟩ := Finset.mem_product.mp hz
      simpa only [moment, huniform z.1 hzD, hbase z.2 hzC] using
        (le_refl (moment x r₀))
  have hscaled := Cassels.sum_pairwise_lower_of_subset
    moment P (moment x r₀) hPmoment hnonneg
  rw [hPcard] at hscaled
  have hp_five : 5 ≤ p := by omega
  norm_num [Nat.cast_sub hp_five] at hscaled
  have hpR : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have hdmoment : moment x r₀ < (3 : ℝ) / 2 := by
    nlinarith
  have hdroot : IsOfFinOrder d := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (p * m) hd_int hd_ne ι
    simpa only [d, moment, coeff, G] using hdmoment
  have hformd : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) p m r * d := by
    rw [hformula]
    apply Finset.sum_congr rfl
    intro r hr
    rw [show Cassels.squarefreeCoeff (K := K) p m f r = coeff x by
      simpa only [coeff] using huniform r hr]
  have hp_upper := prime_le_nineteen_of_support_card_five
    p m hpm f hβ ι hM r₀ D hDdef hDcard
  apply UniformPeriod.no_five_images_of_uniform_squarefree
    p m hpm hβ_real hβ_bounds D hDneg
  · intro S hSneg hScard hShouse
    have hSproper : S.card < p := by rw [hScard, hDcard]; omega
    exact PeriodCases.algebraicPeriodOrbit_card_le_four_of_card_five_of_le_nineteen
      p m hpm S hSneg (hScard.trans hDcard) hSproper hp_upper hShouse
  · exact hdroot
  · exact hformd
  · exact hg_ne
  · exact ha_ne
  · exact hag_ne
  · exact hb_ne
  · exact hbg_ne
  · exact hba_ne
  · exact hc_ne
  · exact hcg_ne
  · exact hca_ne
  · exact hcb_ne

theorem no_five_images_of_uniform_squarefree_support
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < 4)
    (r₀ : ZMod p) (D : Finset (ZMod p))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀)
    (hDneg : PeriodEnergy.NegationStable D)
    (hDcard : 3 ≤ D.card ∧ D.card ≤ 7)
    {d : K} (hdroot : IsOfFinOrder d)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) p m r * d)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (hc_ne : c β ≠ β) (hcg_ne : c β ≠ g β)
    (hca_ne : c β ≠ a β) (hcb_ne : c β ≠ b β) : False := by
  have hDproper : D.card < p := by
    have hr₀ : r₀ ∉ D := by simp [hDdef]
    simpa [Finset.card_univ, ZMod.card] using
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ D,
          fun h => hr₀ (h.symm ▸ Finset.mem_univ r₀)⟩))
  apply UniformPeriod.no_five_images_of_uniform_squarefree
    p m hpm hβ_real hβ_bounds D hDneg
  · intro S hSneg hScard hShouse
    have hSproper : S.card < p := by rw [hScard]; exact hDproper
    have hcases : D.card = 3 ∨ D.card = 4 ∨ D.card = 5 ∨
        D.card = 6 ∨ D.card = 7 := by omega
    rcases hcases with hthree | hfour | hfive | hsix | hseven
    · exact PeriodCases.algebraicPeriodOrbit_card_le_four_of_card_three
        p m hpm S hSneg (hScard.trans hthree) hSproper hShouse
    · exact PeriodCases.algebraicPeriodOrbit_card_le_four_of_card_four
        p m hpm S hSneg (hScard.trans hfour) hSproper hShouse
    · have hp := prime_le_nineteen_of_support_card_five
        p m hpm f hβ ι hM r₀ D hDdef hfive
      exact PeriodCases.algebraicPeriodOrbit_card_le_four_of_card_five_of_le_nineteen
        p m hpm S hSneg (hScard.trans hfive) hSproper hp hShouse
    · have hp := prime_le_thirteen_of_support_card_six_or_seven
        p m hpm f hβ ι hM r₀ D hDdef (Or.inl hsix)
      exact
        PeriodCases.algebraicPeriodOrbit_card_le_four_of_card_six_or_seven_of_le_thirteen
          p m hpm S hSneg (Or.inl (hScard.trans hsix)) hSproper hp hShouse
    · have hp := prime_le_thirteen_of_support_card_six_or_seven
        p m hpm f hβ ι hM r₀ D hDdef (Or.inr hseven)
      exact
        PeriodCases.algebraicPeriodOrbit_card_le_four_of_card_six_or_seven_of_le_thirteen
          p m hpm S hSneg (Or.inr (hScard.trans hseven)) hSproper hp hShouse
  · exact hdroot
  · exact hformula
  · exact hg_ne
  · exact ha_ne
  · exact hag_ne
  · exact hb_ne
  · exact hbg_ne
  · exact hba_ne
  · exact hc_ne
  · exact hcg_ne
  · exact hca_ne
  · exact hcb_ne

end Submission.SquarefreeBounds
