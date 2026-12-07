import Submission.SquarefreeThirteen

namespace Submission.SquarefreeThirteenFive

open NumberField
open scoped ZMod

def zeroOddCheckThirteen (S : Finset (ZMod 13)) : Bool :=
  !PeriodEnergy.negationStableBoolThirteen S ||
    !(decide (S.card = 5)) || decide ((0 : ZMod 13) ∈ S)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem zeroOddCertificateThirteen :
    PeriodEnergy.candidateSetsThirteen.all zeroOddCheckThirteen = true := by
  decide

lemma zero_mem_of_negationStable_card_five
    (S : Finset (ZMod 13)) (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card = 5) : (0 : ZMod 13) ∈ S := by
  have hchecked : zeroOddCheckThirteen S = true :=
    PeriodEnergy.List.mem_of_all_eq_true zeroOddCertificateThirteen
      (PeriodEnergy.mem_candidateSetsThirteen S hneg)
  have hneg_bool : PeriodEnergy.negationStableBoolThirteen S = true := by
    apply PeriodEnergy.List.all_eq_true_of_forall
    intro r _
    simp only [decide_eq_true_eq]
    exact hneg r
  simp [zeroOddCheckThirteen, hneg_bool, hcard] at hchecked
  exact hchecked

lemma absolute_moment_eq_one_of_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx : IsOfFinOrder x) (iota : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖iota (g x)‖ ^ 2 = 1 := by
  obtain ⟨k, hk, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hnorm (g : K ≃ₐ[ℚ] K) : ‖iota (g x)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one _ hk.ne'
    rw [← map_pow, ← map_pow, hxk, map_one, map_one]
  simp_rw [hnorm]
  simp

lemma normSq_sub_star_eq_three_of_unit_triangle
    (x z : ℂ) (hxstar : star x = x)
    (hxnorm : Complex.normSq x = 1)
    (hznorm : Complex.normSq z = 1)
    (hsubnorm : Complex.normSq (x - z) = 1) :
    Complex.normSq (z - star z) = 3 := by
  rw [Complex.star_def] at hxstar ⊢
  have hxim : x.im = 0 := by
    have him := congrArg Complex.im hxstar
    simp only [Complex.conj_im] at him
    linarith
  simp only [Complex.normSq_apply] at hxnorm hznorm hsubnorm ⊢
  simp only [Complex.conj_re, Complex.sub_re, Complex.conj_im,
    Complex.sub_im] at hsubnorm ⊢
  rw [hxim] at hxnorm hsubnorm
  nlinarith

lemma eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
    {K : Type*} [Field K] {x : K} (iota : K →+* ℂ)
    (hx : IsOfFinOrder x) (hstar : star (iota x) = iota x) :
    x = 1 ∨ x = -1 := by
  obtain ⟨k, hk, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hpow : (iota x) ^ k = 1 := by rw [← map_pow, hxk, map_one]
  have hnorm : ‖iota x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow hk.ne'
  have him : (iota x).im = 0 := by
    rw [Complex.star_def] at hstar
    have h := congrArg Complex.im hstar
    simp only [Complex.conj_im] at h
    linarith
  have hreal : iota x = (((iota x).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hfactor : ((iota x).re - 1) * ((iota x).re + 1) = 0 := by
    nlinarith [sq_abs (iota x).re]
  rcases mul_eq_zero.mp hfactor with hone | hneg
  · left
    apply iota.injective
    calc
      iota x = (((iota x).re : ℝ) : ℂ) := hreal
      _ = 1 := by exact_mod_cast (sub_eq_zero.mp hone)
      _ = iota 1 := by simp
  · right
    apply iota.injective
    calc
      iota x = (((iota x).re : ℝ) : ℂ) := hreal
      _ = -1 := by
        have : (iota x).re = -1 := by linarith
        exact_mod_cast this
      _ = iota (-1) := by simp

lemma absolute_moment_sub_eq_four_of_real_roots_ne
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {x y : K} (iota : K →+* ℂ) (hx : IsOfFinOrder x)
    (hy : IsOfFinOrder y) (hxstar : star (iota x) = iota x)
    (hystar : star (iota y) = iota y) (hxy : x ≠ y) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖iota (g (x - y))‖ ^ 2 = 4 := by
  rcases eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
      iota hx hxstar with rfl | rfl <;>
    rcases eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
      iota hy hystar with rfl | rfl
  · exact (hxy rfl).elim
  · convert Cassels.absolute_moment_intCast (K := K) (2 : ℤ) iota using 1 <;>
      norm_num
  · convert Cassels.absolute_moment_intCast (K := K) (-2 : ℤ) iota using 1 <;>
      norm_num
  · exact (hxy rfl).elim

lemma fiber_card_le_two_of_zero_fiber_singleton
    {A : Type*} [DecidableEq A] (coeff : ZMod 13 → A)
    (D : Finset (ZMod 13)) (hDcard : D.card = 5)
    (hDneg : PeriodEnergy.NegationStable D)
    (hneg : ∀ r s : ZMod 13,
      coeff (-r) = coeff (-s) ↔ coeff r = coeff s)
    (hzeroD : (0 : ZMod 13) ∈ D)
    (hzeroFiber : (D.filter fun r => coeff r = coeff 0).card = 1)
    (r : ZMod 13) (_hrD : r ∈ D) (hrzero : coeff r ≠ coeff 0)
    (hnonuniform : ∃ s ∈ D \ (D.filter fun t => coeff t = coeff 0),
      coeff s ≠ coeff r) :
    (D.filter fun t => coeff t = coeff r).card ≤ 2 := by
  classical
  letI : NeZero 13 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  let Z : Finset (ZMod 13) := D.filter fun t => coeff t = coeff 0
  let R : Finset (ZMod 13) := D \ Z
  let B : Finset (ZMod 13) := D.filter fun t => coeff t = coeff r
  have hzeroZ : (0 : ZMod 13) ∈ Z := Finset.mem_filter.mpr ⟨hzeroD, rfl⟩
  have hZeq : Z = {0} := by
    obtain ⟨z, hZ⟩ := Finset.card_eq_one.mp (by simpa only [Z] using hzeroFiber)
    have hzzero : z = 0 := by
      have hzeroZ' : (0 : ZMod 13) ∈ ({z} : Finset (ZMod 13)) := by
        rw [← hZ]
        simpa only [Z] using hzeroZ
      exact (Finset.mem_singleton.mp hzeroZ').symm
    simpa [hzzero] using hZ
  have hRcard : R.card = 4 := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hDcard,
      show Z.card = 1 by simpa only [Z] using hzeroFiber]
  have hBR : B ⊆ R := by
    intro t htB
    have htD : t ∈ D := (Finset.mem_filter.mp htB).1
    have htr : coeff t = coeff r := (Finset.mem_filter.mp htB).2
    apply Finset.mem_sdiff.mpr
    refine ⟨htD, ?_⟩
    intro htZ
    have htzero : coeff t = coeff 0 := (Finset.mem_filter.mp htZ).2
    exact hrzero (htr.symm.trans htzero)
  have hBcard_le : B.card ≤ 4 := by
    rw [← hRcard]
    exact Finset.card_le_card hBR
  by_contra hBcard_not
  change ¬B.card ≤ 2 at hBcard_not
  have hBcard_ge : 3 ≤ B.card := by omega
  let BN : Finset (ZMod 13) := PeriodEnergy.dilate (-1) B
  have hBNcard : BN.card = B.card := by
    exact PeriodOrbit.dilate_card_eq (-1 : ZMod 13) (by norm_num) B
  have hBNR : BN ⊆ R := by
    intro t htBN
    obtain ⟨s, hsB, hst⟩ := Finset.mem_image.mp htBN
    have htneg : t = -s := by simpa only [neg_one_mul] using hst.symm
    have hsD : s ∈ D := (Finset.mem_filter.mp hsB).1
    have hsr : coeff s = coeff r := (Finset.mem_filter.mp hsB).2
    apply Finset.mem_sdiff.mpr
    refine ⟨by rw [htneg]; exact (hDneg s).mpr hsD, ?_⟩
    intro htZ
    have htzero : coeff t = coeff 0 := (Finset.mem_filter.mp htZ).2
    apply hrzero
    rw [htneg] at htzero
    exact hsr.symm.trans ((hneg s 0).mp (by simpa using htzero))
  have hnotdisjoint : ¬Disjoint B BN := by
    intro hdisjoint
    have hunion : B ∪ BN ⊆ R := Finset.union_subset hBR hBNR
    have hcard := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisjoint, hBNcard, hRcard] at hcard
    omega
  obtain ⟨t, htB, htBN⟩ := Finset.not_disjoint_iff.mp hnotdisjoint
  obtain ⟨s, hsB, hst⟩ := Finset.mem_image.mp htBN
  have htneg : t = -s := by simpa only [neg_one_mul] using hst.symm
  have htr : coeff t = coeff r := (Finset.mem_filter.mp htB).2
  have hsr : coeff s = coeff r := (Finset.mem_filter.mp hsB).2
  have hnegr : coeff (-r) = coeff r := by
    have hsneg : coeff (-s) = coeff (-r) := (hneg s r).mpr hsr
    rw [← htneg] at hsneg
    exact hsneg.symm.trans htr
  have hBneg : PeriodEnergy.NegationStable B := by
    have hforward (u : ZMod 13) (hu : u ∈ B) : -u ∈ B := by
      have huD : u ∈ D := (Finset.mem_filter.mp hu).1
      have hur : coeff u = coeff r := (Finset.mem_filter.mp hu).2
      apply Finset.mem_filter.mpr
      refine ⟨(hDneg u).mpr huD, ?_⟩
      exact ((hneg u r).mpr hur).trans hnegr
    intro u
    constructor
    · intro hnu
      simpa only [neg_neg] using hforward (-u) hnu
    · exact hforward u
  have hBcases : B.card = 3 ∨ B.card = 4 := by omega
  rcases hBcases with hBthree | hBfour
  · obtain ⟨q, -, hBform⟩ := Cassels.neg_stable_finset_card_three
      (p := 13) (by norm_num) B hBneg hBthree
    have hzeroB : (0 : ZMod 13) ∈ B := by rw [hBform]; simp
    have hzeroR := hBR hzeroB
    exact (Finset.mem_sdiff.mp hzeroR).2 hzeroZ
  · have hBR_eq : B = R :=
      Finset.eq_of_subset_of_card_le hBR (by rw [hRcard, hBfour])
    obtain ⟨u, huR, hur⟩ := hnonuniform
    have huB : u ∈ B := by
      rw [hBR_eq]
      simpa only [R, Z] using huR
    exact hur (Finset.mem_filter.mp huB).2

lemma card_mul_le_sum_on
    {I : Type*} [DecidableEq I] (moment : I → I → ℝ)
    (Q : Finset (I × I)) (q : ℝ)
    (hlower : ∀ z ∈ Q, q ≤ moment z.1 z.2) :
    (Q.card : ℝ) * q ≤ ∑ z ∈ Q, moment z.1 z.2 := by
  calc
    (Q.card : ℝ) * q = ∑ _z ∈ Q, q := by simp
    _ ≤ ∑ z ∈ Q, moment z.1 z.2 := by
      apply Finset.sum_le_sum
      intro z hz
      exact hlower z hz

lemma sum_disjoint_subsets_le_pairwise_total
    {I : Type*} [Fintype I] [DecidableEq I]
    (moment : I → I → ℝ) (P Q : Finset (I × I))
    (hPQ : Disjoint P Q) (hnonneg : ∀ r s, 0 ≤ moment r s) :
    (∑ z ∈ P, moment z.1 z.2) +
        ∑ z ∈ Q, moment z.1 z.2 ≤
      ∑ r : I, ∑ s : I, moment r s := by
  rw [← Finset.sum_union hPQ]
  calc
    ∑ z ∈ P ∪ Q, moment z.1 z.2 ≤
        ∑ z ∈ (Finset.univ : Finset (I × I)), moment z.1 z.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro z _ _
      exact hnonneg z.1 z.2
    _ = ∑ r : I, ∑ s : I, moment r s := by
      rw [Fintype.sum_prod_type]

lemma unequal_pair_card_ge_sixteen_of_fiber_bounds
    {A : Type*} [DecidableEq A] (coeff : ZMod 13 → A)
    (D : Finset (ZMod 13)) (hDcard : D.card = 5)
    (hzeroD : (0 : ZMod 13) ∈ D)
    (hzeroFiber : (D.filter fun r => coeff r = coeff 0).card = 1)
    (hother : ∀ r ∈ D, coeff r ≠ coeff 0 →
      (D.filter fun s => coeff s = coeff r).card ≤ 2) :
    16 ≤ ((D.product D).filter fun z => coeff z.1 ≠ coeff z.2).card := by
  classical
  let E : Finset (ZMod 13 × ZMod 13) :=
    (D.product D).filter fun z => coeff z.1 = coeff z.2
  have hmaps : (E : Set (ZMod 13 × ZMod 13)).MapsTo Prod.fst D := by
    intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  have hEcard : E.card =
      ∑ r ∈ D, (D.filter fun s => coeff s = coeff r).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro r hrD
    apply Finset.card_bij (fun z _ => z.2)
    · intro z hz
      have hzOuter := Finset.mem_filter.mp hz
      have hzE := Finset.mem_filter.mp hzOuter.1
      refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hzE.1).2, ?_⟩
      rw [hzOuter.2] at hzE
      exact hzE.2.symm
    · intro z hz w hw hsecond
      apply Prod.ext
      · exact (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm
      · exact hsecond
    · intro s hs
      refine ⟨(r, s), ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hrD, (Finset.mem_filter.mp hs).1⟩, ?_⟩, rfl⟩
      exact (Finset.mem_filter.mp hs).2.symm
  have hzeroClass : D.filter (fun s => coeff s = coeff 0) = {0} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hzeroFiber
    have hzero : (0 : ZMod 13) ∈ D.filter (fun s => coeff s = coeff 0) :=
      Finset.mem_filter.mpr ⟨hzeroD, rfl⟩
    have hxzero : x = 0 := by
      have hzero' : (0 : ZMod 13) ∈ ({x} : Finset (ZMod 13)) := by
        rw [← hx]
        exact hzero
      exact (Finset.mem_singleton.mp hzero').symm
    simpa [hxzero] using hx
  have hfiber_bound (r : ZMod 13) (hrD : r ∈ D) :
      (D.filter fun s => coeff s = coeff r).card ≤ if r = 0 then 1 else 2 := by
    by_cases hrzero : r = 0
    · subst r
      simp [hzeroFiber]
    · rw [if_neg hrzero]
      apply hother r hrD
      intro hre
      have hrClass : r ∈ D.filter fun s => coeff s = coeff 0 :=
        Finset.mem_filter.mpr ⟨hrD, hre⟩
      rw [hzeroClass] at hrClass
      exact hrzero (Finset.mem_singleton.mp hrClass)
  have hEcard_le : E.card ≤ 9 := by
    rw [hEcard]
    calc
      ∑ r ∈ D, (D.filter fun s => coeff s = coeff r).card ≤
          ∑ r ∈ D, if r = 0 then 1 else 2 := by
            apply Finset.sum_le_sum
            intro r hrD
            exact hfiber_bound r hrD
      _ = 9 := by
        let weight : ZMod 13 → ℕ := fun r => if r = 0 then 1 else 2
        have herase_card : (D.erase 0).card = 4 := by
          rw [Finset.card_erase_of_mem hzeroD, hDcard]
        have herase_sum : ∑ r ∈ D.erase 0, weight r = 8 := by
          calc
            ∑ r ∈ D.erase 0, weight r = ∑ _r ∈ D.erase 0, 2 := by
              apply Finset.sum_congr rfl
              intro r hr
              have hrzero : r ≠ 0 := (Finset.mem_erase.mp hr).1
              simp only [weight, if_neg hrzero]
            _ = 8 := by simp [herase_card]
        have hsplit := Finset.sum_erase_add (s := D) (f := weight) hzeroD
        change (∑ r ∈ D.erase 0, weight r) + weight 0 =
          ∑ r ∈ D, weight r at hsplit
        rw [herase_sum] at hsplit
        norm_num [weight] at hsplit
        simpa only [weight] using hsplit.symm
  have hpartition :
      ((D.product D).filter fun z => coeff z.1 ≠ coeff z.2).card + E.card = 25 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := D.product D)
      (fun z : ZMod 13 × ZMod 13 => coeff z.1 ≠ coeff z.2)
    have hcomplement :
        (D.product D).filter (fun z => ¬coeff z.1 ≠ coeff z.2) = E := by
      apply Finset.ext
      intro z
      simp only [E, Finset.mem_filter, not_ne_iff]
    rw [hcomplement] at h
    have hproduct : (D.product D).card = 25 := by
      simp only [Finset.product_eq_sprod, Finset.card_product, hDcard]
    rw [hproduct] at h
    exact h
  omega

set_option maxHeartbeats 1000000 in
theorem squarefree_support_card_five_is_uniform
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 13)]
    [IsCyclotomicExtension {13 * m} ℚ K]
    (hpm : Nat.Coprime 13 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 13,
        IsCyclotomicExtension.zeta (13 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 13 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (13 * m) ℚ K ^ 13) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (iota : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖iota (g β)‖ ^ 2 < 4)
    (r₀ : ZMod 13) (D : Finset (ZMod 13))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 13 m f r ≠
        Cassels.squarefreeCoeff (K := K) 13 m f r₀)
    (hDcard : D.card = 5)
    (hneg : ∀ r s : ZMod 13,
      Cassels.squarefreeCoeff (K := K) 13 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 13 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 13 m f r =
          Cassels.squarefreeCoeff (K := K) 13 m f s) :
    PeriodEnergy.NegationStable D ∧
      (∀ r ∈ D, ∀ s ∈ D,
        Cassels.squarefreeCoeff (K := K) 13 m f r =
          Cassels.squarefreeCoeff (K := K) 13 m f s) ∧
      ∀ r ∈ D, IsOfFinOrder
        (Cassels.squarefreeCoeff (K := K) 13 m f r -
          Cassels.squarefreeCoeff (K := K) 13 m f r₀) := by
  classical
  letI : NeZero 13 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {13 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 13 → K := Cassels.squarefreeCoeff (K := K) 13 m f
  let moment : ZMod 13 → ZMod 13 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖iota (u (coeff r - coeff s))‖ ^ 2
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ *
    ∑ u : G, ‖iota (u β)‖ ^ 2
  let d : ZMod 13 → K := fun r => coeff r - coeff r₀
  let mu : ZMod 13 → ℝ := fun r => moment r r₀
  have htotal : 2 * ((13 : ℝ) - 1) * M =
      ∑ r : ZMod 13, ∑ s : ZMod 13, moment r s := by
    dsimp only [G, coeff, moment, M]
    convert Cassels.squarefree_absolute_moment_pairwise 13 m hpm f hβ iota using 1
    all_goals norm_num
  have htotal_lt :
      (∑ r : ZMod 13, ∑ s : ZMod 13, moment r s) < 96 := by
    rw [← htotal]
    change M < 4 at hM
    norm_num
    linarith
  have heach (r s : ZMod 13) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f s))
      (sub_ne_zero.mpr hrs) iota
  have hnonneg (r s : ZMod 13) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  have hsymm (r s : ZMod 13) : moment r s = moment s r := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [show coeff r - coeff s = -(coeff s - coeff r) by ring]
    rw [map_neg, map_neg, norm_neg]
  let C : Finset (ZMod 13) := Finset.univ \ D
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hCcard : C.card = 8 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hbase (r : ZMod 13) (hr : r ∈ C) : coeff r = coeff r₀ := by
    have hrD : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rw [hDdef] at hrD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] using hrD
  have hsupport (r : ZMod 13) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    exact (Finset.mem_filter.mp hr).2
  have hr₀C : r₀ ∈ C := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hDdef]
    simp
  let N : Finset (ZMod 13) := PeriodEnergy.dilate (-1) C
  have hNcard : N.card = 8 := by
    rw [show N.card = C.card from
      PeriodOrbit.dilate_card_eq (-1 : ZMod 13) (by norm_num) C, hCcard]
  have hNmem (r : ZMod 13) : r ∈ N ↔ coeff r = coeff (-r₀) := by
    constructor
    · intro hr
      obtain ⟨s, hsC, hsr⟩ := Finset.mem_image.mp hr
      have hrs : r = -s := by simpa only [neg_one_mul] using hsr.symm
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
    have hinter : (C ∩ N).Nonempty :=
      Finset.inter_nonempty_of_card_lt_card_add_card
        (Finset.subset_univ C) (Finset.subset_univ N) (by
          rw [Finset.card_univ, ZMod.card, hCcard, hNcard]
          omega)
    obtain ⟨x, hxinter⟩ := hinter
    obtain ⟨hxC, hxN⟩ := Finset.mem_inter.mp hxinter
    exact ((hNmem x).mp hxN).symm.trans (hbase x hxC)
  have hDneg : PeriodEnergy.NegationStable D := by
    intro r
    rw [hDdef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : coeff (-r) = coeff (-r₀) ↔ coeff r = coeff r₀ := by
      simpa only [coeff] using hneg r r₀
    rw [hbase_neg] at heq
    exact not_congr heq
  have hzeroD : (0 : ZMod 13) ∈ D :=
    zero_mem_of_negationStable_card_five D hDneg hDcard
  have hstar (u : G) (r : ZMod 13) :
      star (iota (u (d r))) = iota (u (d (-r))) := by
    have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
      13 m hpm f hβ hβ_real (iota.comp u.toRingHom) r r₀
    change star (iota (u (coeff r - coeff r₀))) =
      iota (u (coeff (-r) - coeff (-r₀))) at h
    rw [hbase_neg] at h
    simpa only [d] using h
  let P : Finset (ZMod 13 × ZMod 13) := C.product D ∪ D.product C
  have hPdisjoint : Disjoint (C.product D) (D.product C) := by
    rw [Finset.disjoint_left]
    intro z hzCD hzDC
    obtain ⟨hzC, hzD⟩ := Finset.mem_product.mp hzCD
    obtain ⟨hzD', hzC'⟩ := Finset.mem_product.mp hzDC
    exact (Finset.disjoint_left.mp hCD hzC hzD').elim
  have hPsum :
      ∑ z ∈ P, moment z.1 z.2 = 16 * ∑ r ∈ D, mu r := by
    have hfirst : ∑ z ∈ C.product D, moment z.1 z.2 =
        8 * ∑ r ∈ D, mu r := by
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
        _ = 8 * ∑ y ∈ D, mu y := by simp [hCcard]
    have hsecond : ∑ z ∈ D.product C, moment z.1 z.2 =
        8 * ∑ r ∈ D, mu r := by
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
        _ = 8 * ∑ x ∈ D, mu x := by
          simp [hCcard, Finset.mul_sum]
    change ∑ z ∈ C.product D ∪ D.product C, moment z.1 z.2 = _
    simp only [Finset.product_eq_sprod]
    rw [Finset.product_eq_sprod] at hfirst hsecond
    have hPdisjoint' : Disjoint (C ×ˢ D) (D ×ˢ C) := by
      simpa only [Finset.product_eq_sprod] using hPdisjoint
    rw [Finset.sum_union hPdisjoint', hfirst, hsecond]
    ring
  have hP_le_total :
      (∑ z ∈ P, moment z.1 z.2) ≤
        ∑ r : ZMod 13, ∑ s : ZMod 13, moment r s := by
    calc
      ∑ z ∈ P, moment z.1 z.2 ≤
          ∑ z ∈ (Finset.univ : Finset (ZMod 13 × ZMod 13)),
            moment z.1 z.2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro z _ _
              exact hnonneg z.1 z.2
      _ = ∑ r : ZMod 13, ∑ s : ZMod 13, moment r s := by
        rw [Fintype.sum_prod_type]
  have hmu_sum : ∑ r ∈ D, mu r < 6 := by
    rw [hPsum] at hP_le_total
    nlinarith [htotal_lt]
  have hmu_lower (r : ZMod 13) (hrD : r ∈ D) : 1 ≤ mu r := by
    exact heach r r₀ (hsupport r hrD)
  have hmu_neg (r : ZMod 13) : mu (-r) = mu r := by
    have h := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
      13 m hpm f hβ hβ_real iota r r₀
    simpa only [mu, moment, coeff, G, hbase_neg] using h
  have hnonzero_mu_lt (r : ZMod 13) (hrD : r ∈ D) (hrzero : r ≠ 0) :
      mu r < (3 : ℝ) / 2 := by
    have hrneg : r ≠ -r := by
      intro hre
      have hself : -r = r := hre.symm
      exact hrzero ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
        (p := 13) (by norm_num) r).mp hself)
    let T : Finset (ZMod 13) := {r, -r}
    let E : Finset (ZMod 13) := D \ T
    have hTsub : T ⊆ D := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hrD
      · exact (hDneg r).mpr hrD
    have hTcard : T.card = 2 := by simp [T, hrneg]
    have hEcard : E.card = 3 := by
      dsimp [E]
      rw [Finset.card_sdiff_of_subset hTsub, hDcard, hTcard]
    have hElower : (3 : ℝ) ≤ ∑ x ∈ E, mu x := by
      calc
        (3 : ℝ) = ∑ _x ∈ E, (1 : ℝ) := by simp [hEcard]
        _ ≤ ∑ x ∈ E, mu x := by
          apply Finset.sum_le_sum
          intro x hxE
          exact hmu_lower x (Finset.mem_sdiff.mp hxE).1
    have hTE : Disjoint T E := by
      dsimp [E]
      exact Finset.sdiff_disjoint.symm
    have hunion : T ∪ E = D := by
      dsimp [E]
      exact Finset.union_sdiff_of_subset hTsub
    have hsum_split : ∑ x ∈ D, mu x =
        mu r + mu (-r) + ∑ x ∈ E, mu x := by
      rw [← hunion, Finset.sum_union hTE]
      simp [T, hrneg]
    rw [hsum_split, hmu_neg] at hmu_sum
    nlinarith
  have hnonzero_root (r : ZMod 13) (hrD : r ∈ D) (hrzero : r ≠ 0) :
      IsOfFinOrder (d r) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (13 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f r₀))
      (sub_ne_zero.mpr (hsupport r hrD)) iota
    simpa only [d, mu, moment, coeff, G] using hnonzero_mu_lt r hrD hrzero
  have hnonzero_mu_eq_one (r : ZMod 13) (hrD : r ∈ D) (hrzero : r ≠ 0) :
      mu r = 1 := by
    simpa only [mu, moment, d, coeff, G] using
      absolute_moment_eq_one_of_isOfFinOrder (hnonzero_root r hrD hrzero) iota
  have hzero_root : IsOfFinOrder (d 0) := by
    by_contra hnotroot
    have hdzero_ne : d 0 ≠ 0 := by
      simpa only [d] using sub_ne_zero.mpr (hsupport 0 hzeroD)
    have hdzero_int : IsIntegral ℤ (d 0) := by
      exact (Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f 0).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f r₀)
    have hmu_zero_ge : (3 : ℝ) / 2 ≤ mu 0 := by
      by_contra hnot
      apply hnotroot
      apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (13 * m)
        hdzero_int hdzero_ne iota
      simpa only [d, mu, moment, coeff, G] using lt_of_not_ge hnot
    let R : Finset (ZMod 13) := D \ {0}
    have hRcard : R.card = 4 := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset (by simpa using hzeroD), hDcard]
      norm_num
    have hRsum : ∑ r ∈ R, mu r = 4 := by
      calc
        ∑ r ∈ R, mu r = ∑ _r ∈ R, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro r hrR
          exact hnonzero_mu_eq_one r (Finset.mem_sdiff.mp hrR).1
            (by simpa using (Finset.mem_sdiff.mp hrR).2)
        _ = 4 := by simp [hRcard]
    have hzeroR : Disjoint ({0} : Finset (ZMod 13)) R := by
      dsimp [R]
      exact Finset.sdiff_disjoint.symm
    have hunion : ({0} : Finset (ZMod 13)) ∪ R = D := by
      change ({0} : Finset (ZMod 13)) ∪ (D \ {0}) = D
      exact Finset.union_sdiff_of_subset (by
        simpa only [Finset.singleton_subset_iff] using hzeroD)
    have hmu_split : ∑ r ∈ D, mu r = mu 0 + 4 := by
      rw [← hunion, Finset.sum_union hzeroR]
      simp [hRsum]
    have hP_lower : 88 ≤ ∑ z ∈ P, moment z.1 z.2 := by
      rw [hPsum, hmu_split]
      nlinarith
    let Q : Finset (ZMod 13 × ZMod 13) :=
      ({0} : Finset (ZMod 13)).product R ∪
        R.product ({0} : Finset (ZMod 13))
    have hQcard : Q.card = 8 := by
      dsimp [Q]
      simp only [← Finset.product_eq_sprod]
      rw [Cassels.card_cross_pairs ({0} : Finset (ZMod 13)) R hzeroR,
        hRcard]
      norm_num
    have hQdiff (z : ZMod 13 × ZMod 13) (hz : z ∈ Q) :
        coeff z.1 ≠ coeff z.2 := by
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨hzzero, hzR⟩ := Finset.mem_product.mp hz
        have hzfirst : z.1 = 0 := Finset.mem_singleton.mp hzzero
        have hzsecondD : z.2 ∈ D := (Finset.mem_sdiff.mp hzR).1
        have hzsecond0 : z.2 ≠ 0 := by
          simpa using (Finset.mem_sdiff.mp hzR).2
        rw [hzfirst]
        intro heq
        apply hnotroot
        have hd_eq : d 0 = d z.2 := by simp only [d, heq]
        rw [hd_eq]
        exact hnonzero_root z.2 hzsecondD hzsecond0
      · obtain ⟨hzR, hzzero⟩ := Finset.mem_product.mp hz
        have hzsecond : z.2 = 0 := Finset.mem_singleton.mp hzzero
        have hzfirstD : z.1 ∈ D := (Finset.mem_sdiff.mp hzR).1
        have hzfirst0 : z.1 ≠ 0 := by
          simpa using (Finset.mem_sdiff.mp hzR).2
        rw [hzsecond]
        intro heq
        apply hnotroot
        have hd_eq : d 0 = d z.1 := by simp only [d, heq.symm]
        rw [hd_eq]
        exact hnonzero_root z.1 hzfirstD hzfirst0
    have hQ_lower : 8 ≤ ∑ z ∈ Q, moment z.1 z.2 := by
      have h := card_mul_le_sum_on moment Q 1
        (fun z hz => heach z.1 z.2 (hQdiff z hz))
      rw [hQcard] at h
      norm_num at h ⊢
      exact h
    have hPQ : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro z hzP hzQ
      have hzQD : z.1 ∈ D ∧ z.2 ∈ D := by
        rcases Finset.mem_union.mp hzQ with hz | hz
        · obtain ⟨hzzero, hzR⟩ := Finset.mem_product.mp hz
          exact ⟨by simpa [Finset.mem_singleton.mp hzzero] using hzeroD,
            (Finset.mem_sdiff.mp hzR).1⟩
        · obtain ⟨hzR, hzzero⟩ := Finset.mem_product.mp hz
          exact ⟨(Finset.mem_sdiff.mp hzR).1,
            by simpa [Finset.mem_singleton.mp hzzero] using hzeroD⟩
      rcases Finset.mem_union.mp hzP with hz | hz
      · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hz
        exact (Finset.disjoint_left.mp hCD hzC hzQD.1).elim
      · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hz
        exact (Finset.disjoint_left.mp hCD hzC hzQD.2).elim
    have hPQtotal := sum_disjoint_subsets_le_pairwise_total
      moment P Q hPQ hnonneg
    nlinarith [htotal_lt]
  have hmu_eq_one (r : ZMod 13) (hrD : r ∈ D) : mu r = 1 := by
    by_cases hrzero : r = 0
    · subst r
      simpa only [mu, moment, d, coeff, G] using
        absolute_moment_eq_one_of_isOfFinOrder hzero_root iota
    · exact hnonzero_mu_eq_one r hrD hrzero
  have hmu_sum_eq : ∑ r ∈ D, mu r = 5 := by
    calc
      ∑ r ∈ D, mu r = ∑ _r ∈ D, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro r hrD
        exact hmu_eq_one r hrD
      _ = 5 := by simp [hDcard]
  have hP_exact : ∑ z ∈ P, moment z.1 z.2 = 80 := by
    rw [hPsum, hmu_sum_eq]
    norm_num
  have hinternal_contra
      (Q : Finset (ZMod 13 × ZMod 13))
      (hQD : ∀ z ∈ Q, z.1 ∈ D ∧ z.2 ∈ D)
      (hQlower : 16 ≤ ∑ z ∈ Q, moment z.1 z.2) : False := by
    have hPQ : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro z hzP hzQ
      have hzQD := hQD z hzQ
      rcases Finset.mem_union.mp hzP with hz | hz
      · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hz
        exact (Finset.disjoint_left.mp hCD hzC hzQD.1).elim
      · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hz
        exact (Finset.disjoint_left.mp hCD hzC hzQD.2).elim
    have htotal_bound := sum_disjoint_subsets_le_pairwise_total
      moment P Q hPQ hnonneg
    rw [hP_exact] at htotal_bound
    nlinarith [htotal_lt]
  have hzero_uniform : ∀ r ∈ D, coeff r = coeff 0 := by
    by_contra hnotuniform
    push Not at hnotuniform
    obtain ⟨q, hqD, hqzero⟩ := hnotuniform
    let Z : Finset (ZMod 13) := D.filter fun r => coeff r = coeff 0
    have hzeroZ : (0 : ZMod 13) ∈ Z :=
      Finset.mem_filter.mpr ⟨hzeroD, rfl⟩
    have hZneg : PeriodEnergy.NegationStable Z := by
      intro x
      simp only [Z, Finset.mem_filter]
      constructor
      · rintro ⟨hxD, hxcoeff⟩
        refine ⟨(hDneg x).mp hxD, ?_⟩
        exact (hneg x 0).mp (by simpa using hxcoeff)
      · rintro ⟨hxD, hxcoeff⟩
        refine ⟨(hDneg x).mpr hxD, ?_⟩
        have h := (hneg x 0).mpr hxcoeff
        simpa using h
    have hZsub : Z ⊆ D := Finset.filter_subset _ _
    have hqnotZ : q ∉ Z := by
      intro hqZ
      exact hqzero (Finset.mem_filter.mp hqZ).2
    have hZlt : Z.card < 5 := by
      rw [← hDcard]
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨hZsub, fun h => hqnotZ (h.symm ▸ hqD)⟩
    have hZpos : 0 < Z.card := Finset.card_pos.mpr ⟨0, hzeroZ⟩
    have hZcases : Z.card = 1 ∨ Z.card = 2 ∨ Z.card = 3 ∨ Z.card = 4 := by
      omega
    have hZodd : Z.card = 1 ∨ Z.card = 3 := by
      rcases hZcases with hZone | hZtwo | hZthree | hZfour
      · exact Or.inl hZone
      · obtain ⟨x, hxzero, hZform⟩ := Cassels.neg_stable_finset_card_two
          (p := 13) (by norm_num) Z hZneg hZtwo
        have hmem : (0 : ZMod 13) = x ∨ (0 : ZMod 13) = -x := by
          simpa [hZform] using hzeroZ
        rcases hmem with hx | hx
        · exact (hxzero hx.symm).elim
        · exact (hxzero (neg_eq_zero.mp hx.symm)).elim
      · exact Or.inr hZthree
      · let R : Finset (ZMod 13) := D \ Z
        have hRcard : R.card = 1 := by
          dsimp [R]
          rw [Finset.card_sdiff_of_subset hZsub, hDcard, hZfour]
        have hRneg : PeriodEnergy.NegationStable R := by
          intro x
          simp only [R, Finset.mem_sdiff]
          rw [hDneg x, hZneg x]
        have hRform := Cassels.neg_stable_finset_card_one
          (p := 13) (by norm_num) R hRneg hRcard
        have hzeroR : (0 : ZMod 13) ∈ R := by rw [hRform]; simp
        exact ((Finset.mem_sdiff.mp hzeroR).2 hzeroZ).elim
    rcases hZodd with hZone | hZthree
    · let R : Finset (ZMod 13) := D \ Z
      have hRcard : R.card = 4 := by
        dsimp [R]
        rw [Finset.card_sdiff_of_subset hZsub, hDcard, hZone]
      have hZR : Disjoint Z R := by
        dsimp [R]
        exact Finset.sdiff_disjoint.symm
      have hRneg : PeriodEnergy.NegationStable R := by
        intro x
        simp only [R, Finset.mem_sdiff]
        rw [hDneg x, hZneg x]
      have hqR : q ∈ R := Finset.mem_sdiff.mpr ⟨hqD, hqnotZ⟩
      by_cases hRuniform : ∀ x ∈ R, coeff x = coeff q
      · have hqzeroIndex : q ≠ 0 := by
          intro hq
          subst q
          exact hqnotZ hzeroZ
        have hqroot : IsOfFinOrder (d q) := hnonzero_root q hqD hqzeroIndex
        have hdne : d 0 ≠ d q := by
          intro hd
          apply hqzero
          have h := congrArg (fun z : K => z + coeff r₀) hd
          dsimp [d] at h
          simpa only [sub_add_cancel] using h.symm
        have hstarzero : star (iota (d 0)) = iota (d 0) := by
          have h := hstar (1 : G) 0
          change star (iota ((1 : K ≃ₐ[ℚ] K) (d 0))) =
            iota ((1 : K ≃ₐ[ℚ] K) (d (-0))) at h
          simpa only [AlgEquiv.one_apply, neg_zero] using h
        have hstarq : star (iota (d q)) = iota (d q) := by
          have hnegqR : -q ∈ R := (hRneg q).mpr hqR
          have hcoeffneg : coeff (-q) = coeff q := hRuniform (-q) hnegqR
          have hdneg : d (-q) = d q := by simp only [d, hcoeffneg]
          have h := hstar (1 : G) q
          change star (iota ((1 : K ≃ₐ[ℚ] K) (d q))) =
            iota ((1 : K ≃ₐ[ℚ] K) (d (-q))) at h
          simpa only [AlgEquiv.one_apply, hdneg] using h
        have hmoment_four : moment 0 q = 4 := by
          have h := absolute_moment_sub_eq_four_of_real_roots_ne iota hzero_root
            hqroot hstarzero hstarq hdne
          have hdiff : d 0 - d q = coeff 0 - coeff q := by
            dsimp [d]
            ring
          rw [hdiff] at h
          simpa only [moment, G] using h
        let Q : Finset (ZMod 13 × ZMod 13) :=
          Z.product R ∪ R.product Z
        have hQcard : Q.card = 8 := by
          dsimp [Q]
          simp only [← Finset.product_eq_sprod]
          rw [Cassels.card_cross_pairs Z R hZR, hZone, hRcard]
        have hQmoment (z : ZMod 13 × ZMod 13) (hz : z ∈ Q) :
            4 ≤ moment z.1 z.2 := by
          rcases Finset.mem_union.mp hz with hz | hz
          · obtain ⟨hzZ, hzR⟩ := Finset.mem_product.mp hz
            have hzval : coeff z.1 = coeff 0 := (Finset.mem_filter.mp hzZ).2
            have hzRval : coeff z.2 = coeff q := hRuniform z.2 hzR
            have heq : moment z.1 z.2 = moment 0 q := by
              simp only [moment, hzval, hzRval]
            rw [heq, hmoment_four]
          · obtain ⟨hzR, hzZ⟩ := Finset.mem_product.mp hz
            have hzRval : coeff z.1 = coeff q := hRuniform z.1 hzR
            have hzval : coeff z.2 = coeff 0 := (Finset.mem_filter.mp hzZ).2
            have heq : moment z.1 z.2 = moment q 0 := by
              simp only [moment, hzRval, hzval]
            rw [heq, ← hsymm, hmoment_four]
        have hQlower : 16 ≤ ∑ z ∈ Q, moment z.1 z.2 := by
          have hlower := card_mul_le_sum_on moment Q 4 hQmoment
          rw [hQcard] at hlower
          norm_num at hlower ⊢
          linarith
        exact hinternal_contra Q (by
          intro z hz
          rcases Finset.mem_union.mp hz with hz | hz
          · obtain ⟨hzZ, hzR⟩ := Finset.mem_product.mp hz
            exact ⟨hZsub hzZ, (Finset.mem_sdiff.mp hzR).1⟩
          · obtain ⟨hzR, hzZ⟩ := Finset.mem_product.mp hz
            exact ⟨(Finset.mem_sdiff.mp hzR).1, hZsub hzZ⟩) hQlower
      · push Not at hRuniform
        obtain ⟨y, hyR, hyq⟩ := hRuniform
        have hfiber (x : ZMod 13) (hxD : x ∈ D)
            (hxzero : coeff x ≠ coeff 0) :
            (D.filter fun s => coeff s = coeff x).card ≤ 2 := by
          have hxZ : x ∉ Z := by
            intro hx
            exact hxzero (Finset.mem_filter.mp hx).2
          have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxD, hxZ⟩
          have hwitness : ∃ s ∈ D \ (D.filter fun t => coeff t = coeff 0),
              coeff s ≠ coeff x := by
            by_cases hxq : coeff x = coeff q
            · exact ⟨y, by simpa only [R, Z] using hyR,
                fun hyx => hyq (hyx.trans hxq)⟩
            · exact ⟨q, by simpa only [R, Z] using hqR, Ne.symm hxq⟩
          exact fiber_card_le_two_of_zero_fiber_singleton coeff D hDcard
            hDneg hneg hzeroD hZone x hxD hxzero hwitness
        let Q : Finset (ZMod 13 × ZMod 13) :=
          (D.product D).filter fun z => coeff z.1 ≠ coeff z.2
        have hQcard : 16 ≤ Q.card := by
          exact unequal_pair_card_ge_sixteen_of_fiber_bounds
            coeff D hDcard hzeroD hZone hfiber
        have hQlower : 16 ≤ ∑ z ∈ Q, moment z.1 z.2 := by
          have hlower := card_mul_le_sum_on moment Q 1 (by
            intro z hz
            exact heach z.1 z.2 (Finset.mem_filter.mp hz).2)
          norm_num at hlower
          have hQcard' : (16 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQcard
          linarith
        exact hinternal_contra Q (by
          intro z hz
          exact Finset.mem_product.mp (Finset.mem_filter.mp hz).1) hQlower
    · let R : Finset (ZMod 13) := D \ Z
      have hRcard : R.card = 2 := by
        dsimp [R]
        rw [Finset.card_sdiff_of_subset hZsub, hDcard, hZthree]
      have hZR : Disjoint Z R := by
        dsimp [R]
        exact Finset.sdiff_disjoint.symm
      have hRneg : PeriodEnergy.NegationStable R := by
        intro y
        simp only [R, Finset.mem_sdiff]
        rw [hDneg y, hZneg y]
      obtain ⟨x, hxzero, hRform⟩ := Cassels.neg_stable_finset_card_two
        (p := 13) (by norm_num) R hRneg hRcard
      have hxR : x ∈ R := by rw [hRform]; simp
      have hnegxR : -x ∈ R := by rw [hRform]; simp
      have hxD : x ∈ D := (Finset.mem_sdiff.mp hxR).1
      have hnegxD : -x ∈ D := (Finset.mem_sdiff.mp hnegxR).1
      have hxneg : x ≠ -x := by
        intro heq
        have hself : -x = x := heq.symm
        exact hxzero ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
          (p := 13) (by norm_num) x).mp hself)
      have hxnotZ : x ∉ Z := (Finset.mem_sdiff.mp hxR).2
      have hxcoeff : coeff x ≠ coeff 0 := by
        intro heq
        exact hxnotZ (Finset.mem_filter.mpr ⟨hxD, heq⟩)
      by_cases hpair : coeff x = coeff (-x)
      · have hxroot : IsOfFinOrder (d x) := hnonzero_root x hxD hxzero
        have hdne : d 0 ≠ d x := by
          intro hd
          apply hxcoeff
          have h := congrArg (fun z : K => z + coeff r₀) hd
          dsimp [d] at h
          simpa only [sub_add_cancel] using h.symm
        have hstarzero : star (iota (d 0)) = iota (d 0) := by
          have h := hstar (1 : G) 0
          change star (iota ((1 : K ≃ₐ[ℚ] K) (d 0))) =
            iota ((1 : K ≃ₐ[ℚ] K) (d (-0))) at h
          simpa only [AlgEquiv.one_apply, neg_zero] using h
        have hstarx : star (iota (d x)) = iota (d x) := by
          have hdneg : d (-x) = d x := by simp only [d, hpair]
          have h := hstar (1 : G) x
          change star (iota ((1 : K ≃ₐ[ℚ] K) (d x))) =
            iota ((1 : K ≃ₐ[ℚ] K) (d (-x))) at h
          simpa only [AlgEquiv.one_apply, hdneg] using h
        have hmoment_four : moment 0 x = 4 := by
          have h := absolute_moment_sub_eq_four_of_real_roots_ne iota hzero_root
            hxroot hstarzero hstarx hdne
          have hdiff : d 0 - d x = coeff 0 - coeff x := by
            dsimp [d]
            ring
          rw [hdiff] at h
          simpa only [moment, G] using h
        have hRuniform (y : ZMod 13) (hyR : y ∈ R) : coeff y = coeff x := by
          rw [hRform] at hyR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyR
          rcases hyR with rfl | rfl
          · rfl
          · exact hpair.symm
        let Q : Finset (ZMod 13 × ZMod 13) :=
          Z.product R ∪ R.product Z
        have hQcard : Q.card = 12 := by
          dsimp [Q]
          simp only [← Finset.product_eq_sprod]
          rw [Cassels.card_cross_pairs Z R hZR, hZthree, hRcard]
        have hQmoment (z : ZMod 13 × ZMod 13) (hz : z ∈ Q) :
            4 ≤ moment z.1 z.2 := by
          rcases Finset.mem_union.mp hz with hz | hz
          · obtain ⟨hzZ, hzR⟩ := Finset.mem_product.mp hz
            have hzval : coeff z.1 = coeff 0 := (Finset.mem_filter.mp hzZ).2
            have hzRval : coeff z.2 = coeff x := hRuniform z.2 hzR
            have heq : moment z.1 z.2 = moment 0 x := by
              simp only [moment, hzval, hzRval]
            rw [heq, hmoment_four]
          · obtain ⟨hzR, hzZ⟩ := Finset.mem_product.mp hz
            have hzRval : coeff z.1 = coeff x := hRuniform z.1 hzR
            have hzval : coeff z.2 = coeff 0 := (Finset.mem_filter.mp hzZ).2
            have heq : moment z.1 z.2 = moment x 0 := by
              simp only [moment, hzRval, hzval]
            rw [heq, ← hsymm, hmoment_four]
        have hQlower : 16 ≤ ∑ z ∈ Q, moment z.1 z.2 := by
          have hlower := card_mul_le_sum_on moment Q 4 hQmoment
          rw [hQcard] at hlower
          norm_num at hlower ⊢
          linarith
        exact hinternal_contra Q (by
          intro z hz
          rcases Finset.mem_union.mp hz with hz | hz
          · obtain ⟨hzZ, hzR⟩ := Finset.mem_product.mp hz
            exact ⟨hZsub hzZ, (Finset.mem_sdiff.mp hzR).1⟩
          · obtain ⟨hzR, hzZ⟩ := Finset.mem_product.mp hz
            exact ⟨(Finset.mem_sdiff.mp hzR).1, hZsub hzZ⟩) hQlower
      · let qmoment : ℝ := moment 0 x
        let tmoment : ℝ := moment x (-x)
        have hq_lower : 1 ≤ qmoment := heach 0 x hxcoeff.symm
        have ht_lower : 1 ≤ tmoment := heach x (-x) hpair
        have hmoment_neg : moment 0 (-x) = moment 0 x := by
          have h := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
            13 m hpm f hβ hβ_real iota 0 x
          simpa only [moment, coeff, G, neg_zero] using h
        let Q : Finset (ZMod 13 × ZMod 13) :=
          Z.product R ∪ R.product Z
        let T : Finset (ZMod 13 × ZMod 13) := {(x, -x), (-x, x)}
        have hQcard : Q.card = 12 := by
          dsimp [Q]
          simp only [← Finset.product_eq_sprod]
          rw [Cassels.card_cross_pairs Z R hZR, hZthree, hRcard]
        have hTcard : T.card = 2 := by simp [T, hxneg]
        have hQterm (z : ZMod 13 × ZMod 13) (hz : z ∈ Q) :
            moment z.1 z.2 = qmoment := by
          rcases Finset.mem_union.mp hz with hz | hz
          · obtain ⟨hzZ, hzR⟩ := Finset.mem_product.mp hz
            have hzval : coeff z.1 = coeff 0 := (Finset.mem_filter.mp hzZ).2
            rw [hRform] at hzR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
            rcases hzR with hx | hnegx
            · rw [hx]
              simp only [qmoment, moment, hzval]
            · rw [hnegx]
              simpa only [qmoment, moment, hzval] using hmoment_neg
          · obtain ⟨hzR, hzZ⟩ := Finset.mem_product.mp hz
            have hzval : coeff z.2 = coeff 0 := (Finset.mem_filter.mp hzZ).2
            rw [hRform] at hzR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
            rcases hzR with hx | hnegx
            · rw [hx]
              simpa only [qmoment, moment, hzval] using hsymm x 0
            · rw [hnegx, hsymm]
              simpa only [qmoment, moment, hzval] using hmoment_neg
        have hTterm (z : ZMod 13 × ZMod 13) (hz : z ∈ T) :
            moment z.1 z.2 = tmoment := by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rfl
          · exact hsymm (-x) x
        have hQT : Disjoint Q T := by
          rw [Finset.disjoint_left]
          intro z hzQ hzT
          have hzQclasses :
              (z.1 ∈ Z ∧ z.2 ∈ R) ∨ (z.1 ∈ R ∧ z.2 ∈ Z) := by
            rcases Finset.mem_union.mp hzQ with hz | hz
            · exact Or.inl (Finset.mem_product.mp hz)
            · exact Or.inr (Finset.mem_product.mp hz)
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT
          rcases hzT with rfl | rfl <;> rcases hzQclasses with hz | hz
          · exact (Finset.disjoint_left.mp hZR hz.1 hxR).elim
          · exact (Finset.disjoint_left.mp hZR hz.2 hnegxR).elim
          · exact (Finset.disjoint_left.mp hZR hz.1 hnegxR).elim
          · exact (Finset.disjoint_left.mp hZR hz.2 hxR).elim
        let U : Finset (ZMod 13 × ZMod 13) := Q ∪ T
        have hUsum : ∑ z ∈ U, moment z.1 z.2 =
            12 * qmoment + 2 * tmoment := by
          dsimp [U]
          rw [Finset.sum_union hQT]
          have hQsum : ∑ z ∈ Q, moment z.1 z.2 = 12 * qmoment := by
            calc
              ∑ z ∈ Q, moment z.1 z.2 = ∑ _z ∈ Q, qmoment := by
                apply Finset.sum_congr rfl
                intro z hz
                exact hQterm z hz
              _ = 12 * qmoment := by simp [hQcard]
          have hTsum : ∑ z ∈ T, moment z.1 z.2 = 2 * tmoment := by
            calc
              ∑ z ∈ T, moment z.1 z.2 = ∑ _z ∈ T, tmoment := by
                apply Finset.sum_congr rfl
                intro z hz
                exact hTterm z hz
              _ = 2 * tmoment := by simp [hTcard]
          rw [hQsum, hTsum]
        have hUQD (z : ZMod 13 × ZMod 13) (hz : z ∈ U) :
            z.1 ∈ D ∧ z.2 ∈ D := by
          rcases Finset.mem_union.mp hz with hzQ | hzT
          · rcases Finset.mem_union.mp hzQ with hz | hz
            · obtain ⟨hzZ, hzR⟩ := Finset.mem_product.mp hz
              exact ⟨hZsub hzZ, (Finset.mem_sdiff.mp hzR).1⟩
            · obtain ⟨hzR, hzZ⟩ := Finset.mem_product.mp hz
              exact ⟨(Finset.mem_sdiff.mp hzR).1, hZsub hzZ⟩
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT
            rcases hzT with rfl | rfl
            · exact ⟨hxD, hnegxD⟩
            · exact ⟨hnegxD, hxD⟩
        have hPU : Disjoint P U := by
          rw [Finset.disjoint_left]
          intro z hzP hzU
          have hzUD := hUQD z hzU
          rcases Finset.mem_union.mp hzP with hz | hz
          · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hz
            exact (Finset.disjoint_left.mp hCD hzC hzUD.1).elim
          · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hz
            exact (Finset.disjoint_left.mp hCD hzC hzUD.2).elim
        have htotal_budget := sum_disjoint_subsets_le_pairwise_total
          moment P U hPU hnonneg
        rw [hP_exact, hUsum] at htotal_budget
        have hbudget : 12 * qmoment + 2 * tmoment < 16 := by
          nlinarith [htotal_lt]
        have hq_lt : qmoment < (3 : ℝ) / 2 := by
          nlinarith
        let e : K := d 0 - d x
        have he_int : IsIntegral ℤ e := by
          dsimp [e, d]
          exact ((Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f 0).sub
            (Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f r₀)).sub
              ((Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f x).sub
                (Cassels.squarefreeCoeff_isIntegral (K := K) 13 m f r₀))
        have he_ne : e ≠ 0 := by
          dsimp [e, d]
          rw [sub_sub_sub_cancel_right]
          exact sub_ne_zero.mpr hxcoeff.symm
        have he_root : IsOfFinOrder e := by
          apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
            (13 * m) he_int he_ne iota
          simpa only [e, d, qmoment, moment, coeff, G,
            sub_sub_sub_cancel_right] using hq_lt
        have hq_eq : qmoment = 1 := by
          simpa only [e, d, qmoment, moment, coeff, G,
            sub_sub_sub_cancel_right] using
            absolute_moment_eq_one_of_isOfFinOrder he_root iota
        have hroot_normSq (u : G) {v : K} (hv : IsOfFinOrder v) :
            Complex.normSq (iota (u v)) = 1 := by
          rw [Complex.normSq_eq_norm_sq]
          obtain ⟨k, hk, hvk⟩ := isOfFinOrder_iff_pow_eq_one.mp hv
          have hp : (iota (u v)) ^ k = 1 := by
            rw [← map_pow, ← map_pow, hvk, map_one, map_one]
          rw [Complex.norm_eq_one_of_pow_eq_one hp hk.ne']
          norm_num
        have hpoint (u : G) :
            ‖iota (u (coeff x - coeff (-x)))‖ ^ 2 = 3 := by
          have hgeom := normSq_sub_star_eq_three_of_unit_triangle
            (iota (u (d 0))) (iota (u (d x)))
            (by simpa using hstar u 0)
            (hroot_normSq u hzero_root)
            (hroot_normSq u (hnonzero_root x hxD hxzero))
            (by
              simpa only [e, map_sub] using hroot_normSq u he_root)
          have hdiff : d x - d (-x) = coeff x - coeff (-x) := by
            dsimp [d]
            ring
          have himage :
              iota (u (coeff x - coeff (-x))) =
                iota (u (d x)) - star (iota (u (d x))) := by
            calc
              iota (u (coeff x - coeff (-x))) =
                  iota (u (d x - d (-x))) := by rw [hdiff]
              _ = iota (u (d x)) - iota (u (d (-x))) := by simp
              _ = iota (u (d x)) - star (iota (u (d x))) := by
                rw [hstar u x]
          rw [← Complex.normSq_eq_norm_sq]
          rw [himage]
          exact hgeom
        have ht_eq : tmoment = 3 := by
          dsimp [tmoment, moment]
          simp_rw [hpoint]
          simp
        rw [hq_eq, ht_eq] at hbudget
        norm_num at hbudget
  refine ⟨hDneg, ?_, ?_⟩
  · intro r hrD s hsD
    exact (hzero_uniform r hrD).trans (hzero_uniform s hsD).symm
  · intro r hrD
    by_cases hrzero : r = 0
    · subst r
      simpa only [d, coeff] using hzero_root
    · simpa only [d, coeff] using hnonzero_root r hrD hrzero

theorem no_five_images_of_squarefree_support_card_five
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 13)]
    [IsCyclotomicExtension {13 * m} ℚ K]
    (hpm : Nat.Coprime 13 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 13,
        IsCyclotomicExtension.zeta (13 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 13 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (13 * m) ℚ K ^ 13) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (iota : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖iota (u β)‖ ^ 2 < 4)
    (r₀ : ZMod 13) (D : Finset (ZMod 13))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 13 m f r ≠
        Cassels.squarefreeCoeff (K := K) 13 m f r₀)
    (hDcard : D.card = 5)
    (hneg : ∀ r s : ZMod 13,
      Cassels.squarefreeCoeff (K := K) 13 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 13 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 13 m f r =
          Cassels.squarefreeCoeff (K := K) 13 m f s)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) 13 m r *
        (Cassels.squarefreeCoeff (K := K) 13 m f r -
          Cassels.squarefreeCoeff (K := K) 13 m f r₀))
    (g a b c : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (hc_ne : c β ≠ β) (hcg_ne : c β ≠ g β)
    (hca_ne : c β ≠ a β) (hcb_ne : c β ≠ b β) : False := by
  classical
  obtain ⟨hDneg, huniform, hroot⟩ := squarefree_support_card_five_is_uniform
    m hpm f hβ hβ_real iota hM r₀ D hDdef hDcard hneg
  have hDnonempty : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hD
    rw [hD] at hDcard
    norm_num at hDcard
  obtain ⟨x, hxD⟩ := hDnonempty
  let d : K := Cassels.squarefreeCoeff (K := K) 13 m f x -
    Cassels.squarefreeCoeff (K := K) 13 m f r₀
  have hdroot : IsOfFinOrder d := by
    simpa only [d] using hroot x hxD
  have hformd : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) 13 m r * d := by
    rw [hformula]
    apply Finset.sum_congr rfl
    intro r hrD
    rw [huniform r hrD x hxD]
  exact ExceptionalThirteen.no_five_images_of_uniform_squarefree_thirteen
    (K := K) m hpm hβ_real hβ_bounds D hDneg (Or.inl hDcard) hdroot hformd
    g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
    hc_ne hcg_ne hca_ne hcb_ne

end Submission.SquarefreeThirteenFive
