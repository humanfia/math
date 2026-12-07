import Submission.RepeatedOneTerm
import Submission.SquarefreeOneTerm
import Submission.SmallHouse

namespace Submission.Cassels

open NumberField
open scoped ZMod

lemma isOfFinOrder_map_of_injective
    {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) {x : M} (hx : IsOfFinOrder x) : IsOfFinOrder (f x) := by
  rw [isOfFinOrder_iff_pow_eq_one] at hx ⊢
  obtain ⟨k, hk, hxk⟩ := hx
  exact ⟨k, hk, by rw [← map_pow, hxk, map_one]⟩

lemma house_mul_eq_of_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {u x : K} (hu : IsOfFinOrder u) : house (u * x) = house x := by
  rw [NumberField.house_eq_sup', NumberField.house_eq_sup']
  norm_cast
  apply Finset.sup'_congr Finset.univ_nonempty rfl
  intro σ _
  apply NNReal.eq
  change ‖σ (u * x)‖ = ‖σ x‖
  rw [map_mul, norm_mul]
  obtain ⟨k, hk, huk⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have hσpow : (σ u) ^ k = 1 := by rw [← map_pow, huk, map_one]
  rw [Complex.norm_eq_one_of_pow_eq_one hσpow (by omega), one_mul]

lemma isCyclotomicExtension_of_algebra_eq
    {S : Set ℕ} {A B : Type*} [CommRing A] [CommRing B]
    (alg₁ alg₂ : Algebra A B) (halg : alg₁ = alg₂)
    (h : @IsCyclotomicExtension S A B _ _ alg₁) :
    @IsCyclotomicExtension S A B _ _ alg₂ := by
  exact halg ▸ h

lemma isIntegral_intermediateField_of_isIntegral_val
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) (x : F)
    (hx : IsIntegral ℤ (x : K)) : IsIntegral ℤ x := by
  rw [IsIntegral] at hx ⊢
  apply RingHom.IsIntegralElem.of_map (f := algebraMap ℤ F)
    (g := SubringClass.subtype F) Subtype.val_injective
  have hcomp : (SubringClass.subtype F).comp (algebraMap ℤ F) =
      algebraMap ℤ K := by
    ext z
    simp
  rw [hcomp]
  exact hx

lemma lowerCyclotomicField_isCyclotomic
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K] :
    IsCyclotomicExtension {m} ℚ (lowerCyclotomicField (K := K) p m) := by
  let ζ : K := IsCyclotomicExtension.zeta (p * m) ℚ K
  have hζm : IsPrimitiveRoot (ζ ^ p) m :=
    (IsCyclotomicExtension.zeta_spec (p * m) ℚ K).pow
      (NeZero.pos (p * m)) rfl
  let F := lowerCyclotomicField (K := K) p m
  have hcycl : @IsCyclotomicExtension {m} ℚ F _ _ F.algebra' :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      m ℚ K F hζm).2 rfl
  exact isCyclotomicExtension_of_algebra_eq F.algebra'
    (inferInstance : Algebra ℚ F) (Subsingleton.elim _ _) hcycl

lemma squarefreeWeight_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K] (r : ZMod p) :
    IsOfFinOrder (squarefreeWeight (K := K) p m r) := by
  rw [squarefreeWeight, algebraicPhaseChar, AddChar.zmodChar_apply]
  exact (algebraicPhaseRoot_isPrimitive (K := K) p m).isOfFinOrder
    (NeZero.ne p) |>.pow

lemma isOfFinOrder_of_conductor_one
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsCyclotomicExtension {1} ℚ K] {β : K}
    (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0)
    (hβ_house : house β ^ 2 < (3 : ℝ) / 2) : IsOfFinOrder β := by
  obtain ⟨f, hfdeg, hβ⟩ :=
    CyclotomicRepresentation.exists_int_polynomial_eval_zeta_eq 1 hβ_int
  have hf0 : f.natDegree = 0 := by
    norm_num at hfdeg
    omega
  have hfC := Polynomial.eq_C_of_natDegree_eq_zero hf0
  rw [hfC, Polynomial.eval₂_C] at hβ
  let z : ℤ := f.coeff 0
  have hβz : (z : K) = β := by simpa [z] using hβ
  have hz_ne : z ≠ 0 := by
    intro hz
    apply hβ_ne
    rw [← hβz, hz]
    simp
  have hz_house : house (z : K) ^ 2 < (3 : ℝ) / 2 := by
    rw [hβz]
    exact hβ_house
  have hzabs_lt : |z| < 2 := by
    rw [NumberField.house_intCast] at hz_house
    have hzabs_nonneg : (0 : ℝ) ≤ (|z| : ℤ) := by positivity
    have hzabs_lt_real : ((|z| : ℤ) : ℝ) < 2 := by nlinarith
    exact_mod_cast hzabs_lt_real
  have hz_bounds := abs_lt.mp hzabs_lt
  have hz : z = 1 ∨ z = -1 := by omega
  rcases hz with hz | hz
  · rw [← hβz, hz, isOfFinOrder_iff_pow_eq_one]
    exact ⟨1, by norm_num⟩
  · rw [← hβz, hz]
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num⟩

theorem isOfFinOrder_of_house_sq_lt_three_halves (n : ℕ) :
    ∀ {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
      [NeZero n] [IsCyclotomicExtension {n} ℚ K] {β : K},
      IsIntegral ℤ β → β ≠ 0 → house β ^ 2 < (3 : ℝ) / 2 →
        IsOfFinOrder β := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro K _ _ _ _ _ β hβ_int hβ_ne hβ_house
      by_cases hn : n = 1
      · subst n
        exact isOfFinOrder_of_conductor_one hβ_int hβ_ne hβ_house
      obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hn
      obtain ⟨m, rfl⟩ := hpdiv
      letI : NeZero p := ⟨hp.ne_zero⟩
      letI : Fact p.Prime := ⟨hp⟩
      have hm_ne : m ≠ 0 := by
        intro hm
        subst m
        exact (NeZero.ne (p * 0)) (by simp)
      letI : NeZero m := ⟨hm_ne⟩
      have hm_lt : m < p * m := by
        simpa using (Nat.mul_lt_mul_right (NeZero.pos m)).2 hp.one_lt
      obtain ⟨f, -, hdecomp⟩ :=
        CyclotomicRepresentation.exists_int_polynomial_residue_decomposition
          (p * m) hβ_int
      have hβ_decomp := hdecomp p hp.pos
      letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
      let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
      have hsqrt_nonneg : (0 : ℝ) ≤ 3 / 2 := by norm_num
      have hsqrt_sq : Real.sqrt ((3 : ℝ) / 2) ^ 2 = (3 : ℝ) / 2 :=
        Real.sq_sqrt hsqrt_nonneg
      have hβ_sqrt : house β < Real.sqrt ((3 : ℝ) / 2) := by
        have hhouse_nonneg := NumberField.house_nonneg β
        have hsqrt_pos : 0 < Real.sqrt ((3 : ℝ) / 2) := Real.sqrt_pos.2 (by norm_num)
        nlinarith
      have hM := OrbitMoments.absolute_second_moment_lt_sq_of_house_lt hβ_sqrt ι
      rw [hsqrt_sq] at hM
      let F := lowerCyclotomicField (K := K) p m
      letI : IsCyclotomicExtension {m} ℚ F :=
        lowerCyclotomicField_isCyclotomic p m
      by_cases hpm : p ∣ m
      · obtain ⟨e, he_ne, hother, hformula, he_lower⟩ :=
          exists_repeated_one_term_descent_of_moment_lt_three_halves
            p m hpm f hβ_decomp hβ_ne ι hM
        let γ : F := ⟨residueBlock (K := K) p m f e, he_lower⟩
        have hγ_int : IsIntegral ℤ γ := by
          exact isIntegral_intermediateField_of_isIntegral_val F γ
            (residueBlock_isIntegral (K := K) p m f e)
        have hγ_ne : γ ≠ 0 := by
          intro hγ
          apply he_ne
          exact congrArg Subtype.val hγ
        have hu : IsOfFinOrder
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ e.val) :=
          ((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).isOfFinOrder
            (NeZero.ne (p * m))).pow
        have hhouse_formula :
            house β = house (residueBlock (K := K) p m f e) := by
          rw [hformula, house_mul_eq_of_isOfFinOrder hu]
        have hγ_coe : algebraMap F K γ = residueBlock (K := K) p m f e := rfl
        have hhouse_tower : house (algebraMap F K γ) = house γ :=
          SmallHouse.house_algebraMap_eq (K := F) (L := K) γ
        have hγ_house : house γ ^ 2 < (3 : ℝ) / 2 := by
          rw [← hhouse_tower, hγ_coe, ← hhouse_formula]
          exact hβ_house
        have hγ_order : IsOfFinOrder γ :=
          ih m hm_lt hγ_int hγ_ne hγ_house
        have hγ_order_K : IsOfFinOrder (algebraMap F K γ) :=
          isOfFinOrder_map_of_injective (algebraMap F K).toMonoidHom hγ_order
        rw [hformula]
        exact hu.mul (by simpa only [hγ_coe] using hγ_order_K)
      · have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
        obtain ⟨e, r₀, her₀, hcommon, hformula⟩ :=
          exists_squarefree_one_term_descent_of_moment_lt_three_halves
            p m hcop f hβ_decomp hβ_ne ι hM
        have he_lower := squarefreeCoeff_mem_lower (K := K) p m hcop f e
        have hr₀_lower := squarefreeCoeff_mem_lower (K := K) p m hcop f r₀
        let γ : F := ⟨squarefreeCoeff (K := K) p m f e -
          squarefreeCoeff (K := K) p m f r₀, sub_mem he_lower hr₀_lower⟩
        have hγ_int : IsIntegral ℤ γ := by
          exact isIntegral_intermediateField_of_isIntegral_val F γ
            ((squarefreeCoeff_isIntegral (K := K) p m f e).sub
              (squarefreeCoeff_isIntegral (K := K) p m f r₀))
        have hu := squarefreeWeight_isOfFinOrder (K := K) p m e
        have hγ_ne : γ ≠ 0 := by
          intro hγ
          apply hβ_ne
          rw [hformula]
          have hval := congrArg Subtype.val hγ
          change squarefreeCoeff (K := K) p m f e -
              squarefreeCoeff (K := K) p m f r₀ = 0 at hval
          rw [hval, mul_zero]
        have hhouse_formula : house β =
            house (squarefreeCoeff (K := K) p m f e -
              squarefreeCoeff (K := K) p m f r₀) := by
          rw [hformula, house_mul_eq_of_isOfFinOrder hu]
        have hγ_coe : algebraMap F K γ =
            squarefreeCoeff (K := K) p m f e -
              squarefreeCoeff (K := K) p m f r₀ := rfl
        have hhouse_tower : house (algebraMap F K γ) = house γ :=
          SmallHouse.house_algebraMap_eq (K := F) (L := K) γ
        have hγ_house : house γ ^ 2 < (3 : ℝ) / 2 := by
          rw [← hhouse_tower, hγ_coe, ← hhouse_formula]
          exact hβ_house
        have hγ_order : IsOfFinOrder γ :=
          ih m hm_lt hγ_int hγ_ne hγ_house
        have hγ_order_K : IsOfFinOrder (algebraMap F K γ) :=
          isOfFinOrder_map_of_injective (algebraMap F K).toMonoidHom hγ_order
        rw [hformula]
        exact hu.mul (by simpa only [hγ_coe] using hγ_order_K)

end Submission.Cassels
