import Submission.ThreeTwoPower

namespace Submission.MomentIntegral

open NumberField
open scoped ZMod

def HasIntegralAbsoluteMoment
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (x : K) (ι : K →+* ℂ) : Prop :=
  ∃ z : ℤ, (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
    ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = z

lemma of_finrank_one
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (hn : Module.finrank ℚ K = 1) {x : K} (hx_int : IsIntegral ℤ x)
    (ι : K →+* ℂ) :
    HasIntegralAbsoluteMoment x ι := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hsurj : Function.Surjective (algebraMap ℚ K) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hn).2
  obtain ⟨q, hq⟩ := hsurj x
  have hq_int : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp
    rwa [hq]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  have hxz : (z : K) = x := by
    rw [← hq, ← hz]
    norm_num
  refine ⟨z ^ 2, ?_⟩
  rw [← hxz, Cassels.absolute_moment_intCast]
  norm_num

theorem of_two_power (k : ℕ) :
    ∀ {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
      [NeZero (2 ^ k)] [IsCyclotomicExtension {2 ^ k} ℚ K]
      {x : K}, IsIntegral ℤ x → (ι : K →+* ℂ) →
        HasIntegralAbsoluteMoment x ι := by
  induction k using Nat.twoStepInduction with
  | zero =>
      intro K _ _ _ _ _ x hx_int ι
      have hrank : Module.finrank ℚ K = 1 :=
        Helpers.cyclotomic_finrank_eq_one_of_le_two (K := K) (2 ^ 0)
          (by norm_num)
      exact of_finrank_one (K := K) (2 ^ 0) hrank hx_int ι
  | one =>
      intro K _ _ _ _ _ x hx_int ι
      have hrank : Module.finrank ℚ K = 1 :=
        Helpers.cyclotomic_finrank_eq_one_of_le_two (K := K) (2 ^ 1)
          (by norm_num)
      exact of_finrank_one (K := K) (2 ^ 1) hrank hx_int ι
  | more k ih ih' =>
      intro K _ _ _ _ _ x hx_int ι
      let m : ℕ := 2 ^ (k + 1)
      have hm_ne : m ≠ 0 := by positivity
      letI : NeZero m := ⟨hm_ne⟩
      letI : NeZero 2 := ⟨by norm_num⟩
      letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
      have hn : 2 ^ (k + 2) = 2 * m := by
        dsimp [m]
        ring
      have hcycl : IsCyclotomicExtension {2 * m} ℚ K := by
        simpa only [← hn] using (inferInstance :
          IsCyclotomicExtension {2 ^ (k + 2)} ℚ K)
      letI : IsCyclotomicExtension {2 * m} ℚ K := hcycl
      letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {2 * m} ℚ K
      obtain ⟨f, -, hdecomp⟩ :=
        CyclotomicRepresentation.exists_int_polynomial_residue_decomposition
          (2 * m) hx_int
      have hx_decomp := hdecomp 2 (by norm_num)
      let F := Cassels.lowerCyclotomicField (K := K) 2 m
      letI : IsCyclotomicExtension {m} ℚ F :=
        Cassels.lowerCyclotomicField_isCyclotomic 2 m
      let block : ZMod 2 → K := Cassels.residueBlock (K := K) 2 m f
      let momentK : ZMod 2 → ℝ := fun r =>
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (block r))‖ ^ 2
      have hmoment :
          (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
              ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 =
            momentK 0 + momentK 1 := by
        have h := Cassels.absolute_moment_eq_sum_residueBlocks
          2 m (by simp [m]) f hx_decomp ι
        change (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 =
          ∑ r : ZMod 2, momentK r at h
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide] at h
        simpa using h
      let γ : ZMod 2 → F := fun r =>
        ⟨block r, Cassels.residueBlock_mem_lower 2 m f r⟩
      let ιF : F →+* ℂ := ι.comp (algebraMap F K)
      let momentF : ZMod 2 → ℝ := fun r =>
        (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
          ∑ g : F ≃ₐ[ℚ] F, ‖ιF (g (γ r))‖ ^ 2
      have hmoment_eq (r : ZMod 2) : momentK r = momentF r := by
        dsimp only [momentK, momentF, ιF]
        rw [← show algebraMap F K (γ r) = block r from rfl]
        exact Cassels.absolute_moment_algebraMap_eq (2 * m) m F (γ r) ι
      have hγ_int (r : ZMod 2) : IsIntegral ℤ (γ r) :=
        Cassels.isIntegral_intermediateField_of_isIntegral_val F (γ r)
          (Cassels.residueBlock_isIntegral (K := K) 2 m f r)
      have hm_pow : m = 2 ^ (k + 1) := rfl
      have hγ_moment (r : ZMod 2) :
          HasIntegralAbsoluteMoment (γ r) ιF := by
        have h := ih' (K := F) (x := γ r) (hγ_int r) ιF
        simpa only [hm_pow] using h
      obtain ⟨z₀, hz₀⟩ := hγ_moment 0
      obtain ⟨z₁, hz₁⟩ := hγ_moment 1
      refine ⟨z₀ + z₁, ?_⟩
      rw [hmoment, hmoment_eq, hmoment_eq]
      rw [show momentF 0 = (z₀ : ℝ) by simpa only [momentF] using hz₀,
        show momentF 1 = (z₁ : ℝ) by simpa only [momentF] using hz₁]
      norm_num

lemma of_conductor_three
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsCyclotomicExtension {3} ℚ K] {x : K}
    (hx_int : IsIntegral ℤ x) (ι : K →+* ℂ) :
    HasIntegralAbsoluteMoment x ι := by
  letI : NeZero 3 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K
  let z : K := IsCyclotomicExtension.zeta 3 ℚ K
  have hz : IsPrimitiveRoot z 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨f, hfdeg, hfx⟩ :=
    CyclotomicRepresentation.exists_int_polynomial_eval_zeta_eq 3 hx_int
  have hfdeg_one : f.natDegree ≤ 1 := by
    have htot : Nat.totient 3 = 2 := by decide
    rw [htot] at hfdeg
    omega
  obtain ⟨a, b, hf⟩ :=
    Polynomial.exists_eq_X_add_C_of_natDegree_le_one hfdeg_one
  have hx : (a : K) * z + b = x := by
    rw [hf] at hfx
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at hfx
    rw [algebraMap_int_eq] at hfx
    simp only [Int.coe_castRingHom] at hfx
    simpa only [z] using hfx
  let N : ℤ := a ^ 2 - a * b + b ^ 2
  have hterm (g : K ≃ₐ[ℚ] K) : ‖ι (g x)‖ ^ 2 = (N : ℝ) := by
    rw [← hx]
    simp only [map_add, map_mul, map_intCast]
    rw [← Complex.normSq_eq_norm_sq]
    exact ThreeTwoPower.primitive_three_normSq_int_linear (ι (g z))
      ((hz.map_of_injective g.injective).map_of_injective ι.injective) a b
  refine ⟨N, ?_⟩
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ne : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) ≠ 0 := by positivity
  field_simp

lemma of_conductor_six
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsCyclotomicExtension {6} ℚ K] {x : K}
    (hx_int : IsIntegral ℤ x) (ι : K →+* ℂ) :
    HasIntegralAbsoluteMoment x ι := by
  letI : NeZero 6 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {6} ℚ K
  let z : K := IsCyclotomicExtension.zeta 6 ℚ K
  have hz : IsPrimitiveRoot z 6 := IsCyclotomicExtension.zeta_spec 6 ℚ K
  obtain ⟨f, hfdeg, hfx⟩ :=
    CyclotomicRepresentation.exists_int_polynomial_eval_zeta_eq 6 hx_int
  have hfdeg_one : f.natDegree ≤ 1 := by
    have htot : Nat.totient 6 = 2 := by decide
    rw [htot] at hfdeg
    omega
  obtain ⟨a, b, hf⟩ :=
    Polynomial.exists_eq_X_add_C_of_natDegree_le_one hfdeg_one
  have hx : (a : K) * z + b = x := by
    rw [hf] at hfx
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at hfx
    rw [algebraMap_int_eq] at hfx
    simp only [Int.coe_castRingHom] at hfx
    simpa only [z] using hfx
  let N : ℤ := a ^ 2 + a * b + b ^ 2
  have hterm (g : K ≃ₐ[ℚ] K) : ‖ι (g x)‖ ^ 2 = (N : ℝ) := by
    rw [← hx]
    simp only [map_add, map_mul, map_intCast]
    rw [← Complex.normSq_eq_norm_sq]
    exact ThreeTwoPower.primitive_six_normSq_int_linear (ι (g z))
      ((hz.map_of_injective g.injective).map_of_injective ι.injective) a b
  refine ⟨N, ?_⟩
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ne : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) ≠ 0 := by positivity
  field_simp

theorem of_three_two_power (k : ℕ) :
    ∀ {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
      [NeZero (3 * 2 ^ k)] [IsCyclotomicExtension {3 * 2 ^ k} ℚ K]
      {x : K}, IsIntegral ℤ x → (ι : K →+* ℂ) →
        HasIntegralAbsoluteMoment x ι := by
  induction k using Nat.twoStepInduction with
  | zero =>
      intro K _ _ _ _ _ x hx_int ι
      have hcycl : IsCyclotomicExtension {3} ℚ K := by
        simpa using (inferInstance : IsCyclotomicExtension {3 * 2 ^ 0} ℚ K)
      letI : IsCyclotomicExtension {3} ℚ K := hcycl
      exact of_conductor_three hx_int ι
  | one =>
      intro K _ _ _ _ _ x hx_int ι
      have hcycl : IsCyclotomicExtension {6} ℚ K := by
        simpa using (inferInstance : IsCyclotomicExtension {3 * 2 ^ 1} ℚ K)
      letI : IsCyclotomicExtension {6} ℚ K := hcycl
      exact of_conductor_six hx_int ι
  | more k ih ih' =>
      intro K _ _ _ _ _ x hx_int ι
      let m : ℕ := 3 * 2 ^ (k + 1)
      have hm_ne : m ≠ 0 := by positivity
      letI : NeZero m := ⟨hm_ne⟩
      letI : NeZero 2 := ⟨by norm_num⟩
      letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
      have hn : 3 * 2 ^ (k + 2) = 2 * m := by
        dsimp [m]
        ring
      have hcycl : IsCyclotomicExtension {2 * m} ℚ K := by
        simpa only [← hn] using (inferInstance :
          IsCyclotomicExtension {3 * 2 ^ (k + 2)} ℚ K)
      letI : IsCyclotomicExtension {2 * m} ℚ K := hcycl
      letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {2 * m} ℚ K
      obtain ⟨f, -, hdecomp⟩ :=
        CyclotomicRepresentation.exists_int_polynomial_residue_decomposition
          (2 * m) hx_int
      have hx_decomp := hdecomp 2 (by norm_num)
      let F := Cassels.lowerCyclotomicField (K := K) 2 m
      letI : IsCyclotomicExtension {m} ℚ F :=
        Cassels.lowerCyclotomicField_isCyclotomic 2 m
      let block : ZMod 2 → K := Cassels.residueBlock (K := K) 2 m f
      let momentK : ZMod 2 → ℝ := fun r =>
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (block r))‖ ^ 2
      have hmoment :
          (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
              ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 =
            momentK 0 + momentK 1 := by
        have h := Cassels.absolute_moment_eq_sum_residueBlocks
          2 m (by
            refine ⟨3 * 2 ^ k, ?_⟩
            simp [m, pow_succ]
            ring) f hx_decomp ι
        change (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 =
          ∑ r : ZMod 2, momentK r at h
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide] at h
        simpa using h
      let γ : ZMod 2 → F := fun r =>
        ⟨block r, Cassels.residueBlock_mem_lower 2 m f r⟩
      let ιF : F →+* ℂ := ι.comp (algebraMap F K)
      let momentF : ZMod 2 → ℝ := fun r =>
        (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
          ∑ g : F ≃ₐ[ℚ] F, ‖ιF (g (γ r))‖ ^ 2
      have hmoment_eq (r : ZMod 2) : momentK r = momentF r := by
        dsimp only [momentK, momentF, ιF]
        rw [← show algebraMap F K (γ r) = block r from rfl]
        exact Cassels.absolute_moment_algebraMap_eq (2 * m) m F (γ r) ι
      have hγ_int (r : ZMod 2) : IsIntegral ℤ (γ r) :=
        Cassels.isIntegral_intermediateField_of_isIntegral_val F (γ r)
          (Cassels.residueBlock_isIntegral (K := K) 2 m f r)
      have hm_pow : m = 3 * 2 ^ (k + 1) := rfl
      have hγ_moment (r : ZMod 2) :
          HasIntegralAbsoluteMoment (γ r) ιF := by
        have h := ih' (K := F) (x := γ r) (hγ_int r) ιF
        simpa only [hm_pow] using h
      obtain ⟨z₀, hz₀⟩ := hγ_moment 0
      obtain ⟨z₁, hz₁⟩ := hγ_moment 1
      refine ⟨z₀ + z₁, ?_⟩
      rw [hmoment, hmoment_eq, hmoment_eq]
      rw [show momentF 0 = (z₀ : ℝ) by simpa only [momentF] using hz₀,
        show momentF 1 = (z₁ : ℝ) by simpa only [momentF] using hz₁]
      norm_num

end Submission.MomentIntegral
