import Submission.RealSparse

namespace Submission.TwoPower

open NumberField
open scoped ZMod

noncomputable section

def HasRootListBudget {K : Type*} [Field K] (x : K) (B : ℝ) : Prop :=
  ∃ l : List K, (∀ u ∈ l, IsOfFinOrder u) ∧ l.sum = x ∧ (l.length : ℝ) ≤ B

lemma hasRootListBudget_intCast_of_sq_lt_four
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    (z : ℤ) (ι : K →+* ℂ) (hz : (z : ℝ) ^ 2 < 4) :
    HasRootListBudget (z : K) ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (z : K))‖ ^ 2) := by
  have hz_lower : (-2 : ℤ) < z := by
    exact_mod_cast (show (-2 : ℝ) < z by nlinarith)
  have hz_upper : z < (2 : ℤ) := by
    exact_mod_cast (show (z : ℝ) < 2 by nlinarith)
  have hz_cases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rw [Cassels.absolute_moment_intCast]
  rcases hz_cases with rfl | rfl | rfl
  · refine ⟨[-1], ?_, by simp, by norm_num⟩
    intro u hu
    simp only [List.mem_singleton] at hu
    subst u
    exact Cassels.finOrder_neg_one
  · exact ⟨[], by simp, by simp, by norm_num⟩
  · refine ⟨[1], ?_, by simp, by norm_num⟩
    intro u hu
    simp only [List.mem_singleton] at hu
    subst u
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨1, by simp⟩

lemma hasRootListBudget_of_finrank_one
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (hn : Module.finrank ℚ K = 1) {x : K} (hx_int : IsIntegral ℤ x)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 < 4) :
    HasRootListBudget x ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2) := by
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
  have hz_sq : (z : ℝ) ^ 2 < 4 := by
    rw [← Cassels.absolute_moment_intCast (K := K) z ι, hxz]
    exact hM
  rw [← hxz]
  exact hasRootListBudget_intCast_of_sq_lt_four z ι hz_sq

theorem hasRootListBudget_of_two_power (k : ℕ) :
    ∀ {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
      [NeZero (2 ^ k)] [IsCyclotomicExtension {2 ^ k} ℚ K]
      {x : K}, IsIntegral ℤ x → (ι : K →+* ℂ) →
      let M := (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2
      M < 4 → HasRootListBudget x M := by
  induction k using Nat.twoStepInduction with
  | zero =>
      intro K _ _ _ _ _ x hx_int ι M hM
      have hrank : Module.finrank ℚ K = 1 :=
        Helpers.cyclotomic_finrank_eq_one_of_le_two (K := K) (2 ^ 0) (by norm_num)
      exact hasRootListBudget_of_finrank_one (K := K) (2 ^ 0)
        hrank hx_int ι hM
  | one =>
      intro K _ _ _ _ _ x hx_int ι M hM
      have hrank : Module.finrank ℚ K = 1 :=
        Helpers.cyclotomic_finrank_eq_one_of_le_two (K := K) (2 ^ 1) (by norm_num)
      exact hasRootListBudget_of_finrank_one (K := K) (2 ^ 1)
        hrank hx_int ι hM
  | more k ih ih' =>
      intro K _ _ _ _ _ x hx_int ι M hM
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
      have hmoment : M = momentK 0 + momentK 1 := by
        have h := Cassels.absolute_moment_eq_sum_residueBlocks
          2 m (by simp [m]) f hx_decomp ι
        change M = ∑ r : ZMod 2, momentK r at h
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide] at h
        simpa using h
      have hmoment_nonneg (r : ZMod 2) : 0 ≤ momentK r := by
        dsimp [momentK]
        positivity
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
      have hmomentF_lt (r : ZMod 2) : momentF r < 4 := by
        rw [← hmoment_eq]
        have hr_le : momentK r ≤ momentK 0 + momentK 1 := by
          have hr : r = 0 ∨ r = 1 := by
            fin_cases r
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hr with rfl | rfl
          · linarith [hmoment_nonneg 1]
          · linarith [hmoment_nonneg 0]
        rw [← hmoment] at hr_le
        exact hr_le.trans_lt hM
      have hγ_int (r : ZMod 2) : IsIntegral ℤ (γ r) :=
        Cassels.isIntegral_intermediateField_of_isIntegral_val F (γ r)
          (Cassels.residueBlock_isIntegral (K := K) 2 m f r)
      have hm_pow : m = 2 ^ (k + 1) := rfl
      have hbudget (r : ZMod 2) : HasRootListBudget (γ r) (momentF r) := by
        have h := ih' (K := F) (x := γ r) (hγ_int r) ιF
        simpa only [hm_pow, momentF] using h (hmomentF_lt r)
      obtain ⟨l0, hl0roots, hl0sum, hl0len⟩ := hbudget 0
      obtain ⟨l1, hl1roots, hl1sum, hl1len⟩ := hbudget 1
      let z : K := IsCyclotomicExtension.zeta (2 * m) ℚ K
      let weight : ZMod 2 → K := fun r => z ^ r.val
      let liftList (r : ZMod 2) (l : List F) : List K :=
        l.map fun u => weight r * algebraMap F K u
      have hweight (r : ZMod 2) : IsOfFinOrder (weight r) :=
        ((IsCyclotomicExtension.zeta_spec (2 * m) ℚ K).isOfFinOrder
          (NeZero.ne (2 * m))).pow
      have hlift_roots (r : ZMod 2) (l : List F)
          (hl : ∀ u ∈ l, IsOfFinOrder u) :
          ∀ u ∈ liftList r l, IsOfFinOrder u := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact (hweight r).mul (Cassels.isOfFinOrder_map_of_injective
          (algebraMap F K).toMonoidHom (hl v hv))
      have hlift_sum (r : ZMod 2) (l : List F) :
          (liftList r l).sum = weight r * algebraMap F K l.sum := by
        dsimp [liftList]
        rw [List.sum_map_mul_left]
        congr 1
        simp
      refine ⟨liftList 0 l0 ++ liftList 1 l1, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hlift_roots 0 l0 hl0roots u hu
        · exact hlift_roots 1 l1 hl1roots u hu
      · rw [List.sum_append, hlift_sum, hlift_sum, hl0sum, hl1sum]
        change weight 0 * block 0 + weight 1 * block 1 = x
        rw [← hx_decomp, Cassels.sum_range_eq_sum_zmod]
        change weight 0 * block 0 + weight 1 * block 1 =
          ∑ r : ZMod 2, weight r * block r
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
        simp
      · simp only [liftList, List.length_append, List.length_map, Nat.cast_add]
        rw [hmoment, hmoment_eq, hmoment_eq]
        linarith

end

end Submission.TwoPower
