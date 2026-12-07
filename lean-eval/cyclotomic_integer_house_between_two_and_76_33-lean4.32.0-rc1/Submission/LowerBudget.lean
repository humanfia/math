import Submission.MomentIntegral

namespace Submission.LowerBudget

open NumberField

def SmallConductorShape (m : ℕ) : Prop :=
  (∃ k : ℕ, m = 2 ^ k) ∨ ∃ k : ℕ, m = 3 * 2 ^ k

theorem integralMoment_of_mem_lower
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hm : SmallConductorShape m) {x : K}
    (hx_int : IsIntegral ℤ x)
    (hx_lower : x ∈ Cassels.lowerCyclotomicField (K := K) p m)
    (ι : K →+* ℂ) :
    MomentIntegral.HasIntegralAbsoluteMoment x ι := by
  let F := Cassels.lowerCyclotomicField (K := K) p m
  letI : IsCyclotomicExtension {m} ℚ F :=
    Cassels.lowerCyclotomicField_isCyclotomic p m
  let y : F := ⟨x, hx_lower⟩
  let ιF : F →+* ℂ := ι.comp (algebraMap F K)
  have hy_int : IsIntegral ℤ y :=
    Cassels.isIntegral_intermediateField_of_isIntegral_val F y hx_int
  have htransport :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 =
        (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
          ∑ g : F ≃ₐ[ℚ] F, ‖ιF (g y)‖ ^ 2 := by
    have h := Cassels.absolute_moment_algebraMap_eq (p * m) m F y ι
    simpa only [ιF, show algebraMap F K y = x from rfl] using h
  rcases hm with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨z, hz⟩ :=
      MomentIntegral.of_two_power k (K := F) hy_int ιF
    exact ⟨z, htransport.trans hz⟩
  · obtain ⟨z, hz⟩ :=
      MomentIntegral.of_three_two_power k (K := F) hy_int ιF
    exact ⟨z, htransport.trans hz⟩

theorem rootListBudget_of_mem_lower
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hm : SmallConductorShape m) {x : K}
    (hx_int : IsIntegral ℤ x)
    (hx_lower : x ∈ Cassels.lowerCyclotomicField (K := K) p m)
    (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 < 4) :
    TwoPower.HasRootListBudget x
      ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2) := by
  let F := Cassels.lowerCyclotomicField (K := K) p m
  letI : IsCyclotomicExtension {m} ℚ F :=
    Cassels.lowerCyclotomicField_isCyclotomic p m
  let y : F := ⟨x, hx_lower⟩
  let ιF : F →+* ℂ := ι.comp (algebraMap F K)
  let MF : ℝ :=
    (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
      ∑ g : F ≃ₐ[ℚ] F, ‖ιF (g y)‖ ^ 2
  have hy_int : IsIntegral ℤ y :=
    Cassels.isIntegral_intermediateField_of_isIntegral_val F y hx_int
  have htransport :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = MF := by
    have h := Cassels.absolute_moment_algebraMap_eq (p * m) m F y ι
    simpa only [MF, ιF, show algebraMap F K y = x from rfl] using h
  have hMF : MF < 4 := by rwa [← htransport]
  have hbudget : TwoPower.HasRootListBudget y MF := by
    rcases hm with ⟨k, hmk⟩ | ⟨k, hmk⟩
    · subst m
      exact TwoPower.hasRootListBudget_of_two_power k hy_int ιF hMF
    · subst m
      exact ThreeTwoPower.hasRootListBudget_of_three_two_power k hy_int ιF hMF
  obtain ⟨l, hlroot, hlsum, hllen⟩ := hbudget
  let lK : List K := l.map (algebraMap F K)
  refine ⟨lK, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact Cassels.isOfFinOrder_map_of_injective
      (algebraMap F K).toMonoidHom (hlroot v hv)
  · calc
      lK.sum = algebraMap F K l.sum := by simp [lK]
      _ = algebraMap F K y := by rw [hlsum]
      _ = x := rfl
  · simpa only [lK, List.length_map, htransport] using hllen

end Submission.LowerBudget
