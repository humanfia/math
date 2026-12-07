import Submission.SmallFiveNormalize

namespace Submission.SmallFiveComplete

open NumberField
open scoped ZMod

set_option maxHeartbeats 800000

private lemma three_mul_zero : (3 : ZMod 5) * 0 = 0 := by decide

private lemma three_mul_one : (3 : ZMod 5) * 1 = 3 := by decide

private lemma three_mul_two : (3 : ZMod 5) * 2 = 1 := by decide

private lemma three_mul_three : (3 : ZMod 5) * 3 = 4 := by decide

private lemma three_mul_four : (3 : ZMod 5) * 4 = 2 := by decide

private lemma transport_conclusion
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {m : ℕ} [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    {β : K} (T : K ≃ₐ[ℚ] K)
    (hTfix : ∀ x : K,
      x ∈ Cassels.lowerCyclotomicField (K := K) 5 m → T x = x)
    (h :
      T β ∈ Cassels.lowerCyclotomicField (K := K) 5 m ∨
        house (T β) ≤ 2 ∨
        house (T β) = 1 + 2 * Real.cos (2 * Real.pi / 7)) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 5 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  rcases h with hlower | hsmall | hcos
  · have hfixed : T (T β) = T β := hTfix (T β) hlower
    have hTβ : T β = β := T.injective hfixed
    exact Or.inl (by simpa only [hTβ] using hlower)
  · exact Or.inr (Or.inl (by
      simpa only [Helpers.house_algEquiv] using hsmall))
  · exact Or.inr (Or.inr (by
      simpa only [Helpers.house_algEquiv] using hcos))

private lemma real_algEquiv
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (T : K ≃ₐ[ℚ] K)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K) :
    T β ∈ NumberField.maximalRealSubfield K := by
  rw [NumberField.mem_maximalRealSubfield_iff]
  intro φ
  exact (NumberField.mem_maximalRealSubfield_iff β).mp
    hβ_real (φ.comp T.toRingHom)

private lemma moment_algEquiv
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (ι : K →+* ℂ) (T : K ≃ₐ[ℚ] K) (β : K) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (T β))‖ ^ 2 =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 := by
  congr 1
  change (∑ g : K ≃ₐ[ℚ] K, ‖ι ((g * T) β)‖ ^ 2) =
    ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2
  exact Equiv.sum_comp (Equiv.mulRight T)
    (fun g : K ≃ₐ[ℚ] K => ‖ι (g β)‖ ^ 2)

/-- The second negation-stable coefficient pair is reduced to the canonical
first pair by doubling all phase indices. -/
lemma five_conclusion_of_alternate_stable_coefficient_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (hm : LowerBudget.SmallConductorShape m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10)
    (h₂₃ : Cassels.squarefreeCoeff (K := K) 5 m f 2 =
      Cassels.squarefreeCoeff (K := K) 5 m f 3)
    (h₃₀ : Cassels.squarefreeCoeff (K := K) 5 m f 3 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₁₀ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₁₃ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 3)
    (h₄₃ : Cassels.squarefreeCoeff (K := K) 5 m f 4 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 3)
    (h₁₄ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 4) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 5 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  classical
  obtain ⟨T, f', hTfix, -, hβ', hcoeff⟩ :=
    SmallFiveNormalize.exists_double_dilated_decomposition
      m hpm f hβ hβ_int
  have h41 := hcoeff (4 : ZMod 5) 1
  have h10 := hcoeff (1 : ZMod 5) 0
  have h20 := hcoeff (2 : ZMod 5) 0
  have h21 := hcoeff (2 : ZMod 5) 1
  have h31 := hcoeff (3 : ZMod 5) 1
  have h23 := hcoeff (2 : ZMod 5) 3
  simp only [three_mul_zero, three_mul_one, three_mul_two,
    three_mul_three, three_mul_four] at h41 h10 h20 h21 h31 h23
  have hβ'_bounds :
      2 < house (T β) ∧ house (T β) < (76 : ℝ) / 33 := by
    simpa only [Helpers.house_algEquiv] using hβ_bounds
  have hM' :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (T β))‖ ^ 2 < (39 : ℝ) / 10 := by
    rw [moment_algEquiv ι T β]
    exact hM
  have hresult :=
    SmallFiveOnePairComplete.five_conclusion_of_one_stable_coefficient_pair
      (β := T β) m hpm hm f' hβ' (hβ_int.map T.toAlgHom)
      (real_algEquiv T hβ_real) hβ'_bounds ι hM'
      (h41.mpr h₂₃) ((not_congr h10).mpr h₃₀)
      ((not_congr h20).mpr h₁₀) ((not_congr h21).mpr h₁₃)
      ((not_congr h31).mpr h₄₃) ((not_congr h23).mpr h₁₄)
  exact transport_conclusion T hTfix hresult

/-- The alternate cross-pair collision is the canonical cross collision after
doubling all phase indices. -/
lemma no_alternate_cross_coefficient_pairs
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (hm : LowerBudget.SmallConductorShape m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10)
    (h₃₁ : Cassels.squarefreeCoeff (K := K) 5 m f 3 =
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₂₄ : Cassels.squarefreeCoeff (K := K) 5 m f 2 =
      Cassels.squarefreeCoeff (K := K) 5 m f 4)
    (h₃₀ : Cassels.squarefreeCoeff (K := K) 5 m f 3 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₀ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₃₂ : Cassels.squarefreeCoeff (K := K) 5 m f 3 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 2) :
    False := by
  classical
  obtain ⟨T, f', -, -, hβ', hcoeff⟩ :=
    SmallFiveNormalize.exists_double_dilated_decomposition
      m hpm f hβ hβ_int
  have h21 := hcoeff (2 : ZMod 5) 1
  have h34 := hcoeff (3 : ZMod 5) 4
  have h10 := hcoeff (1 : ZMod 5) 0
  have h40 := hcoeff (4 : ZMod 5) 0
  have h14 := hcoeff (1 : ZMod 5) 4
  simp only [three_mul_zero, three_mul_one, three_mul_two,
    three_mul_three, three_mul_four] at h21 h34 h10 h40 h14
  have hβ'_upper : house (T β) < (76 : ℝ) / 33 := by
    simpa only [Helpers.house_algEquiv] using hβ_upper
  have hM' :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (T β))‖ ^ 2 < (39 : ℝ) / 10 := by
    rw [moment_algEquiv ι T β]
    exact hM
  exact SmallFiveCross.no_two_cross_coefficient_pairs
    (β := T β) m hpm hm f' hβ' (real_algEquiv T hβ_real)
    hβ'_upper ι hM' (h21.mpr h₃₁.symm) (h34.mpr h₂₄.symm)
    ((not_congr h10).mpr h₃₀) ((not_congr h40).mpr h₂₀)
    ((not_congr h14).mpr h₃₂)

end Submission.SmallFiveComplete
