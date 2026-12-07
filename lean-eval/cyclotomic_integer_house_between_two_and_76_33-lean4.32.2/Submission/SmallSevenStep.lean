import Submission.SmallFiveLog
import Submission.SmallSeven
import Submission.SmallSevenCardFour
import Submission.SmallSevenComplete

namespace Submission.SmallSevenStep

open NumberField

set_option maxHeartbeats 1000000

/-- The seven-prime step. -/
theorem seven_step
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 7,
        IsCyclotomicExtension.zeta (7 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 7 r f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (7 * m) ℚ K ^ 7) = β)
    (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 7 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  classical
  let D : Finset (ZMod 7) :=
    SmallSquarefree.baseSupport (K := K) 7 m f
  have hDneg : PeriodEnergy.NegationStable D := by
    simpa only [D] using
      SmallSquarefree.baseSupport_negationStable 7 m hpm f hβ hβ_real
  have hDzero : (0 : ZMod 7) ∉ D := by
    simpa only [D] using SmallSquarefree.zero_not_mem_baseSupport 7 m f
  have hDne : D.Nonempty := by
    simpa only [D] using
      SmallSquarefree.baseSupport_nonempty 7 m hpm f hβ hβ_ne
  have hM15 :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (15 : ℝ) / 4 := by
    rw [Cassels.absolute_moment_eq_normalized_second_moment_of_real
      (7 * m) hβ_real ι]
    exact
      SmallFiveLog.normalized_second_moment_lt_15_div_4_of_five_images
        (7 * m) hβ_int hβ_real hβ_bounds.2 ι g a b c
          hg ha hag hb hbg hba hc hcg hca hcb
  rcases SmallSquarefree.baseSupport_card_cases_seven
      D hDneg hDzero hDne with htwo | hfour | hsix'
  · right
    left
    exact SmallSquarefree.seven_support_card_two_house_le_two
      m hpm f hβ hβ_real hβ_bounds.2 (by simpa only [D] using htwo)
  · obtain ⟨r₀, hr₀, huniform⟩ :=
      SmallSeven.seven_card_four_differences_uniform
        m hpm f hβ hβ_real hβ_bounds.2 ι hM15
          (SmallSevenCardFour.seven_card_four_differences_isOfFinOrder
            m hpm f hβ hβ_real hβ_bounds.2 ι hM15
              (by simpa only [D] using hfour))
          (by simpa only [D] using hfour)
    exact
      (SmallSquarefree.seven_uniform_support_card_four_no_five_images
        m hpm f hβ hβ_real hβ_bounds ι hM
          (by simpa only [D] using hfour) r₀
          (by simpa only [D] using hr₀)
          (by simpa only [D] using huniform)
          g a b c hg ha hag hb hbg hba hc hcg hca hcb).elim
  · exact SmallSevenComplete.conclusion_of_full_base_support
      m hpm f hβ hβ_int hβ_real hβ_bounds ι hM
        g a b c hg ha hag hb hbg hba hc hcg hca hcb
        (by simpa only [D] using hsix')

end Submission.SmallSevenStep
