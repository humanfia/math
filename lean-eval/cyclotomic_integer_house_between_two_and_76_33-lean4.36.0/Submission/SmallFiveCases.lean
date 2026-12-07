import Submission.SmallFiveComplete
import Submission.SmallSquarefree

namespace Submission.SmallFiveCases

open NumberField
open scoped ZMod

set_option maxHeartbeats 800000

private lemma zmod_five_neg_one : (-1 : ZMod 5) = 4 := by decide

private lemma zmod_five_neg_two : (-2 : ZMod 5) = 3 := by decide

private lemma zmod_five_neg_three : (-3 : ZMod 5) = 2 := by decide

private lemma zmod_five_one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_three_ne_zero : (3 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_four_ne_zero : (4 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_not_injective_cases
    {A : Type*} [DecidableEq A] (c : ZMod 5 → A)
    (h : ¬Function.Injective c) :
    c 0 = c 1 ∨ c 0 = c 2 ∨ c 0 = c 3 ∨ c 0 = c 4 ∨
      c 1 = c 2 ∨ c 1 = c 3 ∨ c 1 = c 4 ∨
        c 2 = c 3 ∨ c 2 = c 4 ∨ c 3 = c 4 := by
  by_cases h₀₁ : c 0 = c 1
  · exact Or.inl h₀₁
  by_cases h₀₂ : c 0 = c 2
  · exact Or.inr (Or.inl h₀₂)
  by_cases h₀₃ : c 0 = c 3
  · exact Or.inr (Or.inr (Or.inl h₀₃))
  by_cases h₀₄ : c 0 = c 4
  · exact Or.inr (Or.inr (Or.inr (Or.inl h₀₄)))
  by_cases h₁₂ : c 1 = c 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₁₂))))
  by_cases h₁₃ : c 1 = c 3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₁₃)))))
  by_cases h₁₄ : c 1 = c 4
  · exact Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₁₄))))))
  by_cases h₂₃ : c 2 = c 3
  · exact Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₂₃)))))))
  by_cases h₂₄ : c 2 = c 4
  · exact Or.inr
      (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₂₄))))))))
  by_cases h₃₄ : c 3 = c 4
  · exact Or.inr
      (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h₃₄))))))))
  exfalso
  apply h
  rw [Function.injective_iff_pairwise_ne]
  intro r s hrs
  change c r ≠ c s
  fin_cases r <;> fin_cases s
  all_goals
    first
    | exact (hrs rfl).elim
    | exact h₀₁
    | exact h₀₂
    | exact h₀₃
    | exact h₀₄
    | exact h₁₂
    | exact h₁₃
    | exact h₁₄
    | exact h₂₃
    | exact h₂₄
    | exact h₃₄
    | exact Ne.symm h₀₁
    | exact Ne.symm h₀₂
    | exact Ne.symm h₀₃
    | exact Ne.symm h₀₄
    | exact Ne.symm h₁₂
    | exact Ne.symm h₁₃
    | exact Ne.symm h₁₄
    | exact Ne.symm h₂₃
    | exact Ne.symm h₂₄
    | exact Ne.symm h₃₄

private lemma zmod_five_nonzero_uniform
    {A : Type*} (c : ZMod 5 → A)
    (h₁₂ : c 1 = c 2) (h₂₃ : c 3 = c 2) (h₁₄ : c 4 = c 1) :
    ∀ r : ZMod 5, r ≠ 0 → c r = c 1 := by
  intro r hr
  fin_cases r
  · exact (hr rfl).elim
  · rfl
  · exact h₁₂.symm
  · exact h₂₃.trans h₁₂.symm
  · exact h₁₄

/-- For five squarefree phases, every coefficient collision either puts the
element in the lower field or forces one of the already classified small-house
configurations. -/
theorem conclusion_of_five_squarefreeCoeff_not_injective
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
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β)
    (hnoninj :
      ¬Function.Injective (Cassels.squarefreeCoeff (K := K) 5 m f)) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 5 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  classical
  let D : Finset (ZMod 5) :=
    SmallSquarefree.baseSupport (K := K) 5 m f
  let coeff : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f
  have hβ_ne : β ≠ 0 := by
    intro hzero
    have hpos := hβ_bounds.1
    rw [hzero] at hpos
    have hhouse_zero : house (0 : K) = 0 := by
      simpa using NumberField.house_intCast (K := K) 0
    rw [hhouse_zero] at hpos
    norm_num at hpos
  have hDneg : PeriodEnergy.NegationStable D := by
    simpa only [D] using
      SmallSquarefree.baseSupport_negationStable 5 m hpm f hβ hβ_real
  have hDzero : (0 : ZMod 5) ∉ D := by
    simpa only [D] using SmallSquarefree.zero_not_mem_baseSupport 5 m f
  have hDne : D.Nonempty := by
    simpa only [D] using
      SmallSquarefree.baseSupport_nonempty 5 m hpm f hβ hβ_ne
  rcases SmallSquarefree.baseSupport_card_cases_five D hDneg hDzero hDne with
      hDcard | hDcard
  · right
    left
    exact SmallSquarefree.five_support_card_two_house_le_two_of_five_images
      m hpm f hβ hβ_real hβ_bounds (by simpa only [D] using hDcard)
      g a b c hg ha hag hb hbg hba hc hcg hca hcb
  · have hDsubset : D ⊆ Finset.univ.erase 0 := by
      intro r hr
      exact Finset.mem_erase.mpr
        ⟨fun hrzero => hDzero (by simpa only [hrzero] using hr),
          Finset.mem_univ r⟩
    have herase_card :
        (Finset.univ.erase (0 : ZMod 5)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        ZMod.card]
    have hDall : D = Finset.univ.erase 0 := by
      apply Finset.eq_of_subset_of_card_le hDsubset
      rw [herase_card]
      exact hDcard.ge
    have hne_zero (r : ZMod 5) (hr : r ≠ 0) :
        coeff r ≠ coeff 0 := by
      have hrD : r ∈ D := by
        rw [hDall]
        exact Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
      simpa only [D, SmallSquarefree.baseSupport, Finset.mem_filter,
        Finset.mem_univ, true_and, coeff] using hrD
    have h₁₀ : coeff 1 ≠ coeff 0 :=
      hne_zero 1 zmod_five_one_ne_zero
    have h₂₀ : coeff 2 ≠ coeff 0 :=
      hne_zero 2 zmod_five_two_ne_zero
    have h₃₀ : coeff 3 ≠ coeff 0 :=
      hne_zero 3 zmod_five_three_ne_zero
    have h₄₀ : coeff 4 ≠ coeff 0 :=
      hne_zero 4 zmod_five_four_ne_zero
    have hneg₁₂ : coeff 4 = coeff 3 ↔ coeff 1 = coeff 2 := by
      simpa only [coeff, zmod_five_neg_one, zmod_five_neg_two] using
        (Cassels.squarefreeCoeff_neg_eq_iff_of_real
          5 m hpm f hβ hβ_real (1 : ZMod 5) 2)
    have hneg₁₃ : coeff 4 = coeff 2 ↔ coeff 1 = coeff 3 := by
      simpa only [coeff, zmod_five_neg_one, zmod_five_neg_three] using
        (Cassels.squarefreeCoeff_neg_eq_iff_of_real
          5 m hpm f hβ hβ_real (1 : ZMod 5) 3)
    by_cases h₁₄ : coeff 4 = coeff 1
    · by_cases h₂₃ : coeff 3 = coeff 2
      · by_cases h₁₂ : coeff 1 = coeff 2
        · left
          apply SmallSquarefree.mem_lower_of_baseSupport_uniform_on_all_nonzero
            5 m hpm f hβ (by norm_num; exact hDcard) (1 : ZMod 5)
          intro r hr
          have hr_zero : r ≠ 0 := by
            intro hr0
            exact hDzero (by simpa only [D, hr0] using hr)
          have hc :=
            zmod_five_nonzero_uniform coeff h₁₂ h₂₃ h₁₄ r hr_zero
          change Cassels.squarefreeCoeff (K := K) 5 m f r =
            Cassels.squarefreeCoeff (K := K) 5 m f 1 at hc
          rw [hc]
        · exact
            SmallFiveStable.five_conclusion_of_two_stable_coefficient_pairs
              m hpm hm f hβ hβ_int hβ_real hβ_bounds ι hM h₁₄ h₂₃
              (by simpa only [coeff] using h₁₀)
              (by simpa only [coeff] using h₂₀)
              (by simpa only [coeff] using h₁₂)
      · have h₂₁ : coeff 2 ≠ coeff 1 := by
          intro h₂₁
          have h₁₂ : coeff 1 = coeff 2 := h₂₁.symm
          have h₄₃ : coeff 4 = coeff 3 := hneg₁₂.mpr h₁₂
          apply h₂₃
          calc
            coeff 3 = coeff 4 := h₄₃.symm
            _ = coeff 1 := h₁₄
            _ = coeff 2 := h₁₂
        have h₃₁ : coeff 3 ≠ coeff 1 := by
          intro h₃₁
          have h₄₂ : coeff 4 = coeff 2 := hneg₁₃.mpr h₃₁.symm
          apply h₂₃
          calc
            coeff 3 = coeff 1 := h₃₁
            _ = coeff 4 := h₁₄.symm
            _ = coeff 2 := h₄₂
        exact
          SmallFiveOnePairComplete.five_conclusion_of_one_stable_coefficient_pair
            m hpm hm f hβ hβ_int hβ_real hβ_bounds ι hM h₁₄
            (by simpa only [coeff] using h₁₀)
            (by simpa only [coeff] using h₂₀)
            (by simpa only [coeff] using h₂₁)
            (by simpa only [coeff] using h₃₁)
            (by simpa only [coeff] using fun h => h₂₃ h.symm)
    · by_cases h₂₃ : coeff 3 = coeff 2
      · have h₁₃ : coeff 1 ≠ coeff 3 := by
          intro h₁₃
          have h₁₂ : coeff 1 = coeff 2 := h₁₃.trans h₂₃
          have h₄₃ : coeff 4 = coeff 3 := hneg₁₂.mpr h₁₂
          apply h₁₄
          exact h₄₃.trans h₁₃.symm
        have h₄₃ : coeff 4 ≠ coeff 3 := by
          intro h₄₃
          have h₄₂ : coeff 4 = coeff 2 := h₄₃.trans h₂₃
          have h₁₃ : coeff 1 = coeff 3 := hneg₁₃.mp h₄₂
          apply h₁₄
          exact h₄₃.trans h₁₃.symm
        exact
          SmallFiveComplete.five_conclusion_of_alternate_stable_coefficient_pair
            m hpm hm f hβ hβ_int hβ_real hβ_bounds ι hM h₂₃.symm
            (by simpa only [coeff] using h₃₀)
            (by simpa only [coeff] using h₁₀)
            (by simpa only [coeff] using h₁₃)
            (by simpa only [coeff] using h₄₃)
            (by simpa only [coeff] using fun h => h₁₄ h.symm)
      · rcases zmod_five_not_injective_cases coeff hnoninj with
          h₀₁ | h₀₂ | h₀₃ | h₀₄ | h₁₂ | h₁₃ | h₁₄' |
          h₂₃' | h₂₄ | h₃₄
        · exact (h₁₀ h₀₁.symm).elim
        · exact (h₂₀ h₀₂.symm).elim
        · exact (h₃₀ h₀₃.symm).elim
        · exact (h₄₀ h₀₄.symm).elim
        · have h₄₃ : coeff 4 = coeff 3 := hneg₁₂.mpr h₁₂
          exact (SmallFiveCross.no_two_cross_coefficient_pairs
            m hpm hm f hβ hβ_real hβ_bounds.2 ι hM h₁₂.symm h₄₃.symm
            (by simpa only [coeff] using h₁₀)
            (by simpa only [coeff] using h₄₀)
            (by simpa only [coeff] using fun h => h₁₄ h.symm)).elim
        · have h₄₂ : coeff 4 = coeff 2 := hneg₁₃.mpr h₁₃
          exact (SmallFiveComplete.no_alternate_cross_coefficient_pairs
            m hpm hm f hβ hβ_int hβ_real hβ_bounds.2 ι hM h₁₃.symm
            h₄₂.symm (by simpa only [coeff] using h₃₀)
            (by simpa only [coeff] using h₂₀)
            (by
              intro h
              apply h₂₃
              simpa only [coeff] using h)).elim
        · exact (h₁₄ h₁₄'.symm).elim
        · exact (h₂₃ h₂₃'.symm).elim
        · have h₁₃ : coeff 1 = coeff 3 := hneg₁₃.mp h₂₄.symm
          exact (SmallFiveComplete.no_alternate_cross_coefficient_pairs
            m hpm hm f hβ hβ_int hβ_real hβ_bounds.2 ι hM h₁₃.symm
            h₂₄ (by simpa only [coeff] using h₃₀)
            (by simpa only [coeff] using h₂₀)
            (by
              intro h
              apply h₂₃
              simpa only [coeff] using h)).elim
        · have h₁₂ : coeff 1 = coeff 2 := hneg₁₂.mp h₃₄.symm
          exact (SmallFiveCross.no_two_cross_coefficient_pairs
            m hpm hm f hβ hβ_real hβ_bounds.2 ι hM h₁₂.symm h₃₄
            (by simpa only [coeff] using h₁₀)
            (by simpa only [coeff] using h₄₀)
            (by simpa only [coeff] using fun h => h₁₄ h.symm)).elim

end Submission.SmallFiveCases
