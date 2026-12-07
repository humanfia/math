import Submission.SquarefreeElevenHigh

namespace Submission.SquarefreeLargeOrbit

open NumberField
open scoped ZMod

theorem squarefree_large_prime_step
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp : 11 ≤ p) (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (g a b c : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (hc_ne : c β ≠ β) (hcg_ne : c β ≠ g β)
    (hca_ne : c β ≠ a β) (hcb_ne : c β ≠ b β) :
    β ∈ Cassels.lowerCyclotomicField (K := K) p m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  classical
  have hMfour : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < 4 := by
    linarith
  obtain ⟨r₀, hDnonempty, hDle, -, hneg, hformula⟩ :=
    Cassels.exists_squarefree_sparse_descent_of_moment_lt_four
      p m hpm f hβ hβ_ne hβ_real ι hMfour
  let D : Finset (ZMod p) := Finset.univ.filter fun r =>
    Cassels.squarefreeCoeff (K := K) p m f r ≠
      Cassels.squarefreeCoeff (K := K) p m f r₀
  have hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀ := rfl
  change D.Nonempty at hDnonempty
  change D.card ≤ 7 at hDle
  change β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) p m r *
        (Cassels.squarefreeCoeff (K := K) p m f r -
          Cassels.squarefreeCoeff (K := K) p m f r₀) at hformula
  have hcards : D.card = 1 ∨ D.card = 2 ∨ D.card = 3 ∨
      D.card = 4 ∨ D.card = 5 ∨ D.card = 6 ∨ D.card = 7 := by
    have hpos : 0 < D.card := Finset.card_pos.mpr hDnonempty
    omega
  rcases hcards with hone | htwo | hthree | hfour | hfive | hsix | hseven
  · left
    exact SquarefreeBounds.squarefree_support_card_one_mem_lower
      p m (by omega) hpm f r₀ D hDdef hone hneg hformula
  · right
    left
    have hDneg := negationStable_support_of_twice_card_lt_prime
      p m f r₀ D hDdef hneg (by omega)
    exact house_le_two_of_negationStable_support_card_two
      p m (by omega) hpm f hβ hβ_real hβ_bounds.2 r₀ D hDdef hDneg htwo hformula
  · right
    right
    have hDneg := negationStable_support_of_twice_card_lt_prime
      p m f r₀ D hDdef hneg (by omega)
    exact cosine_of_negationStable_support_card_three
      p m hp hpm f hβ hβ_int hβ_real hβ_bounds ι hMfour
        r₀ D hDdef hDneg hthree hformula
  · have hDneg := negationStable_support_of_twice_card_lt_prime
      p m f r₀ D hDdef hneg (by omega)
    exact (not_support_card_four_of_house_lt_76_div_33_eleven_le
      p m hp hpm f hβ hβ_real hβ_bounds.2 ι hM
        r₀ D hDdef hDneg hfour).elim
  · by_cases hp17 : 17 ≤ p
    · exact (SquarefreeBounds.no_five_images_of_squarefree_support_card_five_of_seventeen_le
        p m hpm hp17 f hβ hβ_real hβ_bounds ι hMfour r₀ D hDdef hfive
          hneg hformula g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
          hc_ne hcg_ne hca_ne hcb_ne).elim
    · have hpPrime : p.Prime := Fact.out
      have hpcases : p = 11 ∨ p = 13 := by
        have hp12 : p ≠ 12 := by rintro rfl; norm_num at hpPrime
        have hp14 : p ≠ 14 := by rintro rfl; norm_num at hpPrime
        have hp15 : p ≠ 15 := by rintro rfl; norm_num at hpPrime
        have hp16 : p ≠ 16 := by rintro rfl; norm_num at hpPrime
        omega
      rcases hpcases with hp11 | hp13
      · subst p
        exact (SquarefreeElevenFive.no_five_images_of_squarefree_support_card_five
          m hpm f hβ hβ_real hβ_bounds ι hM r₀ D hDdef hfive hneg hformula
            g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
            hc_ne hcg_ne hca_ne hcb_ne).elim
      · subst p
        exact (SquarefreeThirteenFive.no_five_images_of_squarefree_support_card_five
          m hpm f hβ hβ_real hβ_bounds ι hMfour r₀ D hDdef hfive hneg hformula
            g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
            hc_ne hcg_ne hca_ne hcb_ne).elim
  · have hple := SquarefreeBounds.prime_le_thirteen_of_support_card_six_or_seven
      p m hpm f hβ ι hMfour r₀ D hDdef (Or.inl hsix)
    have hpcases : p = 11 ∨ p = 13 := by
      have hpPrime : p.Prime := Fact.out
      have hp12 : p ≠ 12 := by rintro rfl; norm_num at hpPrime
      omega
    rcases hpcases with hp11 | hp13
    · subst p
      exact (SquarefreeElevenHigh.no_five_images_of_squarefree_support_card_six_or_seven
        m hpm f hβ hβ_real hβ_bounds ι hM r₀ D hDdef (Or.inl hsix)
          hneg hformula g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
          hc_ne hcg_ne hca_ne hcb_ne).elim
    · subst p
      exact (SquarefreeThirteen.no_five_images_of_squarefree_support_card_six_or_seven
        m hpm f hβ hβ_real hβ_bounds ι hMfour r₀ D hDdef (Or.inl hsix)
          hneg hformula g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
          hc_ne hcg_ne hca_ne hcb_ne).elim
  · have hple := SquarefreeBounds.prime_le_thirteen_of_support_card_six_or_seven
      p m hpm f hβ ι hMfour r₀ D hDdef (Or.inr hseven)
    have hpcases : p = 11 ∨ p = 13 := by
      have hpPrime : p.Prime := Fact.out
      have hp12 : p ≠ 12 := by rintro rfl; norm_num at hpPrime
      omega
    rcases hpcases with hp11 | hp13
    · subst p
      exact (SquarefreeElevenHigh.no_five_images_of_squarefree_support_card_six_or_seven
        m hpm f hβ hβ_real hβ_bounds ι hM r₀ D hDdef (Or.inr hseven)
          hneg hformula g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
          hc_ne hcg_ne hca_ne hcb_ne).elim
    · subst p
      exact (SquarefreeThirteen.no_five_images_of_squarefree_support_card_six_or_seven
        m hpm f hβ hβ_real hβ_bounds ι hMfour r₀ D hDdef (Or.inr hseven)
          hneg hformula g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
          hc_ne hcg_ne hca_ne hcb_ne).elim

end Submission.SquarefreeLargeOrbit
