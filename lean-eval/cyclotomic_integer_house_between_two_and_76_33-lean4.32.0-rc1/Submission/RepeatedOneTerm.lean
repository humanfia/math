import Submission.SquarefreeCassels

namespace Submission.Cassels

open NumberField
open scoped ZMod

theorem exists_repeated_one_term_descent_of_moment_lt_three_halves
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_ne : β ≠ 0) (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (3 : ℝ) / 2) :
    ∃ e : ZMod p,
      residueBlock (K := K) p m f e ≠ 0 ∧
      (∀ r : ZMod p, r ≠ e → residueBlock (K := K) p m f r = 0) ∧
      β = IsCyclotomicExtension.zeta (p * m) ℚ K ^ e.val *
        residueBlock (K := K) p m f e ∧
      residueBlock (K := K) p m f e ∈ lowerCyclotomicField (K := K) p m := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let block : ZMod p → K := residueBlock (K := K) p m f
  let moment : ZMod p → ℝ := fun r =>
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (block r))‖ ^ 2
  let support : Finset (ZMod p) := Finset.univ.filter fun r => block r ≠ 0
  have hmoment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 =
        ∑ r : ZMod p, moment r := by
    simpa only [block, moment] using
      absolute_moment_eq_sum_residueBlocks p m hpm f hβ ι
  have heach (r : ZMod p) (hr : block r ≠ 0) : 1 ≤ moment r := by
    exact OrbitMoments.one_le_absolute_second_moment
      (residueBlock_isIntegral (K := K) p m f r) hr ι
  have hnonneg (r : ZMod p) : 0 ≤ moment r := by
    dsimp [moment]
    positivity
  have hcard_real : (support.card : ℝ) ≤ ∑ r : ZMod p, moment r := by
    calc
      (support.card : ℝ) = ∑ r ∈ support, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ support, moment r := by
        apply Finset.sum_le_sum
        intro r hr
        exact heach r (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ (Finset.univ : Finset (ZMod p)), moment r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro r _ _
        exact hnonneg r
      _ = ∑ r : ZMod p, moment r := rfl
  have hcard_lt : (support.card : ℝ) < 2 := by
    rw [← hmoment] at hcard_real
    linarith
  have hcard_le : support.card ≤ 1 := by
    have : support.card < 2 := by exact_mod_cast hcard_lt
    omega
  have hsupport_nonempty : support.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hzero (r : ZMod p) : block r = 0 := by
      by_contra hr
      have : r ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [hs] at this
      simp at this
    apply hβ_ne
    rw [← hβ, sum_range_eq_sum_zmod]
    apply Finset.sum_eq_zero
    intro r _
    rw [show
      (CyclotomicRepresentation.residuePart p r.val f).eval₂ (algebraMap ℤ K)
          (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = block r by rfl,
      hzero r, mul_zero]
  have hcard_pos : 0 < support.card := Finset.card_pos.mpr hsupport_nonempty
  have hcard : support.card = 1 := by omega
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcard
  have he_mem : e ∈ support := by simp [heq]
  have he_ne : block e ≠ 0 := (Finset.mem_filter.mp he_mem).2
  have hother (r : ZMod p) (hre : r ≠ e) : block r = 0 := by
    by_contra hr
    have hrmem : r ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
    rw [heq] at hrmem
    exact hre (Finset.mem_singleton.mp hrmem)
  have hformula : β = IsCyclotomicExtension.zeta (p * m) ℚ K ^ e.val * block e := by
    rw [← hβ, sum_range_eq_sum_zmod]
    change (∑ r : ZMod p,
      IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val * block r) = _
    apply Finset.sum_eq_single e
    · intro r _ hre
      rw [hother r hre, mul_zero]
    · intro he
      exact (he (Finset.mem_univ e)).elim
  exact ⟨e, he_ne, hother, hformula, residueBlock_mem_lower p m f e⟩

end Submission.Cassels
