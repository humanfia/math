/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.GaussianChainMoments

namespace Submission.Lib.ForrelationSupport

noncomputable def blockSlice {H J : Type*} [Fintype J]
    (S : Finset (H × J)) (h : H) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => (h, j) ∈ S)

theorem mem_blockSlice {H J : Type*} [Fintype J]
    (S : Finset (H × J)) (h : H) (j : J) : j ∈ blockSlice S h ↔ (h, j) ∈ S := by
  classical
  simp [blockSlice]

theorem prod_blockSlice {H J : Type*} [Fintype H] [Fintype J]
    (S : Finset (H × J)) (F : H × J → ℝ) :
    (∏ h, ∏ j ∈ blockSlice S h, F (h, j)) = ∏ p ∈ S, F p := by
  classical
  simp only [blockSlice, Finset.prod_filter]
  rw [← Fintype.prod_prod_type (fun p : H × J => if p ∈ S then F p else 1)]
  simp

/-- Fewer selected coordinates than blocks leaves at least one block empty. -/
theorem exists_empty_blockSlice_of_card_lt {H J : Type*} [Fintype H] [Fintype J]
    (S : Finset (H × J)) (hc : S.card < Fintype.card H) :
    ∃ h, blockSlice S h = ∅ := by
  classical
  by_contra hn
  push Not at hn
  choose j hj using hn
  let f : H → S := fun h => ⟨(h, j h), (mem_blockSlice S h (j h)).mp (hj h)⟩
  have hf : Function.Injective f := by
    intro h₁ h₂ heq
    exact congrArg (fun p : S => p.val.1) heq
  have hc' := Fintype.card_le_of_injective f hf
  have hc'' : Fintype.card H ≤ S.card := by simpa using hc'
  omega

/-- A character that misses a block and selects at least one bit has zero mean. -/
theorem gaussianLaw_character_zero_of_missing_block (k t : ℕ)
    (S : Finset (Fin (k + 2) × Fin (4 ^ t))) (hne : S.Nonempty)
    (hEmpty : ∃ h, blockSlice S h = ∅) :
    (∑ a : Input k t, gaussianLaw k t a *
      (∏ hj ∈ S, if a (finProdFinEquiv hj) then (-1 : ℝ) else 1)) = 0 := by
  rw [gaussianLaw_character]
  calc
    _ = ∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
        ∏ h, ∏ j ∈ blockSlice S h, gaussianBias k t G h j
        ∂MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
          ProbabilityTheory.gaussianReal 0 1) := by
      apply MeasureTheory.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro G
      exact (prod_blockSlice S (fun hj => gaussianBias k t G hj.1 hj.2)).symm
    _ = 0 := by
      apply gaussian_chain_moment_zero_of_missing_block k t (blockSlice S) hEmpty
      obtain ⟨p, hp⟩ := hne
      exact ⟨p.1, p.2, (mem_blockSlice S p.1 p.2).mpr hp⟩

/-- All nonconstant Fourier characters below the Forrelation order vanish. -/
theorem gaussianLaw_character_small (k t : ℕ)
    (S : Finset (Fin (k + 2) × Fin (4 ^ t))) (hne : S.Nonempty)
    (hcard : S.card < k + 2) :
    (∑ a : Input k t, gaussianLaw k t a *
      (∏ hj ∈ S, if a (finProdFinEquiv hj) then (-1 : ℝ) else 1)) = 0 := by
  apply gaussianLaw_character_zero_of_missing_block k t S hne
  exact exists_empty_blockSlice_of_card_lt S (by simpa using hcard)

end Submission.Lib.ForrelationSupport
