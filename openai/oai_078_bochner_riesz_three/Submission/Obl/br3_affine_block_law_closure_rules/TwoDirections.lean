import Submission.Obl.br3_affine_block_law_closure_rules.DirectionGeometry
import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- A probability law with an s-dimensional square cap needs enough pairs
of bins in any two transverse scalar projections. This is the starting s/2
bound in the directional argument. -/
theorem two_direction_count_bound {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (x y : Ω → ℝ) {t₀ t₁ α δ C s : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hsep : α ≤ |t₀ - t₁|) (ht : |t₀| ≤ 1)
    (hcap : ∀ a b : ℝ,
      (∑ ω ∈ univ.filter (fun ω => |x ω - a| ≤ 4 * δ / α ∧ |y ω - b| ≤ 4 * δ / α), p ω) ≤
        C * (4 * δ / α) ^ s) :
    1 ≤ (((univ.filter (fun a => 0 < p a)).image
      (fun a => ⌊(y a - t₀ * x a) / δ⌋)).card : ℝ) *
      (((univ.filter (fun a => 0 < p a)).image
        (fun a => ⌊(y a - t₁ * x a) / δ⌋)).card : ℝ) *
          (C * (4 * δ / α) ^ s) := by
  classical
  let S := univ.filter (fun a => 0 < p a)
  let f₀ : Ω → ℤ := fun a => ⌊(y a - t₀ * x a) / δ⌋
  let f₁ : Ω → ℤ := fun a => ⌊(y a - t₁ * x a) / δ⌋
  let F : Ω → ℤ × ℤ := fun a => (f₀ a, f₁ a)
  have hsum : ∑ a ∈ S, p a = 1 := by
    rw [show S = univ.filter (fun a => 0 < p a) from rfl, sum_filter]
    have heq : ∀ a, (if 0 < p a then p a else 0) = p a := by
      intro a
      split_ifs with h
      · rfl
      · exact (le_antisymm (not_lt.mp h) (hp a)).symm
    simpa only [heq] using hp1
  have hfiber : ∀ b ∈ S.image F, fiberIn p S F b ≤ C * (4 * δ / α) ^ s := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    unfold fiberIn
    apply le_trans _ (hcap (x a) (y a))
    apply sum_le_sum_of_subset_of_nonneg
    · intro a' ha'
      have heq := (mem_filter.mp ha').2
      have h0 : |(y a' - t₀ * x a') - (y a - t₀ * x a)| ≤ δ := by
        exact (GroupedBlockLaw.close_of_floor_eq hδ (congrArg Prod.fst heq)).le
      have h1 : |(y a' - t₁ * x a') - (y a - t₁ * x a)| ≤ δ := by
        exact (GroupedBlockLaw.close_of_floor_eq hδ (congrArg Prod.snd heq)).le
      have h0' : |(y a' - y a) - t₀ * (x a' - x a)| ≤ δ := by
        convert h0 using 1 <;> congr 1 <;> ring
      have h1' : |(y a' - y a) - t₁ * (x a' - x a)| ≤ δ := by
        convert h1 using 1 <;> congr 1 <;> ring
      obtain ⟨hx, hy⟩ := two_slope_coordinates hα hsep ht h0' h1'
      have hδα : δ ≤ δ / α := (le_div_iff₀ hα).mpr (by nlinarith)
      have hδpos : 0 ≤ δ / α := (div_pos hδ hα).le
      refine mem_filter.mpr ⟨mem_univ a', ?_, ?_⟩
      · simp only [mul_div_assoc] at hx ⊢
        linarith
      · simp only [mul_div_assoc] at hy ⊢
        linarith
    · intro a' _ _
      exact hp a'
  have hsplit : (∑ b ∈ S.image F, fiberIn p S F b) = 1 := by
    rw [← hsum]
    exact sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem F ha) p
  have hcard : (S.image F).card ≤ (S.image f₀).card * (S.image f₁).card := by
    rw [← card_product]
    apply card_le_card
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact mem_product.mpr ⟨mem_image_of_mem f₀ ha, mem_image_of_mem f₁ ha⟩
  have hnonneg : 0 ≤ C * (4 * δ / α) ^ s :=
    mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  calc
    1 = ∑ b ∈ S.image F, fiberIn p S F b := hsplit.symm
    _ ≤ ∑ _b ∈ S.image F, C * (4 * δ / α) ^ s := sum_le_sum hfiber
    _ = ((S.image F).card : ℝ) * (C * (4 * δ / α) ^ s) := by simp
    _ ≤ ((S.image f₀).card : ℝ) * (S.image f₁).card * (C * (4 * δ / α) ^ s) := by
      have hcard' : ((S.image F).card : ℝ) ≤ ((S.image f₀).card : ℝ) * (S.image f₁).card := by
        exact_mod_cast hcard
      exact mul_le_mul_of_nonneg_right hcard' hnonneg

end Submission.Obl.br3_affine_block_law_closure_rules
