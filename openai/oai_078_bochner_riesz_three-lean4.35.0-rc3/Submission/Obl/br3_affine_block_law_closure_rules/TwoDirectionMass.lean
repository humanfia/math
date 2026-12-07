import Submission.Obl.br3_affine_block_law_closure_rules.TwoDirections
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleSelect
import Submission.Lib.BR3CellCollision.LabelCover

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- The two-projection counting bound for an arbitrary subpopulation of
a named Frostman point law. No normalization of that subpopulation is needed. -/
theorem two_direction_mass_bound {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (S : Finset Ω) (x y : Ω → ℝ)
    {t₀ t₁ α δ C s : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hsep : α ≤ |t₀ - t₁|) (ht : |t₀| ≤ 1)
    (hcap : ∀ a b : ℝ,
      (∑ ω ∈ univ.filter (fun ω => |x ω - a| ≤ 4 * δ / α ∧ |y ω - b| ≤ 4 * δ / α), p ω) ≤
        C * (4 * δ / α) ^ s) :
    ∑ a ∈ S, p a ≤ ((S.image (fun a => ⌊(y a - t₀ * x a) / δ⌋)).card : ℝ) *
      ((S.image (fun a => ⌊(y a - t₁ * x a) / δ⌋)).card : ℝ) *
        (C * (4 * δ / α) ^ s) := by
  classical
  let f₀ : Ω → ℤ := fun a => ⌊(y a - t₀ * x a) / δ⌋
  let f₁ : Ω → ℤ := fun a => ⌊(y a - t₁ * x a) / δ⌋
  let F : Ω → ℤ × ℤ := fun a => (f₀ a, f₁ a)
  have hfiber : ∀ z ∈ S.image F, fiberIn p S F z ≤ C * (4 * δ / α) ^ s := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    unfold fiberIn
    apply le_trans _ (hcap (x a) (y a))
    apply sum_le_sum_of_subset_of_nonneg
    · intro a' ha'
      have heq := (mem_filter.mp ha').2
      have h₀ := (GroupedBlockLaw.close_of_floor_eq hδ (congrArg Prod.fst heq)).le
      have h₁ := (GroupedBlockLaw.close_of_floor_eq hδ (congrArg Prod.snd heq)).le
      have h₀' : |(y a' - y a) - t₀ * (x a' - x a)| ≤ δ := by
        convert h₀ using 1 <;> congr 1 <;> ring
      have h₁' : |(y a' - y a) - t₁ * (x a' - x a)| ≤ δ := by
        convert h₁ using 1 <;> congr 1 <;> ring
      obtain ⟨hx, hy⟩ := two_slope_coordinates hα hsep ht h₀' h₁'
      have hδα : δ ≤ δ / α := (le_div_iff₀ hα).mpr (by nlinarith)
      have hδpos : 0 ≤ δ / α := (div_pos hδ hα).le
      refine mem_filter.mpr ⟨mem_univ a', ?_, ?_⟩
      · simp only [mul_div_assoc] at hx ⊢
        linarith
      · simp only [mul_div_assoc] at hy ⊢
        linarith
    · intro a' _ _
      exact hp a'
  have hcard : (S.image F).card ≤ (S.image f₀).card * (S.image f₁).card := by
    rw [← card_product]
    apply card_le_card
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem f₀ ha, mem_image_of_mem f₁ ha⟩
  calc
    _ = ∑ z ∈ S.image F, fiberIn p S F z :=
      (sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem F ha) p).symm
    _ ≤ ∑ _z ∈ S.image F, C * (4 * δ / α) ^ s := sum_le_sum hfiber
    _ = ((S.image F).card : ℝ) * (C * (4 * δ / α) ^ s) := by simp
    _ ≤ ((S.image f₀).card : ℝ) * (S.image f₁).card * (C * (4 * δ / α) ^ s) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))

/-- A cover by radius-delta intervals has at most four times as many
occupied floor bins, including interval endpoints. -/
theorem floor_bins_le_cover {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (T : Finset ℝ) (hcover : ∀ a ∈ S, ∃ c ∈ T, |f a - c| ≤ δ) :
    ((S.image (fun a => ⌊f a / δ⌋)).card : ℝ) ≤ 4 * T.card := by
  classical
  let g := fun a => if ha : a ∈ S then Classical.choose (hcover a ha) else 0
  have hg (a : Ω) (ha : a ∈ S) : g a ∈ T ∧ |f a - g a| ≤ δ := by
    simpa only [g, dite_eq_left ha] using Classical.choose_spec (hcover a ha)
  have hcell (c : ℝ) :
      (((S.filter (fun a => g a = c)).image (fun a => ⌊f a / δ⌋)).card : ℝ) ≤ 4 := by
    have h := card_floor_image_le (S.filter (fun a => g a = c)) f hδ (lo := c - δ) (hi := c + δ)
      (fun a ha => by
        obtain ⟨haS, hac⟩ := mem_filter.mp ha
        have hnear := (hg a haS).2
        rw [hac] at hnear
        obtain ⟨hl, hu⟩ := abs_le.mp hnear
        exact ⟨by linarith, by linarith⟩) (by linarith)
    apply h.trans_eq
    field_simp
    <;> ring
  have h := Submission.Lib.BR3CellCollision.Cover.image_card_le_of_fibers S (fun a => ⌊f a / δ⌋) g hcell
  have hsub : S.image g ⊆ T := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    exact (hg a ha).1
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) (by norm_num))

end Submission.Obl.br3_affine_block_law_closure_rules
