import Mathlib

namespace Submission.Lib.BR3IntegerEnergy

open Finset

/-- A singleton second factor has exactly as many sums as the first factor has points. -/
theorem sumset_card_singleton_right (A : Finset ℤ) (b : ℤ) :
    ((A.product {b}).image (fun p => p.1 + p.2)).card = A.card := by
  have heq : (A.product {b}).image (fun p => p.1 + p.2) = A.image (fun a => a + b) := by
    ext z
    constructor
    · intro hz
      obtain ⟨p, hp, hz⟩ := mem_image.mp hz
      obtain ⟨ha, hc⟩ := mem_product.mp hp
      have hb : p.2 = b := mem_singleton.mp hc
      exact mem_image.mpr ⟨p.1, ha, by simpa only [hb] using hz⟩
    · intro hz
      obtain ⟨a, ha, hz⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, mem_singleton_self b⟩, hz⟩
  rw [heq]
  exact card_image_of_injective A (fun x y h => by omega)

/-- The asymmetric extraction is immediate when the allowed retained mass of `B` is at most one. -/
theorem small_second_set_sumset (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty)
    (t K : ℝ) (ht : t ≤ 1) (hBsmall : t * B.card ≤ 1) (hK : 1 ≤ K) :
    ∃ X Y : Finset ℤ, X ⊆ A ∧ Y ⊆ B ∧ X.Nonempty ∧ Y.Nonempty ∧
      t * A.card ≤ (X.card : ℝ) ∧ t * B.card ≤ (Y.card : ℝ) ∧
      (((X.product Y).image (fun p => p.1 + p.2)).card : ℝ) ≤ K * X.card := by
  obtain ⟨b, hb⟩ := hB
  refine ⟨A, {b}, Subset.rfl, singleton_subset_iff.mpr hb, hA, singleton_nonempty b, ?_, ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ A.card by positivity)
  · simpa only [card_singleton, Nat.cast_one] using hBsmall
  · rw [sumset_card_singleton_right]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hK (show (0 : ℝ) ≤ A.card by positivity)

/-- A singleton tree has one occupied child in every occupied parent, for arbitrary labels. -/
theorem singleton_one_child {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x : α) (q : ℕ → α → β) (k : ℕ) :
    ∀ y ∈ ({x} : Finset α),
      ((({x} : Finset α).filter (fun z => q k z = q k y)).image (q (k + 1))).card = 1 := by
  intro y hy
  have hyx : y = x := mem_singleton.mp hy
  subst y
  have hf : ({x} : Finset α).filter (fun z => q k z = q k x) = {x} := by
    apply filter_eq_self.mpr
    intro z hz
    obtain rfl := mem_singleton.mp hz
    rfl
  rw [hf, image_singleton, card_singleton]

/-- Small second sets satisfy the unbranching alternative at every level. -/
theorem small_second_set_tree (A B : Finset ℤ) (hB : B.Nonempty)
    (t : ℝ) (ht : t ≤ 1) (hBsmall : t * B.card ≤ 1) (r : ℕ → ℤ → ℤ) :
    ∃ A' B' : Finset ℤ, A' ⊆ A ∧ B' ⊆ B ∧
      t * A.card ≤ (A'.card : ℝ) ∧ t * B.card ≤ (B'.card : ℝ) ∧
      ∀ k : ℕ, ∀ x ∈ B',
        ((B'.filter (fun y => r k y = r k x)).image (r (k + 1))).card = 1 := by
  obtain ⟨b, hb⟩ := hB
  refine ⟨A, {b}, Subset.rfl, singleton_subset_iff.mpr hb, ?_, ?_, ?_⟩
  · simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ A.card by positivity)
  · simpa only [card_singleton, Nat.cast_one] using hBsmall
  · exact fun k => singleton_one_child b r k

end Submission.Lib.BR3IntegerEnergy
