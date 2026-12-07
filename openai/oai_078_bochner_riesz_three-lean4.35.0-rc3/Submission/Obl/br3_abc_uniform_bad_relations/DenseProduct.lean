import Mathlib

set_option linter.unusedVariables false

namespace Submission.Obl.br3_abc_uniform_bad_relations

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Deleting rows and columns removes at most their full ambient populations of edges. -/
theorem relation_card_le_restriction_add
    (A X : Finset α) (B Y : Finset β) (F : Finset (α × β))
    (hF : F ⊆ A.product B) :
    F.card ≤ (F ∩ X.product Y).card + (A \ X).card * B.card +
      A.card * (B \ Y).card := by
  classical
  have hsub : F ⊆ ((F ∩ X.product Y) ∪ (A \ X).product B) ∪
      A.product (B \ Y) := by
    intro p hp
    have hpAB := Finset.mem_product.mp (hF hp)
    by_cases hx : p.1 ∈ X
    · by_cases hy : p.2 ∈ Y
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hp, Finset.mem_product.mpr ⟨hx, hy⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨hpAB.1, Finset.mem_sdiff.mpr ⟨hpAB.2, hy⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hpAB.1, hx⟩, hpAB.2⟩))
  calc
    F.card ≤ (((F ∩ X.product Y) ∪ (A \ X).product B) ∪
        A.product (B \ Y)).card := Finset.card_le_card hsub
    _ ≤ ((F ∩ X.product Y) ∪ (A \ X).product B).card +
        (A.product (B \ Y)).card := Finset.card_union_le _ _
    _ ≤ (F ∩ X.product Y).card + ((A \ X).product B).card +
        (A.product (B \ Y)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = (F ∩ X.product Y).card + (A \ X).card * B.card +
        A.card * (B \ Y).card := by
      simp only [Finset.product_eq_sprod, Finset.card_product]

/-- Intersections with a product cover are covered by the individual product intersections. -/
theorem relation_cover_card_le
    (Q : Finset (Finset α)) (R : Finset (Finset β)) (F : Finset (α × β)) :
    (F ∩ (Q.biUnion id).product (R.biUnion id)).card ≤
      ∑ p ∈ Q.product R, (F ∩ p.1.product p.2).card := by
  classical
  have hsub : F ∩ (Q.biUnion id).product (R.biUnion id) ⊆
      (Q.product R).biUnion (fun p => F ∩ p.1.product p.2) := by
    intro p hp
    obtain ⟨hpF, hpU⟩ := Finset.mem_inter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpU
    obtain ⟨X, hXQ, hxX⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨Y, hYR, hyY⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_biUnion.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hXQ, hYR⟩,
      Finset.mem_inter.mpr ⟨hpF, Finset.mem_product.mpr ⟨hxX, hyY⟩⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- The total area of pairwise disjoint coordinate pieces is at most the ambient area. -/
theorem sum_piece_products_le
    (A : Finset α) (B : Finset β)
    (Q : Finset (Finset α)) (R : Finset (Finset β))
    (hQ : ∀ X ∈ Q, X ⊆ A) (hR : ∀ Y ∈ R, Y ⊆ B)
    (hQdisj : (↑Q : Set (Finset α)).PairwiseDisjoint id)
    (hRdisj : (↑R : Set (Finset β)).PairwiseDisjoint id) :
    (∑ p ∈ Q.product R, (p.1.card : ℝ) * p.2.card) ≤ (A.card : ℝ) * B.card := by
  classical
  have hQsum : (∑ X ∈ Q, (X.card : ℝ)) ≤ (A.card : ℝ) := by
    have h : (Q.biUnion id).card ≤ A.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr hQ)
    rw [Finset.card_biUnion hQdisj] at h
    exact_mod_cast h
  have hRsum : (∑ Y ∈ R, (Y.card : ℝ)) ≤ (B.card : ℝ) := by
    have h : (R.biUnion id).card ≤ B.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr hR)
    rw [Finset.card_biUnion hRdisj] at h
    exact_mod_cast h
  calc
    (∑ p ∈ Q.product R, (p.1.card : ℝ) * p.2.card) =
        (∑ X ∈ Q, (X.card : ℝ)) * (∑ Y ∈ R, (Y.card : ℝ)) := by
      simp only [Finset.product_eq_sprod, Finset.sum_product, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ (A.card : ℝ) * B.card :=
      mul_le_mul hQsum hRsum (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (Nat.cast_nonneg _)

/-- Small coordinate remainders allow a dense relation to survive on some product of pieces. -/
theorem exists_dense_piece_product
    (A : Finset α) (B : Finset β)
    (Q : Finset (Finset α)) (R : Finset (Finset β))
    (hQne : Q.Nonempty) (hRne : R.Nonempty)
    (hQ : ∀ X ∈ Q, X ⊆ A) (hR : ∀ Y ∈ R, Y ⊆ B)
    (hQdisj : (↑Q : Set (Finset α)).PairwiseDisjoint id)
    (hRdisj : (↑R : Set (Finset β)).PairwiseDisjoint id)
    {θ ε : ℝ} (hθ : 0 ≤ θ) (hsmall : 4 * ε ≤ θ)
    (hQrem : ((A \ Q.biUnion id).card : ℝ) ≤ ε * A.card)
    (hRrem : ((B \ R.biUnion id).card : ℝ) ≤ ε * B.card)
    (F : Finset (α × β)) (hF : F ⊆ A.product B)
    (hFsize : θ * A.card * B.card ≤ (F.card : ℝ)) :
    ∃ p ∈ Q.product R, (θ / 2) * p.1.card * p.2.card ≤
      ((F ∩ p.1.product p.2).card : ℝ) := by
  classical
  have hdel : (F.card : ℝ) ≤
      ((F ∩ (Q.biUnion id).product (R.biUnion id)).card : ℝ) +
        ((A \ Q.biUnion id).card : ℝ) * B.card +
        (A.card : ℝ) * (B \ R.biUnion id).card := by
    exact_mod_cast relation_card_le_restriction_add A (Q.biUnion id) B (R.biUnion id) F hF
  have hleft := mul_le_mul_of_nonneg_right hQrem (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)
  have hright := mul_le_mul_of_nonneg_left hRrem (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
  have hbudget := mul_le_mul_of_nonneg_right hsmall
    (mul_nonneg (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
      (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card))
  have hretained : (θ / 2) * A.card * B.card ≤
      ((F ∩ (Q.biUnion id).product (R.biUnion id)).card : ℝ) := by
    nlinarith
  have hcover : ((F ∩ (Q.biUnion id).product (R.biUnion id)).card : ℝ) ≤
      ∑ p ∈ Q.product R, ((F ∩ p.1.product p.2).card : ℝ) := by
    exact_mod_cast relation_cover_card_le Q R F
  have harea := mul_le_mul_of_nonneg_left
    (sum_piece_products_le A B Q R hQ hR hQdisj hRdisj) (div_nonneg hθ (by norm_num : (0 : ℝ) ≤ 2))
  have hsum : (∑ p ∈ Q.product R, (θ / 2) * p.1.card * p.2.card) ≤
      (θ / 2) * A.card * B.card := by
    simpa only [Finset.mul_sum, mul_assoc] using harea
  exact Finset.exists_le_of_sum_le (hQne.product hRne)
    (hsum.trans (hretained.trans hcover))

variable {ι γ : Type*} [DecidableEq ι] [DecidableEq γ]

/-- If each label admits a choice from a bounded finite menu, one choice works for many labels. -/
theorem exists_popular_choice
    (S : Finset ι) (C : Finset γ) (Good : ι → γ → Prop)
    (hS : S.Nonempty) (hC : C.Nonempty)
    (hex : ∀ c ∈ C, ∃ p ∈ S, Good p c)
    {κ : ℝ} (hκ : 0 < κ) (hmenu : (S.card : ℝ) * κ ≤ 1) :
    ∃ p ∈ S, ∃ Z : Finset γ, Z ⊆ C ∧ Z.Nonempty ∧
      κ * C.card ≤ (Z.card : ℝ) ∧ ∀ c ∈ Z, Good p c := by
  classical
  have hcover : C ⊆ S.biUnion (fun p => C.filter (Good p)) := by
    intro c hc
    obtain ⟨p, hp, hpc⟩ := hex c hc
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hc, hpc⟩⟩
  have hcount : (C.card : ℝ) ≤ ∑ p ∈ S, ((C.filter (Good p)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hsum : (∑ p ∈ S, κ * C.card) ≤
      ∑ p ∈ S, ((C.filter (Good p)).card : ℝ) := by
    calc
      (∑ p ∈ S, κ * C.card) = ((S.card : ℝ) * κ) * C.card := by
        simp [mul_assoc]
      _ ≤ (C.card : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hmenu
          (Nat.cast_nonneg C.card : (0 : ℝ) ≤ C.card)
      _ ≤ _ := hcount
  obtain ⟨p, hp, hpop⟩ := Finset.exists_le_of_sum_le hS hsum
  have hZpos : 0 < ((C.filter (Good p)).card : ℝ) :=
    (mul_pos hκ (by exact_mod_cast Finset.card_pos.mpr hC)).trans_le hpop
  refine ⟨p, hp, C.filter (Good p), Finset.filter_subset _ _,
    Finset.card_pos.mp (by exact_mod_cast hZpos), hpop, ?_⟩
  exact fun c hc => (Finset.mem_filter.mp hc).2

/-- The same coordinate pieces retain a dense relation for many original labels. -/
theorem exists_common_dense_piece_product
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (Q : Finset (Finset α)) (R : Finset (Finset β))
    (hC : C.Nonempty) (hQne : Q.Nonempty) (hRne : R.Nonempty)
    (hQ : ∀ X ∈ Q, X ⊆ A) (hR : ∀ Y ∈ R, Y ⊆ B)
    (hQdisj : (↑Q : Set (Finset α)).PairwiseDisjoint id)
    (hRdisj : (↑R : Set (Finset β)).PairwiseDisjoint id)
    {θ ε κ : ℝ} (hθ : 0 ≤ θ) (hsmall : 4 * ε ≤ θ)
    (hκ : 0 < κ) (hmenu : (Q.card : ℝ) * R.card * κ ≤ 1)
    (hQrem : ((A \ Q.biUnion id).card : ℝ) ≤ ε * A.card)
    (hRrem : ((B \ R.biUnion id).card : ℝ) ≤ ε * B.card)
    (F : γ → Finset (α × β))
    (hF : ∀ c ∈ C, F c ⊆ A.product B ∧ θ * A.card * B.card ≤ ((F c).card : ℝ)) :
    ∃ X ∈ Q, ∃ Y ∈ R, ∃ Z : Finset γ, Z ⊆ C ∧ Z.Nonempty ∧
      κ * C.card ≤ (Z.card : ℝ) ∧
      ∀ c ∈ Z, (θ / 2) * X.card * Y.card ≤ (((F c) ∩ X.product Y).card : ℝ) := by
  classical
  have hmenu' : ((Q.product R).card : ℝ) * κ ≤ 1 := by
    simpa only [Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul] using hmenu
  obtain ⟨p, hp, Z, hZC, hZne, hZsize, hZdense⟩ :=
    exists_popular_choice (Q.product R) C
      (fun p c => (θ / 2) * p.1.card * p.2.card ≤
        (((F c) ∩ p.1.product p.2).card : ℝ))
      (hQne.product hRne) hC
      (fun c hc => exists_dense_piece_product A B Q R hQne hRne hQ hR
        hQdisj hRdisj hθ hsmall hQrem hRrem (F c) (hF c hc).1 (hF c hc).2)
      hκ hmenu'
  exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2,
    Z, hZC, hZne, hZsize, hZdense⟩

end Submission.Obl.br3_abc_uniform_bad_relations
