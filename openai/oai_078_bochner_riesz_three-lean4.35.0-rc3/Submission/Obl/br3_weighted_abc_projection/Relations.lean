import Submission.Obl.br3_weighted_graph_separation.Graph

namespace Submission.Obl.br3_weighted_abc_projection

open Finset

/-- Weighted cardinality of a finite relation, computed by columns. -/
lemma relation_sum_by_columns {X Y : Type*} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (H : Finset (X × Y)) (ν : Y → ℝ) (hH : H ⊆ A.product B) :
    (∑ p ∈ H, ν p.2) =
      ∑ j ∈ B, ν j * ((A.filter (fun x => (x, j) ∈ H)).card : ℝ) := by
  classical
  have hf : H.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B) = H :=
    filter_eq_self.mpr fun p hp => mem_product.mp (hH hp)
  have hh := Submission.Obl.br3_weighted_graph_separation.edgeMass_of_graph
    A B (fun _ => 1) ν H
  rw [hf, Submission.Obl.br3_weighted_graph_separation.edgeMass_eq] at hh
  simp only [one_mul] at hh
  rw [← hh, sum_comm]
  apply sum_congr rfl
  intro j hj
  simp only [one_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Restricting a relation to a tag sample counts precisely its original
columns over that sample. -/
lemma restricted_relation_card {X Y : Type*} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B J : Finset Y)
    (H : Finset (X × Y)) (hH : H ⊆ A.product B) :
    ((H.filter (fun p => p.2 ∈ J)).card : ℝ) =
      ∑ j ∈ J, ((A.filter (fun x => (x, j) ∈ H)).card : ℝ) := by
  classical
  have hsub : H.filter (fun p => p.2 ∈ J) ⊆ A.product J := by
    intro p hp
    obtain ⟨hpH, hpJ⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨(mem_product.mp (hH hpH)).1, hpJ⟩
  have hh := relation_sum_by_columns A J (H.filter (fun p => p.2 ∈ J)) (fun _ => 1) hsub
  simp only [sum_const, nsmul_eq_mul, mul_one, one_mul] at hh
  rw [hh]
  apply sum_congr rfl
  intro j hj
  have hf : A.filter (fun x => (x, j) ∈ H.filter (fun p => p.2 ∈ J)) =
      A.filter (fun x => (x, j) ∈ H) := by
    ext x
    simp [hj]
  rw [hf]

/-- An injective tag-position map preserves interval counts exactly. -/
lemma card_image_filter {X : Type*} (J : Finset X) (v : X → ℝ)
    (hv : Set.InjOn v (J : Set X)) (z r : ℝ) :
    (((J.image v).filter (fun y => |y - z| ≤ r)).card : ℝ) =
      ((J.filter (fun j => |v j - z| ≤ r)).card : ℝ) := by
  classical
  rw [filter_image, card_image_of_injOn (hv.mono (filter_subset _ _))]

/-- Replacing separated tags by their positions preserves a restricted
relation's cardinality and cannot add projection bins. -/
lemma relation_to_positions {X : Type*} [DecidableEq X] (A : Finset ℝ) (B J : Finset X)
    (H : Finset (ℝ × X)) (v : X → ℝ)
    (hH : H ⊆ A.product B) (hv : Set.InjOn v (J : Set X)) :
    let R := H.filter (fun p => p.2 ∈ J)
    let G := R.image (fun p => (p.1, v p.2))
    G ⊆ A.product (J.image v) ∧ G.card = R.card ∧
      ∀ c δ : ℝ,
        G.image (fun p => ⌊(p.1 + c * p.2) / δ⌋) ⊆
          H.image (fun p => ⌊(p.1 + c * v p.2) / δ⌋) := by
  classical
  dsimp only
  let R := H.filter (fun p => p.2 ∈ J)
  have hsub : R ⊆ H := filter_subset _ _
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨hqH, hqJ⟩ := mem_filter.mp hq
    exact mem_product.mpr ⟨(mem_product.mp (hH hqH)).1, mem_image_of_mem v hqJ⟩
  · apply card_image_of_injOn
    intro p hp q hq hpq
    apply Prod.ext
    · exact congrArg (fun z : ℝ × ℝ => z.1) hpq
    · exact hv (mem_filter.mp hp).2 (mem_filter.mp hq).2 (congrArg (fun z : ℝ × ℝ => z.2) hpq)
  · intro c δ y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (hsub hq)

end Submission.Obl.br3_weighted_abc_projection
