import Submission.Obl.br3_rw_regularize.Combinatorics

namespace Submission.Obl.br3_critical_sparse_of_kt

open Finset
open scoped BigOperators

theorem image_card_mul {X Y : Type*} [DecidableEq Y]
    (S : Finset X) (f : X → Y) (M : ℕ)
    (hmass : ∀ y ∈ S.image f, (S.filter (fun x => f x = y)).card = M) :
    S.card = (S.image f).card * M := by
  classical
  calc
    S.card = ∑ y ∈ S.image f, (S.filter (fun x => f x = y)).card :=
      card_eq_sum_card_image f S
    _ = ∑ _y ∈ S.image f, M := sum_congr rfl hmass
    _ = _ := by simp

theorem filter_image_card_mul {X Y : Type*} [DecidableEq Y]
    (S : Finset X) (f : X → Y) (p : Y → Prop) [DecidablePred p] (M : ℕ)
    (hmass : ∀ y ∈ S.image f, (S.filter (fun x => f x = y)).card = M) :
    (S.filter (fun x => p (f x))).card = ((S.image f).filter p).card * M := by
  classical
  have h := Submission.Obl.br3_rw_regularize.card_filter_mem S f
    ((S.image f).filter p) M (fun y hy => hmass y (mem_filter.mp hy).1)
  convert h using 1
  congr 1
  ext x
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨hx, ⟨x, hx, rfl⟩, hp⟩
  · rintro ⟨hx, _, hp⟩
    exact ⟨hx, hp⟩

theorem card_filter_le_image_mul {X Y : Type*} [DecidableEq Y]
    (S : Finset X) (f : X → Y) (p : X → Prop) [DecidablePred p] (M : ℕ)
    (hmass : ∀ y ∈ S.image f, (S.filter (fun x => f x = y)).card ≤ M) :
    (S.filter p).card ≤ ((S.filter p).image f).card * M := by
  classical
  calc
    _ = ∑ y ∈ (S.filter p).image f,
        ((S.filter p).filter (fun x => f x = y)).card := card_eq_sum_card_image f _
    _ ≤ ∑ _y ∈ (S.filter p).image f, M := by
      apply sum_le_sum
      intro y hy
      apply le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _)))
      exact hmass y (image_subset_image (filter_subset p S) hy)
    _ = _ := by simp

end Submission.Obl.br3_critical_sparse_of_kt
