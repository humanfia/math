import Mathlib

namespace Submission.Obl.br3_critical_sparse_of_kt

open Finset
open scoped BigOperators

def ContentCovers {X A : Type*} (U : Finset X) (hit : A → X → Prop) (Q : Finset A) : Prop :=
  ∀ x ∈ U, ∃ a ∈ Q, hit a x

/-- A finite cover has a least-cost subcover, for arbitrary real costs. -/
theorem exists_content_minimum {X A : Type*} [DecidableEq A]
    (U : Finset X) (C : Finset A) (hit : A → X → Prop) (w : A → ℝ)
    (hC : ContentCovers U hit C) :
    ∃ Q ⊆ C, ContentCovers U hit Q ∧
      ∀ R ⊆ C, ContentCovers U hit R → (∑ a ∈ Q, w a) ≤ ∑ a ∈ R, w a := by
  classical
  let S := C.powerset.filter (ContentCovers U hit)
  have hS : S.Nonempty := ⟨C, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hC⟩⟩
  obtain ⟨Q, hQ, hmin⟩ := S.exists_min_image (fun Q => ∑ a ∈ Q, w a) hS
  obtain ⟨hQC, hcover⟩ := mem_filter.mp hQ
  refine ⟨Q, mem_powerset.mp hQC, hcover, ?_⟩
  intro R hRC hR
  exact hmin R (mem_filter.mpr ⟨mem_powerset.mpr hRC, hR⟩)

/-- Replacing all selected descendants by one admissible parent bounds their
total cost by that parent's cost. -/
theorem content_minimum_exchange {X A : Type*} [DecidableEq A]
    (U : Finset X) (C Q D : Finset A) (hit : A → X → Prop) (w : A → ℝ)
    (hQC : Q ⊆ C) (hQ : ContentCovers U hit Q)
    (hmin : ∀ R ⊆ C, ContentCovers U hit R → (∑ a ∈ Q, w a) ≤ ∑ a ∈ R, w a)
    (hDQ : D ⊆ Q) (a : A) (ha : a ∈ C) (hwa : 0 ≤ w a)
    (hparent : ∀ b ∈ D, ∀ x ∈ U, hit b x → hit a x) :
    (∑ b ∈ D, w b) ≤ w a := by
  classical
  let R := insert a (Q \ D)
  have hRC : R ⊆ C := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact ha
    · exact hQC (mem_sdiff.mp hb).1
  have hcover : ContentCovers U hit R := by
    intro x hx
    obtain ⟨b, hb, hbx⟩ := hQ x hx
    by_cases hbd : b ∈ D
    · exact ⟨a, mem_insert_self _ _, hparent b hbd x hx hbx⟩
    · exact ⟨b, mem_insert_of_mem (mem_sdiff.mpr ⟨hb, hbd⟩), hbx⟩
  have hfirst := hmin R hRC hcover
  have hsecond : (∑ b ∈ R, w b) ≤ w a + ∑ b ∈ Q \ D, w b := by
    by_cases hmem : a ∈ Q \ D
    · simp only [R, insert_eq_of_mem hmem]
      linarith
    · rw [show R = insert a (Q \ D) from rfl, sum_insert hmem]
  have hsplit : (∑ b ∈ Q \ D, w b) + ∑ b ∈ D, w b = ∑ b ∈ Q, w b :=
    sum_sdiff hDQ
  linarith

/-- A positive-cost minimum never contains a redundant label. -/
theorem content_minimum_irredundant {X A : Type*} [DecidableEq A]
    (U : Finset X) (C Q : Finset A) (hit : A → X → Prop) (w : A → ℝ)
    (hQC : Q ⊆ C) (hQ : ContentCovers U hit Q)
    (hmin : ∀ R ⊆ C, ContentCovers U hit R → (∑ a ∈ Q, w a) ≤ ∑ a ∈ R, w a)
    (a : A) (ha : a ∈ Q) (hwa : 0 < w a) :
    ¬ContentCovers U hit (Q.erase a) := by
  classical
  intro hcover
  have hh := hmin (Q.erase a) ((erase_subset _ _).trans hQC) hcover
  have he : (∑ b ∈ Q.erase a, w b) + w a = ∑ b ∈ Q, w b := sum_erase_add _ _ ha
  linarith

/-- The selected labels of one cost inside a parent obey the corresponding
packing bound. An antichain hypothesis is unnecessary. -/
theorem content_minimum_count_bound {X A : Type*} [DecidableEq A]
    (U : Finset X) (C Q D : Finset A) (hit : A → X → Prop) (w : A → ℝ)
    (hQC : Q ⊆ C) (hQ : ContentCovers U hit Q)
    (hmin : ∀ R ⊆ C, ContentCovers U hit R → (∑ a ∈ Q, w a) ≤ ∑ a ∈ R, w a)
    (hDQ : D ⊆ Q) (a : A) (ha : a ∈ C) (hwa : 0 ≤ w a)
    (hparent : ∀ b ∈ D, ∀ x ∈ U, hit b x → hit a x)
    (c : ℝ) (hc : ∀ b ∈ D, w b = c) :
    (D.card : ℝ) * c ≤ w a := by
  have hh := content_minimum_exchange U C Q D hit w hQC hQ hmin hDQ a ha hwa hparent
  have he : (∑ b ∈ D, w b) = (D.card : ℝ) * c := by
    calc
      _ = ∑ _b ∈ D, c := sum_congr rfl hc
      _ = _ := by simp
  rwa [he] at hh

/-- Summing the exchange bound over the occupied coarse cells gives the
packing estimate for a subset of a single selected level. -/
theorem content_minimum_group_bound {X A B : Type*} [DecidableEq A] [DecidableEq B]
    (U : Finset X) (C Q D : Finset A) (hit : A → X → Prop) (w : A → ℝ)
    (hQC : Q ⊆ C) (hQ : ContentCovers U hit Q)
    (hmin : ∀ R ⊆ C, ContentCovers U hit R → (∑ a ∈ Q, w a) ≤ ∑ a ∈ R, w a)
    (hDQ : D ⊆ Q) (f : A → B) (parent : B → A)
    (hparent_mem : ∀ y ∈ D.image f, parent y ∈ C)
    (hparent_cost : ∀ y ∈ D.image f, 0 ≤ w (parent y))
    (hparent_hit : ∀ a ∈ D, ∀ x ∈ U, hit a x → hit (parent (f a)) x)
    (c W : ℝ) (hc : ∀ a ∈ D, w a = c)
    (hW : ∀ y ∈ D.image f, w (parent y) ≤ W) :
    (D.card : ℝ) * c ≤ ((D.image f).card : ℝ) * W := by
  classical
  have hfiber (y : B) (hy : y ∈ D.image f) :
      (((D.filter (fun a => f a = y)).card : ℝ) * c) ≤ W := by
    apply le_trans (content_minimum_count_bound U C Q (D.filter (fun a => f a = y))
      hit w hQC hQ hmin ((filter_subset _ _).trans hDQ) (parent y)
      (hparent_mem y hy) (hparent_cost y hy) ?_ c ?_) (hW y hy)
    · intro a ha x hx hh
      have hh' := hparent_hit a (mem_filter.mp ha).1 x hx hh
      simpa only [(mem_filter.mp ha).2] using hh'
    · intro a ha
      exact hc a (mem_filter.mp ha).1
  calc
    _ = ∑ y ∈ D.image f, (((D.filter (fun a => f a = y)).card : ℝ) * c) := by
      rw [← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_image f D]
    _ ≤ ∑ _y ∈ D.image f, W := sum_le_sum hfiber
    _ = _ := by simp

end Submission.Obl.br3_critical_sparse_of_kt
