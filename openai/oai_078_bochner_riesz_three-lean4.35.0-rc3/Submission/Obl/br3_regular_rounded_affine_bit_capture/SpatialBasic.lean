import Mathlib
import Submission.Obl.br3_abc_uniform_bad_relations.Grid
import Submission.Obl.br3_isotropic_grid_projections.Counting

set_option linter.unusedVariables false

/-!
# Elementary counting for the spatial entropy estimate

Generic finite counting facts used by the hit-cell argument:

* a set of integers of diameter at most one has at most two elements;
* under exactly equal fibre populations, the mass of the cells hit by a subset
  is the number of hit cells times the common population (`hull_card_mul`);
* the hull of hit cells shrinks when the dyadic grid is refined.
-/

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

open Finset
open Submission.Obl.br3_abc_uniform_bad_relations

/-- A finite set of integers of diameter at most one has at most two elements. -/
theorem int_card_le_two {S : Finset ℤ} (h : ∀ a ∈ S, ∀ b ∈ S, a - b ≤ 1) :
    S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · have hsub : S ⊆ Finset.Icc (S.min' hS) (S.min' hS + 1) := by
      intro b hb
      have h1 : S.min' hS ≤ b := S.min'_le b hb
      have h2 := h b hb (S.min' hS) (S.min'_mem hS)
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    calc S.card ≤ (Finset.Icc (S.min' hS) (S.min' hS + 1)).card := Finset.card_le_card hsub
      _ = 2 := by rw [Int.card_Icc]; omega

/-- Integer labels with pairwise differences at most one take at most two values. -/
theorem image_card_le_two {X : Type*} (S : Finset X) (f : X → ℤ)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x - f y ≤ 1) : (S.image f).card ≤ 2 := by
  classical
  apply int_card_le_two
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  exact h x hx y hy

/-- Under exactly equal fibre populations, the mass of the cells hit by `S` times the
number of occupied cells equals the number of hit cells times the total mass. -/
theorem hull_card_mul {α β : Type*} [DecidableEq β] (f : α → β) (B S : Finset α)
    (hS : S ⊆ B)
    (hreg : ∀ x ∈ B, ∀ y ∈ B,
      (B.filter (fun z => f z = f x)).card = (B.filter (fun z => f z = f y)).card) :
    (B.filter (fun y => f y ∈ S.image f)).card * (B.image f).card =
      (S.image f).card * B.card := by
  classical
  rcases B.eq_empty_or_nonempty with hB | ⟨x₀, hx₀⟩
  · subst hB
    have hS0 : S = ∅ := Finset.subset_empty.mp hS
    subst hS0
    simp
  · set ρ := (B.filter (fun z => f z = f x₀)).card with hρ
    have hfib : ∀ c ∈ B.image f, (B.filter (fun z => f z = c)).card = ρ := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      exact hreg x hx x₀ hx₀
    have hsum : ∀ X ⊆ B.image f, (B.filter (fun y => f y ∈ X)).card = X.card * ρ := by
      intro X hX
      have hmaps : Set.MapsTo f (B.filter (fun y => f y ∈ X) : Set α) (X : Set β) := by
        intro y hy
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      rw [Finset.sum_congr rfl (g := fun _ => ρ)]
      · simp
      · intro c hc
        rw [Finset.filter_filter, ← hfib c (hX hc)]
        congr 1
        apply Finset.filter_congr
        intro z hz
        constructor
        · rintro ⟨_, h⟩
          exact h
        · intro h
          exact ⟨h ▸ hc, h⟩
    have h1 := hsum (S.image f) (Finset.image_subset_image hS)
    have h2 := hsum (B.image f) (subset_refl _)
    have h3 : B.filter (fun y => f y ∈ B.image f) = B := by
      apply Finset.filter_true_of_mem
      intro y hy
      exact Finset.mem_image_of_mem f hy
    rw [h3] at h2
    rw [h1, h2]
    ring

/-- The source points lying in dyadic cells hit by `S`. -/
noncomputable def hull (r : ℕ) (B S : Finset ℝ) (k : ℕ) : Finset ℝ := by
  classical
  exact B.filter (fun y => scalarGrid r k y ∈ S.image (scalarGrid r k))

/-- Refining the grid can only shrink the hull of hit cells. -/
theorem hull_card_antitone (r : ℕ) (B S : Finset ℝ) {a b : ℕ} (hab : a ≤ b) :
    (hull r B S b).card ≤ (hull r B S a).card := by
  classical
  apply Finset.card_le_card
  intro y hy
  simp only [hull, Finset.mem_filter, Finset.mem_image] at hy ⊢
  obtain ⟨hyB, g, hg, hgy⟩ := hy
  exact ⟨hyB, g, hg, scalarGrid_nesting r a b hab g y hgy⟩

/-- A subset lies in its own hull. -/
theorem card_le_hull_card (r : ℕ) {B S : Finset ℝ} (hS : S ⊆ B) (k : ℕ) :
    S.card ≤ (hull r B S k).card := by
  classical
  apply Finset.card_le_card
  intro y hy
  simp only [hull, Finset.mem_filter, Finset.mem_image]
  exact ⟨hS hy, y, hy, rfl⟩

/-- The hull is part of the source set. -/
theorem hull_card_le (r : ℕ) (B S : Finset ℝ) (k : ℕ) : (hull r B S k).card ≤ B.card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Under exact regularity at block depth `k`, hull mass times occupied cells equals
hit cells times total mass. -/
theorem hull_card_mul_count (r : ℕ) {B S : Finset ℝ} (hS : S ⊆ B) (k : ℕ)
    (hreg : ∀ x ∈ B, ∀ y ∈ B,
      (B.filter (fun z => scalarGrid r k z = scalarGrid r k x)).card =
        (B.filter (fun z => scalarGrid r k z = scalarGrid r k y)).card) :
    (hull r B S k).card * (B.image (scalarGrid r k)).card =
      (S.image (scalarGrid r k)).card * B.card := by
  classical
  have h := hull_card_mul (scalarGrid r k) B S hS hreg
  simpa only [hull] using h

end Submission.Obl.br3_regular_rounded_affine_bit_capture
