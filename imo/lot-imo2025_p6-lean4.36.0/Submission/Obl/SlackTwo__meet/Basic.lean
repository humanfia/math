import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingStructure
import Submission.Lib.FoolingSlots

set_option linter.unusedVariables false

/-!
# Basic setup for `Submission.SlackTwo.meet`

A black set `B` of `n` cells of the `n × n` board with no two in a row and no two in a
column is the graph of a permutation `σ : Fin n → Fin n`.  This file sets up `σ`, the
horizontal slots of a cross cell (`own flag` and `cross flag`), and their elementary
properties.

Helper declarations live in `namespace Submission.Obl.SlackTwo__meet`.
-/

namespace Submission.Obl.SlackTwo__meet

open Imo2025P6

variable {n : ℕ}

/-- A set of `n` cells with distinct rows contains exactly one cell in each row: this is the
column of the black cell of row `r`. -/
theorem exists_row_black [NeZero n] {B : Finset (Point n)} (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q) :
    ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ B := by
  classical
  have hinj : Set.InjOn (fun p : Point n => p.1) (↑B : Set (Point n)) := by
    intro p hp q hq hpq
    exact hrow p hp q hq hpq
  have hc : (B.image (fun p : Point n => p.1)).card = n := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hu : B.image (fun p : Point n => p.1) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hc]; simp
  intro r
  have hr : r ∈ B.image (fun p : Point n => p.1) := by rw [hu]; exact Finset.mem_univ r
  obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp hr
  exact ⟨p.2, by simpa [← hpr] using hp⟩

/-- The column function of the black set. -/
noncomputable def sigmaOf [NeZero n] (B : Finset (Point n)) (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q) : Fin n → Fin n :=
  fun r => Classical.choose (exists_row_black hcard hrow r)

theorem sigmaOf_mem [NeZero n] (B : Finset (Point n)) (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q) (r : Fin n) :
    (r, sigmaOf B hcard hrow r) ∈ B :=
  Classical.choose_spec (exists_row_black hcard hrow r)

theorem sigmaOf_unique [NeZero n] (B : Finset (Point n)) (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    {r c : Fin n} (h : (r, c) ∈ B) : c = sigmaOf B hcard hrow r := by
  have h1 : (r, c) = (r, sigmaOf B hcard hrow r) :=
    hrow (r, c) h (r, sigmaOf B hcard hrow r) (sigmaOf_mem B hcard hrow r) rfl
  exact congrArg Prod.snd h1

theorem sigmaOf_injective [NeZero n] (B : Finset (Point n)) (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q) :
    Function.Injective (sigmaOf B hcard hrow) := by
  intro r r' h
  have h1 : (r, sigmaOf B hcard hrow r) ∈ B := sigmaOf_mem B hcard hrow r
  have h2 : (r', sigmaOf B hcard hrow r') ∈ B := sigmaOf_mem B hcard hrow r'
  have h3 : (r, sigmaOf B hcard hrow r) = (r', sigmaOf B hcard hrow r') :=
    hcol _ h1 _ h2 (by rw [h])
  exact congrArg Prod.fst h3

end Submission.Obl.SlackTwo__meet
