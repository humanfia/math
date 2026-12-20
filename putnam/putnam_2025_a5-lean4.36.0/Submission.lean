import ChallengeDeps
import Submission.Helpers
import Submission.Bridge

open Finset

namespace Submission

open Submission.Alg
open Submission.Bridge

theorem putnam_2025_a5
    (n : ℕ)
    (hn : 1 ≤ n)
    (s : Fin n → ℤˣ) :
    (∀ t : Fin n → ℤˣ, f n t ≤ f n s) ↔ s ∈ ((fun n => {s | (∀ i : Fin n, s i = (-1) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1) ^ i.val)}) : (n : ℕ) → Set (Fin n → ℤˣ) ) n := by
  have key : ∀ t : Fin n → ℤˣ,
      (f n t = cvec n 1 0 ↔
        (∀ i : Fin n, t i = (-1 : ℤˣ) ^ (i.val + 1)) ∨
          (∀ i : Fin n, t i = (-1 : ℤˣ) ^ i.val)) := by
    intro t
    rw [f_eq_dual n t, (dual_one_le n hn (fun i => decide (t i = 1))).2, dictD n t, dictU n t]
  have hle : ∀ t : Fin n → ℤˣ, f n t ≤ cvec n 1 0 := fun t => by
    rw [f_eq_dual n t]
    exact (dual_one_le n hn (fun i => decide (t i = 1))).1
  have hex : ∃ t : Fin n → ℤˣ, f n t = cvec n 1 0 := by
    refine ⟨fun i => (-1 : ℤˣ) ^ (i.val + 1), ?_⟩
    rw [key]
    exact Or.inl fun i => rfl
  have hmem : s ∈ ((fun n => {s | (∀ i : Fin n, s i = (-1) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1) ^ i.val)}) : (n : ℕ) → Set (Fin n → ℤˣ) ) n ↔
      (∀ i : Fin n, s i = (-1 : ℤˣ) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1 : ℤˣ) ^ i.val) := by
    simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have h1 : cvec n 1 0 ≤ f n s := by
      obtain ⟨t, ht⟩ := hex
      rw [← ht]
      exact h t
    exact hmem.mpr ((key s).mp (le_antisymm (hle s) h1))
  · intro h
    have h2 : f n s = cvec n 1 0 := (key s).mpr (hmem.mp h)
    intro t
    rw [h2]
    exact hle t

end Submission
