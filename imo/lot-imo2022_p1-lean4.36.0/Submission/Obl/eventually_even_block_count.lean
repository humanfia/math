import Mathlib
import ChallengeDeps
import Submission.Obl.operation_rotation_step
import Submission.Obl.block_count_rotation
import Submission.Obl.block_count_parity
import Submission.Obl.block_count_lower_bound
set_option linter.unusedVariables false

/-!
# `Submission.eventually_even_block_count`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.eventually_even_block_count`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/eventually_even_block_count/`
belong to this obligation.
-/

namespace Submission.Obl.eventually_even_block_count

open Imo2022P1
open scoped Finset

/-- The number of chains of a row: the number of positions that start a chain. -/
def blockCount {n : ℕ} (c : Row n) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * n))).filter
    (fun i : Fin (2 * n) => i.val = 0 ∨ c ⟨i.val - 1, by omega⟩ ≠ c i)).card

/-- The cyclic rotation of a row by `a`. -/
def rot {n : ℕ} (a : Fin (2 * n)) (c : Row n) : Row n :=
  fun i => c ⟨((i : ℕ) + (a : ℕ)) % (2 * n),
    Nat.mod_lt _ (by have := a.isLt; omega)⟩

end Submission.Obl.eventually_even_block_count

open Submission.Obl.eventually_even_block_count

theorem Submission.eventually_even_block_count : ∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n) (c : ℕ → Imo2022P1.Row n) (T : ℕ), n ≤ k → (∀ t : ℕ, c (t + 1) = Imo2022P1.Row.operationOneBased hk1 hkn (c t)) → (∀ t : ℕ, T ≤ t → ((Imo2022P1.Row.chainRight (c t) ⟨k - 1, by omega⟩ : ℕ) = 2 * n - 1)) → (∀ t : ℕ, T ≤ t → ¬ (c t).leftmostNSame) → (∀ t : ℕ, T ≤ t → 2 * n - ((Imo2022P1.Row.chainLeft (c t) ⟨k - 1, by omega⟩ : ℕ)) < n) → ∃ (T' m : ℕ), T ≤ T' ∧ 4 ≤ m ∧ Even m ∧ (∀ t : ℕ, T' ≤ t → ((Finset.univ : Finset (Fin (2 * n))).filter (fun i : Fin (2 * n) => i.val = 0 ∨ c t ⟨i.val - 1, by omega⟩ ≠ c t i)).card = m) ∧ (∀ t : ℕ, T' ≤ t → c t ⟨0, by omega⟩ ≠ c t ⟨2 * n - 1, by omega⟩) := by
  intro n k hk1 hkn c T hnk hstep hlast hns hub
  have hn : 0 < n := by omega
  let p : Fin (2 * n) := ⟨k - 1, by omega⟩
  let a : ℕ → Fin (2 * n) := fun t => (c t).chainLeft p
  have hlast' : ∀ t : ℕ, T ≤ t → ((c t).chainRight p : ℕ) = 2 * n - 1 := by
    intro t ht
    exact hlast t ht
  have hub' : ∀ t : ℕ, T ≤ t → 2 * n - ((c t).chainLeft p : ℕ) < n := by
    intro t ht
    exact hub t ht
  -- Step analysis: a_t is nonzero, starts a chain, the step is its rotation, and the
  -- end coins of the next row differ.
  have hstep1 : ∀ t : ℕ, T ≤ t →
      ((a t : ℕ) ≠ 0) ∧
      (c t ⟨(a t : ℕ) - 1, by omega⟩ ≠ c t (a t)) ∧
      (c (t + 1) = rot (a t) (c t)) ∧
      ((c (t + 1)) ⟨0, by omega⟩ ≠ (c (t + 1)) ⟨2 * n - 1, by omega⟩) := by
    intro t ht
    have hne : ((c t).chainLeft p : ℕ) ≠ 0 := by
      have h := hub' t ht
      have hlt := ((c t).chainLeft p).isLt
      omega
    obtain ⟨hrot, hends, hstart⟩ :=
      Submission.operation_rotation_step n (c t) p hn (hlast' t ht) hne
    have hstep' : c (t + 1) = Imo2022P1.Row.operation p (c t) := by
      show c (t + 1) = Imo2022P1.Row.operationOneBased hk1 hkn (c t)
      exact hstep t
    have hane : (a t : ℕ) ≠ 0 := hne
    have hstart' : c t ⟨(a t : ℕ) - 1, by omega⟩ ≠ c t (a t) := hstart
    have hrot' : c (t + 1) = rot (a t) (c t) := by
      rw [hstep']
      exact hrot
    refine ⟨hane, hstart', hrot', ?_⟩
    rw [hstep']
    exact hends
  -- From `T + 1` on, the end coins of the row differ.
  have hends_t : ∀ t : ℕ, T + 1 ≤ t →
      (c t) ⟨0, by omega⟩ ≠ (c t) ⟨2 * n - 1, by omega⟩ := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact (hstep1 s (by omega)).2.2.2
  -- The chain count does not change at any step from `T + 1` on.
  have hcnt : ∀ t : ℕ, T + 1 ≤ t → blockCount (c (t + 1)) = blockCount (c t) := by
    intro t ht
    obtain ⟨hane, hstart, hrot, hends⟩ := hstep1 t (by omega)
    have h2 := Submission.block_count_rotation n (c t) (a t) hn hane hstart (hends_t t ht)
    rw [hrot]
    show ((Finset.univ : Finset (Fin (2 * n))).filter (fun i : Fin (2 * n) =>
        i.val = 0 ∨
          (fun j : Fin (2 * n) =>
              c t ⟨((j : ℕ) + (a t : ℕ)) % (2 * n), Nat.mod_lt _ (by omega)⟩)
            ⟨i.val - 1, by omega⟩ ≠
          (fun j : Fin (2 * n) =>
              c t ⟨((j : ℕ) + (a t : ℕ)) % (2 * n), Nat.mod_lt _ (by omega)⟩) i)).card =
      ((Finset.univ : Finset (Fin (2 * n))).filter (fun i : Fin (2 * n) =>
        i.val = 0 ∨ c t ⟨i.val - 1, by omega⟩ ≠ c t i)).card
    exact h2
  -- Hence the count is constant from `T + 1` on.
  have hcount : ∀ t : ℕ, T + 1 ≤ t → blockCount (c t) = blockCount (c (T + 1)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
        rw [hcnt m (by omega)]
        exact ih
  -- At `T + 1` the count is even and at least 4.
  have heven : Even (blockCount (c (T + 1))) :=
    Submission.block_count_parity n (c (T + 1)) hn (hends_t (T + 1) (by omega))
  have hlow := Submission.block_count_lower_bound n k hk1 hkn (c (T + 1))
    (hlast' (T + 1) (by omega)) (hub' (T + 1) (by omega)) (hns (T + 1) (by omega))
  have hpos : 0 < blockCount (c (T + 1)) := by
    unfold blockCount
    apply Finset.card_pos.mpr
    exact ⟨⟨0, by omega⟩, by simp⟩
  refine ⟨T + 1, blockCount (c (T + 1)), by omega, ?_, heven, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := heven
    have hlow' : blockCount (c (T + 1)) ≠ 1 ∧ blockCount (c (T + 1)) ≠ 2 := hlow
    omega
  · intro t ht
    show blockCount (c t) = blockCount (c (T + 1))
    exact hcount t ht
  · intro t ht
    exact hends_t t ht
