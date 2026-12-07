import Mathlib
import ChallengeDeps
import Submission.Obl.row_state_second
set_option linter.unusedVariables false

/-!
# `Submission.row_boundary_res2`

Boundary run case `n % 12 = 2`: for `n ≥ 10` with `n % 12 = 2`, if `p` is the
canonical row pattern of order `n` (with the column-pattern bit in the last
column) and `q` is the canonical row pattern of order `n+1`, then every zero-run
of `q` starting at a position `s` with `s + 5 > n` contains exactly one position
where `p` is false.

For the residue `r = n % 12 = 2` the two packed literals happen to continue
the period-3 pattern through the last three positions:

* `q j = true ↔ j % 3 = 1` for all `j ≤ n` (the stored end bits at `n-2, n-1, n`
  are `0, 1, 0`, matching the residues `0, 1, 2` of the phase `1`), and
* `p j = true ↔ j % 3 = 2 ∧ j ≠ n` (the stored end bits at `n-3, n-2, n-1`
  are `1, 0, 0`, matching the phase `2`, and the corner bit of the column
  literal at `5 * ((n+1) % 12) + 3` is `false`).

Hence the whole statement is pure arithmetic of residues modulo `3` on the last
five positions `s ∈ {n-4, …, n}`.
-/

namespace Submission.Obl.row_boundary_res2

open Submission.Obl.row_state_second (Pat)

end Submission.Obl.row_boundary_res2

open Submission.Obl.row_state_second (Pat) in
theorem Submission.row_boundary_res2 : ∀ (n : ℕ), 10 ≤ n → n % 12 = 2 → ∀ (p q : Fin (n + 1) → Bool), (∀ j : Fin (n + 1), (p j = true ↔ (((j : ℕ) + 3 < (n) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true)) ∨ ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true))) → (∀ j : Fin (n + 1), (q j = true ↔ ((j : ℕ) + 3 < (n + 1) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) → ∀ s : Fin (n + 1), (s : ℕ) + 5 > n → q s = false → ((s : ℕ) = 0 ∨ (∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true)) → ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧ ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro n hn10 hn12 p q hp hq s hs hqs hstart
  -- the successor residue
  have hn12' : (n + 1) % 12 = 3 := by omega
  -- turn the raw hypotheses into the packaged `Pat` form
  have hpP : ∀ j : Fin (n + 1), p j = true ↔
      Pat 299637269399378450 n (j : ℕ) ∨
      ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) := by
    intro j
    simpa [Pat] using hp j
  have hqP : ∀ j : Fin (n + 1), q j = true ↔
      Pat 299637269399378450 (n + 1) (j : ℕ) := by
    intro j
    simpa [Pat] using hq j
  -- the stored tail data for the row literal at residues 2 and 3
  have hψ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 2 := by rw [hn12]; decide
  have h2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = true := by rw [hn12]; decide
  have h3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = false := by rw [hn12]; decide
  have h4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = false := by rw [hn12]; decide
  have hφ : (299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3 = 1 := by rw [hn12']; decide
  have h2' : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = false := by rw [hn12']; decide
  have h3' : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true := by rw [hn12']; decide
  have h4' : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = false := by rw [hn12']; decide
  have hd : Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = false := by
    rw [hn12']; decide
  -- `q` is purely `3`-periodic with phase `1` on the whole array
  have hqT : ∀ j : Fin (n + 1), (q j = true ↔ (j : ℕ) % 3 = 1) := by
    intro j
    rw [hqP j]
    unfold Pat
    rw [hφ, h2', h3', h4']
    simp
    omega
  -- `p` is `3`-periodic with phase `2` except at the final corner `j = n`
  have hpT : ∀ j : Fin (n + 1), (p j = true ↔ ((j : ℕ) % 3 = 2 ∧ (j : ℕ) ≠ n)) := by
    intro j
    rw [hpP j]
    unfold Pat
    rw [hψ, h2, h3, h4, hd]
    simp
    omega
  -- the possible positions of `s`
  have hsc : (s : ℕ) = n - 4 ∨ (s : ℕ) = n - 3 ∨ (s : ℕ) = n - 2 ∨
      (s : ℕ) = n - 1 ∨ (s : ℕ) = n := by
    have := s.isLt
    omega
  rcases hsc with h | h | h | h | h
  · -- s = n - 4 is a true entry of `q`
    exfalso
    have hqst : q s = true := by
      rw [hqT s]
      omega
    rw [hqst] at hqs
    exact Bool.noConfusion hqs
  · -- s = n - 3 : the run is `[n-3, n-2]` and the witness is `n-2`
    refine ⟨⟨n - 2, by omega⟩, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · -- `p (n-2)` is false
        rw [Bool.eq_false_iff]
        intro hpt
        have h := (hpT ⟨n - 2, by omega⟩).mp hpt
        have h1 : (n - 2) % 3 = 2 := h.1
        have h2 : (n - 2) ≠ n := h.2
        omega
      · -- `n-3 ≤ n-2`
        show (s : ℕ) ≤ n - 2
        omega
      · -- the run of `q` from `n-3` ends at `n-2`
        intro k hk1 hk2
        have hk1' : (s : ℕ) ≤ (k : ℕ) := hk1
        have hk2' : (k : ℕ) ≤ n - 2 := hk2
        rw [Bool.eq_false_iff]
        intro hkt
        have hres : (k : ℕ) % 3 = 1 := (hqT k).mp hkt
        omega
    · -- uniqueness
      intro j hj
      obtain ⟨hpj, hsj, hqj⟩ := hj
      have hjlt : (j : ℕ) < n + 1 := j.isLt
      have hjn3 : (j : ℕ) ≠ n - 3 := by
        intro hjeq
        have hpt : p j = true := by
          rw [hpT j]
          omega
        rw [hpt] at hpj
        exact Bool.noConfusion hpj
      have hjn1 : (j : ℕ) < n - 1 := by
        by_contra hcon
        have hqkt : q ⟨n - 1, by omega⟩ = true := by
          rw [hqT ⟨n - 1, by omega⟩]
          show (n - 1) % 3 = 1
          omega
        have hqkf : q ⟨n - 1, by omega⟩ = false := by
          apply hqj
          · show (s : ℕ) ≤ n - 1
            omega
          · show n - 1 ≤ (j : ℕ)
            omega
        rw [hqkt] at hqkf
        exact Bool.noConfusion hqkf
      have hjeq : (j : ℕ) = n - 2 := by omega
      exact Fin.ext hjeq
  · -- s = n - 2 is a zero entry but not a run start
    exfalso
    rcases hstart with h0 | ⟨s', hs'eq, hqs'⟩
    · omega
    · have hs' : (s' : ℕ) = n - 3 := by omega
      have hq' : (s' : ℕ) % 3 = 1 := (hqT s').mp hqs'
      omega
  · -- s = n - 1 is a true entry of `q`
    exfalso
    have hqst : q s = true := by
      rw [hqT s]
      omega
    rw [hqst] at hqs
    exact Bool.noConfusion hqs
  · -- s = n : the run is `[n, n]` and the witness is `n`
    refine ⟨⟨n, by omega⟩, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · -- `p n` is false
        rw [Bool.eq_false_iff]
        intro hpt
        have h := (hpT ⟨n, by omega⟩).mp hpt
        exact h.2 rfl
      · -- `n ≤ n`
        show (s : ℕ) ≤ n
        omega
      · -- the run of `q` from `n` is just `{n}`
        intro k hk1 hk2
        have hk1' : (s : ℕ) ≤ (k : ℕ) := hk1
        have hk2' : (k : ℕ) ≤ n := hk2
        rw [Bool.eq_false_iff]
        intro hkt
        have hres : (k : ℕ) % 3 = 1 := (hqT k).mp hkt
        omega
    · -- uniqueness
      intro j hj
      obtain ⟨-, hsj, -⟩ := hj
      have hjlt : (j : ℕ) < n + 1 := j.isLt
      have hjeq : (j : ℕ) = n := by omega
      exact Fin.ext hjeq
