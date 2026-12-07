import Mathlib
import ChallengeDeps
import Submission.Obl.row_state_second
set_option linter.unusedVariables false

/-!
# `Submission.row_pattern_run_interior`

Every zero run of `q` (the canonical row pattern of order `n+1`) that starts at
least five places before the end contains exactly one position where `p` (the
row pattern of order `n`, with the column-pattern correction in the last
column) is false.

The row pattern of order `m` is `3`-periodic in the interior with phase
`phi m = (299637269399378450 >>> (5 * (m % 12))) &&& 3`: for `j + 3 < m` it is
true exactly at the residues `j % 3 = phi m`.  Since `s + 5 ≤ n`, the run
starting at `s` ends at `s + 1` at the latest, hence lies in the interior of
both patterns, and the argument is the arithmetic of `j % 3` with the two
phases `phi n` and `phi (n+1)`, which are distinct.  The only finite input is
the table of the six allowed residues `n % 12 ∈ {0,1,2,3,10,11}`.
-/

namespace Submission.Obl.row_pattern_run_interior

open Submission.Obl.row_state_second (Pat pair_lemma)

/-- `(x + 1) % 3` is different from `x % 3`. -/
lemma mod3_succ_ne (x : ℕ) : (x + 1) % 3 ≠ x % 3 := by omega

/-- `(x + 2) % 3` is different from `x % 3`. -/
lemma mod3_succ2_ne (x : ℕ) : (x + 2) % 3 ≠ x % 3 := by omega

/-- Adding `3` does not change the residue modulo `3`. -/
lemma mod3_add3 (x : ℕ) : (x + 3) % 3 = x % 3 := by omega

/-- In the interior (`j ≤ n - 3`) the pattern of order `n + 1` is purely
`3`-periodic with phase `c`. -/
lemma hQ_of_phase (n c : ℕ) (h4 : 4 ≤ n)
    (hc : (299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3 = c) :
    ∀ j : ℕ, j ≤ n - 3 → (Pat 299637269399378450 (n + 1) j ↔ j % 3 = c) := by
  intro j hj
  have e1 : ¬ (j + 3 = n + 1) := by omega
  have e2 : ¬ (j + 2 = n + 1) := by omega
  have e3 : ¬ (j + 1 = n + 1) := by omega
  have e4 : j + 3 < n + 1 := by omega
  unfold Pat
  rw [hc]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h e1
    · exact absurd h e2
    · exact absurd h e3
  · intro h
    exact Or.inl ⟨e4, h⟩

/-- In the interior (`j ≤ n - 4`) the pattern of order `n` is purely
`3`-periodic with phase `c`. -/
lemma hP_of_phase (n c : ℕ) (h4 : 4 ≤ n)
    (hc : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = c) :
    ∀ j : ℕ, j ≤ n - 4 → (Pat 299637269399378450 n j ↔ j % 3 = c) := by
  intro j hj
  have e1 : ¬ (j + 3 = n) := by omega
  have e2 : ¬ (j + 2 = n) := by omega
  have e3 : ¬ (j + 1 = n) := by omega
  have e4 : j + 3 < n := by omega
  unfold Pat
  rw [hc]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h e1
    · exact absurd h e2
    · exact absurd h e3
  · intro h
    exact Or.inl ⟨e4, h⟩

/-- The core argument, for arbitrary distinct phases `φ` (order `n`) and `φ'`
(order `n+1`) in `{0,1,2}`, with the extra finite fact needed at the initial
run: `φ' = 1` forces `φ = 2`. -/
lemma core (n : ℕ) (h10 : 10 ≤ n) (φ φ' : ℕ)
    (hφ : φ < 3) (hφ' : φ' < 3) (hφne : φ ≠ φ') (hφ1 : φ' = 1 → φ = 2)
    (p q : Fin (n + 1) → Bool)
    (hp : ∀ j : Fin (n + 1), (p j = true ↔ Pat 299637269399378450 n (j : ℕ) ∨
      ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true)))
    (hq : ∀ j : Fin (n + 1), (q j = true ↔ Pat 299637269399378450 (n + 1) (j : ℕ)))
    (hQ : ∀ j : ℕ, j ≤ n - 3 → (Pat 299637269399378450 (n + 1) j ↔ j % 3 = φ'))
    (hP : ∀ j : ℕ, j ≤ n - 4 → (Pat 299637269399378450 n j ↔ j % 3 = φ))
    (s : Fin (n + 1)) (hs : (s : ℕ) + 5 ≤ n) (hqs : q s = false)
    (hstart : (s : ℕ) = 0 ∨ ∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) :
    ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
      ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  have qT : ∀ j : Fin (n + 1), (j : ℕ) ≤ n - 3 → (q j = true ↔ (j : ℕ) % 3 = φ') :=
    fun j hj => (hq j).trans (hQ (j : ℕ) hj)
  have pT : ∀ j : Fin (n + 1), (j : ℕ) ≤ n - 4 → (p j = true ↔ (j : ℕ) % 3 = φ) := by
    intro j hj
    rw [hp j]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact (hP (j : ℕ) hj).mp h
      · omega
    · intro h
      exact Or.inl ((hP (j : ℕ) hj).mpr h)
  have qF : ∀ j : Fin (n + 1), (j : ℕ) ≤ n - 3 → (q j = false ↔ (j : ℕ) % 3 ≠ φ') := by
    intro j hj
    simp only [Bool.eq_false_iff, ne_eq, qT j hj]
  have pF : ∀ j : Fin (n + 1), (j : ℕ) ≤ n - 4 → (p j = false ↔ (j : ℕ) % 3 ≠ φ) := by
    intro j hj
    simp only [Bool.eq_false_iff, ne_eq, pT j hj]
  suffices h : ∃ ee : ℕ, ee ≤ (s : ℕ) + 1 ∧
      (∃! j : ℕ, (s : ℕ) ≤ j ∧ j ≤ ee ∧ j % 3 ≠ φ) ∧
      (∀ k : ℕ, (s : ℕ) ≤ k → k ≤ ee → k % 3 ≠ φ') ∧
      (∀ j : Fin (n + 1), (s : ℕ) ≤ (j : ℕ) →
        (∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false) →
        (j : ℕ) ≤ ee) by
    obtain ⟨ee, hee, ⟨j0, ⟨hj0a, hj0b, hj0c⟩, hu⟩, hzS, hbound⟩ := h
    have hj0n4 : j0 ≤ n - 4 := by omega
    refine ⟨⟨j0, by omega⟩, ⟨?_, hj0a, ?_⟩, ?_⟩
    · exact (pF ⟨j0, by omega⟩ hj0n4).mpr hj0c
    · intro k hk1 hk2
      have h1 : (k : ℕ) ≤ j0 := by simpa using hk2
      have hk3 : (k : ℕ) ≤ n - 3 := by omega
      exact (qF k hk3).mpr (hzS (k : ℕ) hk1 (by omega))
    · intro j hj
      obtain ⟨hjf, hja, hjb⟩ := hj
      have hjn4 : (j : ℕ) ≤ n - 4 := by
        have := hbound j hja hjb
        omega
      have hres : (j : ℕ) % 3 ≠ φ := (pF j hjn4).mp hjf
      exact Fin.ext (hu (j : ℕ) ⟨hja, hbound j hja hjb, hres⟩)
  by_cases h0 : (s : ℕ) = 0
  · -- the initial run at `s = 0`
    rw [h0]
    have hφ'0 : φ' ≠ 0 := by
      have h := (qF s (by omega)).mp hqs
      rw [h0] at h
      omega
    have hφ'12 : φ' = 1 ∨ φ' = 2 := by omega
    rcases hφ'12 with h1 | h2
    · -- `φ' = 1`: the run is `{0}`
      subst h1
      have hφ2 : φ = 2 := hφ1 rfl
      refine ⟨0, by omega, ?_, ?_, ?_⟩
      · refine ⟨0, ⟨by omega, by omega, ?_⟩, ?_⟩
        · rw [hφ2]
          decide
        · intro y hy
          omega
      · intro k hk1 hk2
        have hk : k = 0 := by omega
        subst hk
        decide
      · intro j hj1 hj2
        have hjle : (j : ℕ) ≤ 0 := by
          by_contra hcon
          have h1le : (1 : ℕ) ≤ n - 3 := by omega
          have hq1 : q ⟨1, by omega⟩ = true := by
            refine (qT ⟨1, by omega⟩ h1le).mpr ?_
            show (1 : ℕ) % 3 = 1
            decide
          have hq1f : q ⟨1, by omega⟩ = false := by
            refine hj2 ⟨1, by omega⟩ ?_ ?_
            · show (0 : ℕ) ≤ 1
              omega
            · show (1 : ℕ) ≤ (j : ℕ)
              omega
          rw [hq1] at hq1f
          exact Bool.noConfusion hq1f
        omega
    · -- `φ' = 2`: the run is `{0,1}`
      subst h2
      refine ⟨1, by omega, ?_, ?_, ?_⟩
      · have hz : ∀ j : ℕ, 0 ≤ j → j ≤ 1 → j % 3 ≠ 2 := by
          intro j hj1 hj2 hc
          interval_cases j <;> norm_num at hc
        exact pair_lemma 2 φ (by norm_num) hφ (fun h => hφne h.symm) 0 1 rfl hz
      · intro k hk1 hk2
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl <;> decide
      · intro j hj1 hj2
        by_contra hcon
        have h2le : (2 : ℕ) ≤ n - 3 := by omega
        have hq2 : q ⟨2, by omega⟩ = true := by
          refine (qT ⟨2, by omega⟩ h2le).mpr ?_
          show (2 : ℕ) % 3 = 2
          decide
        have hq2f : q ⟨2, by omega⟩ = false := by
          refine hj2 ⟨2, by omega⟩ ?_ ?_
          · show (0 : ℕ) ≤ 2
            omega
          · show (2 : ℕ) ≤ (j : ℕ)
            omega
        rw [hq2] at hq2f
        exact Bool.noConfusion hq2f
  · -- a run starting inside the array: `s ≥ 1`
    rcases hstart with hzero | ⟨s', hs'eq, hqs'⟩
    · exact absurd hzero h0
    · have hs'le : (s' : ℕ) ≤ n - 3 := by omega
      have hs'res : (s' : ℕ) % 3 = φ' := (qT s' hs'le).mp hqs'
      have hSmod : (s : ℕ) % 3 ≠ φ' := by
        rw [← hs'eq]
        simpa [hs'res] using mod3_succ_ne (s' : ℕ)
      have hS1mod : ((s : ℕ) + 1) % 3 ≠ φ' := by
        have e : (s : ℕ) + 1 = (s' : ℕ) + 2 := by omega
        rw [e]
        simpa [hs'res] using mod3_succ2_ne (s' : ℕ)
      refine ⟨(s : ℕ) + 1, by omega, ?_, ?_, ?_⟩
      · exact pair_lemma φ' φ hφ' hφ (fun h => hφne h.symm) (s : ℕ) ((s : ℕ) + 1) rfl
          (by
            intro k hk1 hk2
            have hk : k = (s : ℕ) ∨ k = (s : ℕ) + 1 := by omega
            rcases hk with rfl | rfl
            · exact hSmod
            · exact hS1mod)
      · intro k hk1 hk2
        have hk : k = (s : ℕ) ∨ k = (s : ℕ) + 1 := by omega
        rcases hk with rfl | rfl
        · exact hSmod
        · exact hS1mod
      · intro j hj1 hj2
        by_contra hcon
        have hge : (s : ℕ) + 2 ≤ (j : ℕ) := by omega
        have ht3 : (s : ℕ) + 2 ≤ n - 3 := by omega
        have htres : ((s : ℕ) + 2) % 3 = φ' := by
          have e : (s : ℕ) + 2 = (s' : ℕ) + 3 := by omega
          rw [e, mod3_add3, hs'res]
        have hqt : q ⟨(s : ℕ) + 2, by omega⟩ = true := by
          refine (qT ⟨(s : ℕ) + 2, by omega⟩ ht3).mpr ?_
          show ((s : ℕ) + 2) % 3 = φ'
          exact htres
        have hqf : q ⟨(s : ℕ) + 2, by omega⟩ = false := by
          refine hj2 ⟨(s : ℕ) + 2, by omega⟩ ?_ ?_
          · show (s : ℕ) ≤ (s : ℕ) + 2
            omega
          · show (s : ℕ) + 2 ≤ (j : ℕ)
            omega
        rw [hqt] at hqf
        exact Bool.noConfusion hqf

/-- Assemble the core lemma from the evaluations of the two phases. -/
lemma case_apply (n : ℕ) (h10 : 10 ≤ n) (φ φ' : ℕ)
    (hφ : φ < 3) (hφ' : φ' < 3) (hφne : φ ≠ φ') (hφ1 : φ' = 1 → φ = 2)
    (hpφ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = φ)
    (hqφ : (299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3 = φ')
    (p q : Fin (n + 1) → Bool)
    (hp : ∀ j : Fin (n + 1), (p j = true ↔ Pat 299637269399378450 n (j : ℕ) ∨
      ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true)))
    (hq : ∀ j : Fin (n + 1), (q j = true ↔ Pat 299637269399378450 (n + 1) (j : ℕ)))
    (s : Fin (n + 1)) (hs : (s : ℕ) + 5 ≤ n) (hqs : q s = false)
    (hstart : (s : ℕ) = 0 ∨ ∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) :
    ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
      ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false :=
  core n h10 φ φ' hφ hφ' hφne hφ1 p q hp hq
    (hQ_of_phase n φ' (by omega) hqφ) (hP_of_phase n φ (by omega) hpφ) s hs hqs hstart

end Submission.Obl.row_pattern_run_interior

theorem Submission.row_pattern_run_interior : ∀ (n : ℕ), 10 ≤ n → (n % 12 ≤ 3 ∨ n % 12 = 10 ∨ n % 12 = 11) → ∀ (p q : Fin (n + 1) → Bool), (∀ j : Fin (n + 1), (p j = true ↔ (((j : ℕ) + 3 < (n) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true)) ∨ ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true))) → (∀ j : Fin (n + 1), (q j = true ↔ ((j : ℕ) + 3 < (n + 1) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) → ∀ s : Fin (n + 1), (s : ℕ) + 5 ≤ n → q s = false → ((s : ℕ) = 0 ∨ (∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true)) → ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧ ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro n h10 hres p q hp hq s hs hqs hstart
  have hpP : ∀ j : Fin (n + 1), (p j = true ↔
      Submission.Obl.row_state_second.Pat 299637269399378450 n (j : ℕ) ∨
      ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true)) := by
    intro j
    have h := hp j
    simp only [Submission.Obl.row_state_second.Pat] at h ⊢
    exact h
  have hqP : ∀ j : Fin (n + 1), (q j = true ↔
      Submission.Obl.row_state_second.Pat 299637269399378450 (n + 1) (j : ℕ)) := by
    intro j
    have h := hq j
    simp only [Submission.Obl.row_state_second.Pat] at h ⊢
    exact h
  have hcases : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨
      n % 12 = 10 ∨ n % 12 = 11 := by
    have hlt : n % 12 < 12 := Nat.mod_lt n (by norm_num)
    omega
  rcases hcases with h | h | h | h | h | h
  · have hm : (n + 1) % 12 = 1 := by omega
    have hφ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 2 := by rw [h]; decide
    have hφ' : (299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3 = 0 := by rw [hm]; decide
    exact Submission.Obl.row_pattern_run_interior.case_apply n h10 2 0
      (by decide) (by decide) (by decide) (by decide) hφ hφ' p q hpP hqP s hs hqs hstart
  · have hm : (n + 1) % 12 = 2 := by omega
    have hφ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 0 := by rw [h]; decide
    have hφ' : (299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3 = 2 := by rw [hm]; decide
    exact Submission.Obl.row_pattern_run_interior.case_apply n h10 0 2
      (by decide) (by decide) (by decide) (by decide) hφ hφ' p q hpP hqP s hs hqs hstart
  · have hm : (n + 1) % 12 = 3 := by omega
    have hφ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 2 := by rw [h]; decide
    have hφ' : (299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3 = 1 := by rw [hm]; decide
    exact Submission.Obl.row_pattern_run_interior.case_apply n h10 2 1
      (by decide) (by decide) (by decide) (by decide) hφ hφ' p q hpP hqP s hs hqs hstart
  · have hm : (n + 1) % 12 = 4 := by omega
    have hφ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 1 := by rw [h]; decide
    have hφ' : (299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3 = 0 := by rw [hm]; decide
    exact Submission.Obl.row_pattern_run_interior.case_apply n h10 1 0
      (by decide) (by decide) (by decide) (by decide) hφ hφ' p q hpP hqP s hs hqs hstart
  · have hm : (n + 1) % 12 = 11 := by omega
    have hφ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 2 := by rw [h]; decide
    have hφ' : (299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3 = 0 := by rw [hm]; decide
    exact Submission.Obl.row_pattern_run_interior.case_apply n h10 2 0
      (by decide) (by decide) (by decide) (by decide) hφ hφ' p q hpP hqP s hs hqs hstart
  · have hm : (n + 1) % 12 = 0 := by omega
    have hφ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 0 := by rw [h]; decide
    have hφ' : (299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3 = 2 := by rw [hm]; decide
    exact Submission.Obl.row_pattern_run_interior.case_apply n h10 0 2
      (by decide) (by decide) (by decide) (by decide) hφ hφ' p q hpP hqP s hs hqs hstart
