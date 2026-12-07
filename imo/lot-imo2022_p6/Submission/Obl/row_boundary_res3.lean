import Mathlib
import ChallengeDeps
import Submission.Obl.row_pattern_pointwise
set_option linter.unusedVariables false

/-!
# `Submission.row_boundary_res3`

Boundary run case `n % 12 = 3`: for `n ≥ 10` with `n % 12 = 3`, if `p` is the
canonical row pattern of order `n` with the corner column bit at the last place and
`q` the canonical row pattern of order `n+1`, then every zero-run of `q` starting at a
position `s` with `s + 5 > n` contains exactly one false entry of `p`.

For `r = n % 12 = 3` the last six entries of `q` read

  `q(n-5..n) = 0 0 1 0 0 0`,

so the only zero-run start in the window `s ≥ n-4` is `s = n-2`.  The last five
entries of `p` read

  `p(n-4..n) = 0 0 1 0 1`,

and the unique `p`-false position inside the run `[n-2, n]` is `j = n-1`.
-/

namespace Submission.Obl.row_boundary_res3

open Submission.Obl.row_pattern_pointwise (R K phi tb Pat pat_lt pat_eq3 pat_eq2
  pat_eq1 pat_ge)

/-- In the periodic region of the row pattern of order `n + 1` (with `n % 12 = 3`)
the phase is `0`. -/
lemma q_periodic (n : ℕ) (h10 : 10 ≤ n) (hn : n % 12 = 3) :
    ∀ j : ℕ, j ≤ n - 3 → (Pat R (n + 1) j ↔ j % 3 = 0) := by
  intro j hj
  have hm : (n + 1) % 12 = 4 := by omega
  have hφ : phi R ((n + 1) % 12) = 0 := by
    rw [hm]
    unfold phi
    decide
  have e1 : ¬ (j + 3 = n + 1) := by omega
  have e2 : ¬ (j + 2 = n + 1) := by omega
  have e3 : ¬ (j + 1 = n + 1) := by omega
  have e4 : j + 3 < n + 1 := by omega
  unfold Pat
  rw [hφ]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h e1
    · exact absurd h e2
    · exact absurd h e3
  · intro h
    exact Or.inl ⟨e4, h⟩

/-- In the periodic region of the row pattern of order `n` (with `n % 12 = 3`)
the phase is `1`. -/
lemma p_periodic (n : ℕ) (h10 : 10 ≤ n) (hn : n % 12 = 3) :
    ∀ j : ℕ, j ≤ n - 4 → (Pat R n j ↔ j % 3 = 1) := by
  intro j hj
  have hφ : phi R (n % 12) = 1 := by
    rw [hn]
    unfold phi
    decide
  have e1 : ¬ (j + 3 = n) := by omega
  have e2 : ¬ (j + 2 = n) := by omega
  have e3 : ¬ (j + 1 = n) := by omega
  have e4 : j + 3 < n := by omega
  unfold Pat
  rw [hφ]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h e1
    · exact absurd h e2
    · exact absurd h e3
  · intro h
    exact Or.inl ⟨e4, h⟩

/-- The boundary argument for `n % 12 = 3`: the run start is `n - 2`, its zero-run is
`[n-2, n]`, and its unique `p`-false entry is `n - 1`. -/
lemma core (n : ℕ) (h10 : 10 ≤ n) (hn : n % 12 = 3)
    (p q : Fin (n + 1) → Bool)
    (hp : ∀ j : Fin (n + 1), (p j = true ↔ Pat R n (j : ℕ) ∨
      ((j : ℕ) = n ∧ tb K (5 * ((n + 1) % 12) + 3))))
    (hq : ∀ j : Fin (n + 1), (q j = true ↔ Pat R (n + 1) (j : ℕ)))
    (s : Fin (n + 1)) (hs : (s : ℕ) + 5 > n) (hqs : q s = false)
    (hstart : (s : ℕ) = 0 ∨
      ∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) :
    ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
      ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  have hQ := q_periodic n h10 hn
  have hP := p_periodic n h10 hn
  -- the interior of `q` is periodic with phase `0`
  have qT : ∀ j : Fin (n + 1), (j : ℕ) ≤ n - 3 → (q j = true ↔ (j : ℕ) % 3 = 0) :=
    fun j hj => (hq j).trans (hQ (j : ℕ) hj)
  -- the last three positions of `q`
  have q_at3 : ∀ j : Fin (n + 1), (j : ℕ) = n - 2 → q j = false := by
    intro j hj
    have hb : ¬ tb R (5 * ((n + 1) % 12) + 2) := by
      have hm : (n + 1) % 12 = 4 := by omega
      rw [hm]
      decide
    have hiff : (q j = true) ↔ tb R (5 * ((n + 1) % 12) + 2) :=
      (hq j).trans (pat_eq3 (X := R) (m := n + 1) (v := (j : ℕ)) (by omega))
    have hnot : ¬ (q j = true) := fun h => hb (hiff.mp h)
    simpa using hnot
  have q_at2 : ∀ j : Fin (n + 1), (j : ℕ) = n - 1 → q j = false := by
    intro j hj
    have hb : ¬ tb R (5 * ((n + 1) % 12) + 3) := by
      have hm : (n + 1) % 12 = 4 := by omega
      rw [hm]
      decide
    have hiff : (q j = true) ↔ tb R (5 * ((n + 1) % 12) + 3) :=
      (hq j).trans (pat_eq2 (X := R) (m := n + 1) (v := (j : ℕ)) (by omega))
    have hnot : ¬ (q j = true) := fun h => hb (hiff.mp h)
    simpa using hnot
  have q_at1 : ∀ j : Fin (n + 1), (j : ℕ) = n → q j = false := by
    intro j hj
    have hb : ¬ tb R (5 * ((n + 1) % 12) + 4) := by
      have hm : (n + 1) % 12 = 4 := by omega
      rw [hm]
      decide
    have hiff : (q j = true) ↔ tb R (5 * ((n + 1) % 12) + 4) :=
      (hq j).trans (pat_eq1 (X := R) (m := n + 1) (v := (j : ℕ)) (by omega))
    have hnot : ¬ (q j = true) := fun h => hb (hiff.mp h)
    simpa using hnot
  -- the last positions of `p`
  have p_at3 : ∀ j : Fin (n + 1), (j : ℕ) = n - 3 → p j = false := by
    intro j hj
    have hb : ¬ tb R (5 * (n % 12) + 2) := by
      rw [hn]
      decide
    have hiff : (p j = true) ↔ tb R (5 * (n % 12) + 2) := by
      rw [hp j]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact (pat_eq3 (X := R) (m := n) (v := (j : ℕ)) (by omega)).mp h
        · omega
      · intro h
        exact Or.inl ((pat_eq3 (X := R) (m := n) (v := (j : ℕ)) (by omega)).mpr h)
    have hnot : ¬ (p j = true) := fun h => hb (hiff.mp h)
    simpa using hnot
  have p_at2 : ∀ j : Fin (n + 1), (j : ℕ) = n - 2 → p j = true := by
    intro j hj
    have hb : tb R (5 * (n % 12) + 3) := by
      rw [hn]
      decide
    have hiff : (p j = true) ↔ tb R (5 * (n % 12) + 3) := by
      rw [hp j]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact (pat_eq2 (X := R) (m := n) (v := (j : ℕ)) (by omega)).mp h
        · omega
      · intro h
        exact Or.inl ((pat_eq2 (X := R) (m := n) (v := (j : ℕ)) (by omega)).mpr h)
    exact hiff.mpr hb
  have p_at1 : ∀ j : Fin (n + 1), (j : ℕ) = n - 1 → p j = false := by
    intro j hj
    have hb : ¬ tb R (5 * (n % 12) + 4) := by
      rw [hn]
      decide
    have hiff : (p j = true) ↔ tb R (5 * (n % 12) + 4) := by
      rw [hp j]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact (pat_eq1 (X := R) (m := n) (v := (j : ℕ)) (by omega)).mp h
        · omega
      · intro h
        exact Or.inl ((pat_eq1 (X := R) (m := n) (v := (j : ℕ)) (by omega)).mpr h)
    have hnot : ¬ (p j = true) := fun h => hb (hiff.mp h)
    simpa using hnot
  have p_at0 : ∀ j : Fin (n + 1), (j : ℕ) = n → p j = true := by
    intro j hj
    have hb : tb K (5 * ((n + 1) % 12) + 3) := by
      have hm : (n + 1) % 12 = 4 := by omega
      rw [hm]
      decide
    have hiff : (p j = true) ↔ tb K (5 * ((n + 1) % 12) + 3) := by
      rw [hp j]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact absurd h (pat_ge (X := R) (m := n) (v := (j : ℕ)) (by omega))
        · exact h
      · intro h
        exact Or.inr ⟨hj, h⟩
    exact hiff.mpr hb
  -- `s` lies in the last five positions and is not `0`
  have hsge : n - 4 ≤ (s : ℕ) := by have := s.isLt; omega
  have hs0 : (s : ℕ) ≠ 0 := by have := s.isLt; omega
  obtain ⟨s', hs'eq, hqs'⟩ := hstart.resolve_left hs0
  have hscases : (s : ℕ) = n - 4 ∨ (s : ℕ) = n - 3 ∨ (s : ℕ) = n - 2 ∨
      (s : ℕ) = n - 1 ∨ (s : ℕ) = n := by
    have := s.isLt
    omega
  -- the only possible run start is `s = n - 2`
  have hs2 : (s : ℕ) = n - 2 := by
    rcases hscases with h | h | h | h | h
    · -- `s = n - 4`: the preceding entry `n - 5` is a zero of `q`
      exfalso
      have hs'v : (s' : ℕ) = n - 5 := by omega
      have hle : (s' : ℕ) ≤ n - 3 := by omega
      have hres : (s' : ℕ) % 3 = 0 := (qT s' hle).mp hqs'
      omega
    · -- `s = n - 3` is a one of `q`
      exfalso
      have hqtrue : q s = true := (qT s (by omega)).mpr (by omega)
      rw [hqs] at hqtrue
      exact Bool.noConfusion hqtrue
    · exact h
    · -- `s = n - 1`: the preceding entry `n - 2` is a zero of `q`
      exfalso
      have hs'v : (s' : ℕ) = n - 2 := by omega
      have hqfalse : q s' = false := q_at3 s' hs'v
      rw [hqfalse] at hqs'
      exact Bool.noConfusion hqs'
    · -- `s = n`: the preceding entry `n - 1` is a zero of `q`
      exfalso
      have hs'v : (s' : ℕ) = n - 1 := by omega
      have hqfalse : q s' = false := q_at2 s' hs'v
      rw [hqfalse] at hqs'
      exact Bool.noConfusion hqs'
  refine ⟨⟨n - 1, by omega⟩, ⟨p_at1 ⟨n - 1, by omega⟩ rfl, ?_, ?_⟩, ?_⟩
  · show (s : ℕ) ≤ n - 1
    omega
  · -- the run starting at `n - 2` is `[n-2, n]`; its first two entries are zeros
    intro k hk1 hk2
    have hk2' : (k : ℕ) ≤ n - 1 := hk2
    have hkc : (k : ℕ) = n - 2 ∨ (k : ℕ) = n - 1 := by
      have := k.isLt
      omega
    rcases hkc with h | h
    · exact q_at3 k h
    · exact q_at2 k h
  · -- uniqueness
    intro j hj
    obtain ⟨hjp, hjs, _⟩ := hj
    have hjc : (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 ∨ (j : ℕ) = n := by
      have := j.isLt
      omega
    rcases hjc with h | h | h
    · exfalso
      have hpt : p j = true := p_at2 j h
      rw [hpt] at hjp
      exact Bool.noConfusion hjp
    · exact Fin.ext h
    · exfalso
      have hpt : p j = true := p_at0 j h
      rw [hpt] at hjp
      exact Bool.noConfusion hjp

end Submission.Obl.row_boundary_res3

open Submission.Obl.row_pattern_pointwise in
theorem Submission.row_boundary_res3 : ∀ (n : ℕ), 10 ≤ n → n % 12 = 3 → ∀ (p q : Fin (n + 1) → Bool), (∀ j : Fin (n + 1), (p j = true ↔ (((j : ℕ) + 3 < (n) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true)) ∨ ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true))) → (∀ j : Fin (n + 1), (q j = true ↔ ((j : ℕ) + 3 < (n + 1) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) → ∀ s : Fin (n + 1), (s : ℕ) + 5 > n → q s = false → ((s : ℕ) = 0 ∨ (∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true)) → ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧ ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro n h10 hn p q hp hq s hs hqs hstart
  have hpP : ∀ j : Fin (n + 1), (p j = true ↔ Pat 299637269399378450 n (j : ℕ) ∨
      ((j : ℕ) = n ∧ tb 216525349815715412 (5 * ((n + 1) % 12) + 3))) := by
    intro j
    exact hp j
  have hqP : ∀ j : Fin (n + 1), (q j = true ↔ Pat 299637269399378450 (n + 1) (j : ℕ)) := by
    intro j
    exact hq j
  exact Submission.Obl.row_boundary_res3.core n h10 hn p q hpP hqP s hs hqs hstart
