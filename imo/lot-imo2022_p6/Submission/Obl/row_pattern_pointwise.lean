import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.row_pattern_pointwise`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.row_pattern_pointwise`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/row_pattern_pointwise/`
belong to this obligation.
-/

namespace Submission.Obl.row_pattern_pointwise

/-- The row literal of the construction. -/
def R : ℕ := 299637269399378450

/-- The column literal of the construction. -/
def K : ℕ := 216525349815715412

/-- The two-bit phase stored at residue `r`. -/
def phi (X r : ℕ) : ℕ := (X >>> (5 * r)) &&& 3

/-- The `i`-th bit of `X`, as a proposition. -/
abbrev tb (X i : ℕ) : Prop := Nat.testBit X i = true

/-- The canonical row pattern formula: period-3 prefix with phase `phi X (m % 12)`,
followed by the three stored end bits at `m-3, m-2, m-1`. -/
def Pat (X m v : ℕ) : Prop :=
  (v + 3 < m ∧ v % 3 = phi X (m % 12)) ∨
  (v + 3 = m ∧ tb X (5 * (m % 12) + 2)) ∨
  (v + 2 = m ∧ tb X (5 * (m % 12) + 3)) ∨
  (v + 1 = m ∧ tb X (5 * (m % 12) + 4))

/-- In the periodic region `Pat` is the phase condition. -/
lemma pat_lt {X m v : ℕ} (h : v + 3 < m) : Pat X m v ↔ v % 3 = phi X (m % 12) := by
  unfold Pat
  constructor
  · rintro (⟨h', h''⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩)
    · exact h''
    · omega
    · omega
    · omega
  · rintro h'
    exact Or.inl ⟨h, h'⟩

/-- At offset `m-3` the pattern is the first stored bit. -/
lemma pat_eq3 {X m v : ℕ} (h : v + 3 = m) : Pat X m v ↔ tb X (5 * (m % 12) + 2) := by
  unfold Pat
  constructor
  · rintro (⟨h', _⟩ | ⟨h', h''⟩ | ⟨h', _⟩ | ⟨h', _⟩)
    · omega
    · exact h''
    · omega
    · omega
  · rintro h'
    exact Or.inr (Or.inl ⟨h, h'⟩)

/-- At offset `m-2` the pattern is the second stored bit. -/
lemma pat_eq2 {X m v : ℕ} (h : v + 2 = m) : Pat X m v ↔ tb X (5 * (m % 12) + 3) := by
  unfold Pat
  constructor
  · rintro (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', h''⟩ | ⟨h', _⟩)
    · omega
    · omega
    · exact h''
    · omega
  · rintro h'
    exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))

/-- At offset `m-1` the pattern is the third stored bit. -/
lemma pat_eq1 {X m v : ℕ} (h : v + 1 = m) : Pat X m v ↔ tb X (5 * (m % 12) + 4) := by
  unfold Pat
  constructor
  · rintro (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', h''⟩)
    · omega
    · omega
    · omega
    · exact h''
  · rintro h'
    exact Or.inr (Or.inr (Or.inr ⟨h, h'⟩))

/-- At offset `m` and beyond the pattern is false. -/
lemma pat_ge {X m v : ℕ} (h : m ≤ v) : ¬ Pat X m v := by
  unfold Pat
  rintro (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) <;> omega

/-- Consecutive naturals have different residues mod 3. -/
lemma mod3_succ_ne (a : ℕ) : (a + 1) % 3 ≠ a % 3 := by omega

/-- The residue mod 3 is determined by the residue mod 12. -/
lemma mod3_eq_of_mod12 {n r : ℕ} (h : n % 12 = r) : n % 3 = r % 3 := by
  have h1 : n % 12 % 3 = n % 3 := Nat.mod_mod_of_dvd n (by norm_num : 3 ∣ 12)
  rw [h] at h1
  exact h1.symm

/-- The residue mod 12 of the successor. -/
lemma succ_mod12_eq {n c : ℕ} (h : n % 12 = c) : (n + 1) % 12 = (c + 1) % 12 := by
  rw [Nat.add_mod, h]

/-- The finite table of the six residue classes: all eight numeric facts used below.
Here `r = n % 12` and `r' = (n+1) % 12`. -/
def checks (r r' : ℕ) : Prop :=
  phi R r ≠ phi R r' ∧
  ¬ (r % 3 = phi R r' ∧ tb R (5 * r' + 2)) ∧
  ¬ (tb R (5 * r' + 2) ∧ tb R (5 * r' + 3)) ∧
  ¬ (tb R (5 * r' + 3) ∧ tb R (5 * r' + 4)) ∧
  ¬ (r % 3 = phi R r' ∧ tb R (5 * r + 2)) ∧
  ¬ (tb R (5 * r' + 2) ∧ tb R (5 * r + 3)) ∧
  ¬ (tb R (5 * r' + 3) ∧ tb R (5 * r + 4)) ∧
  ¬ (tb R (5 * r' + 4) ∧ tb K (5 * r' + 3))

/-- The main pointwise argument, with the residue data supplied as hypotheses. -/
lemma core (n : ℕ) (hn : 10 ≤ n) (r r' : ℕ)
    (hr : n % 12 = r) (hr' : (n + 1) % 12 = r')
    (hc : checks r r')
    (p q : Fin (n + 1) → Bool)
    (hp : ∀ j : Fin (n + 1), p j = true ↔
      Pat R n (j : ℕ) ∨ ((j : ℕ) = n ∧ tb K (5 * ((n + 1) % 12) + 3)))
    (hq : ∀ j : Fin (n + 1), q j = true ↔ Pat R (n + 1) (j : ℕ)) :
    (∀ i j : Fin (n + 1), (i : ℕ) + 1 = (j : ℕ) → ¬ (q i = true ∧ q j = true)) ∧
      (∀ i : Fin (n + 1), q i = true → p i = false) := by
  obtain ⟨hphi, hA, hB, hC, hD, hE, hF, hG⟩ := hc
  constructor
  · -- E1: no two consecutive true entries of `q`
    intro i j hij hcon
    obtain ⟨hi, hj⟩ := hcon
    have hqi : Pat R (n + 1) (i : ℕ) := (hq i).mp hi
    have hqj : Pat R (n + 1) (j : ℕ) := (hq j).mp hj
    have hjlt : (j : ℕ) ≤ n := by have := j.isLt; omega
    by_cases hlt : (j : ℕ) + 3 < n + 1
    · -- both positions in the periodic region: phases differ from each other
      rw [pat_lt hlt] at hqj
      rw [pat_lt (show (i : ℕ) + 3 < n + 1 by omega)] at hqi
      rw [hr'] at hqi hqj
      have hne : (i : ℕ) % 3 ≠ (j : ℕ) % 3 := by
        rw [← hij]
        exact fun h => mod3_succ_ne (i : ℕ) h.symm
      exact hne (hqi.trans hqj.symm)
    · -- `j` is one of the last three positions
      have hge : n + 1 ≤ (j : ℕ) + 3 := by omega
      have hjc : (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 ∨ (j : ℕ) = n := by omega
      rcases hjc with hj' | hj' | hj'
      · have hqa : (i : ℕ) % 3 = phi R ((n + 1) % 12) :=
          (pat_lt (X := R) (m := n + 1) (v := (i : ℕ)) (by omega)).mp hqi
        rw [hr'] at hqa
        have hqb : tb R (5 * ((n + 1) % 12) + 2) :=
          (pat_eq3 (X := R) (m := n + 1) (v := (j : ℕ)) (by omega)).mp hqj
        rw [hr'] at hqb
        have himod : (i : ℕ) % 3 = r % 3 := by
          have h1 : (i : ℕ) % 3 = n % 3 := by omega
          exact h1.trans (mod3_eq_of_mod12 hr)
        exact hA ⟨himod.symm.trans hqa, hqb⟩
      · have hqa : tb R (5 * ((n + 1) % 12) + 2) :=
          (pat_eq3 (X := R) (m := n + 1) (v := (i : ℕ)) (by omega)).mp hqi
        rw [hr'] at hqa
        have hqb : tb R (5 * ((n + 1) % 12) + 3) :=
          (pat_eq2 (X := R) (m := n + 1) (v := (j : ℕ)) (by omega)).mp hqj
        rw [hr'] at hqb
        exact hB ⟨hqa, hqb⟩
      · have hqa : tb R (5 * ((n + 1) % 12) + 3) :=
          (pat_eq2 (X := R) (m := n + 1) (v := (i : ℕ)) (by omega)).mp hqi
        rw [hr'] at hqa
        have hqb : tb R (5 * ((n + 1) % 12) + 4) :=
          (pat_eq1 (X := R) (m := n + 1) (v := (j : ℕ)) (by omega)).mp hqj
        rw [hr'] at hqb
        exact hC ⟨hqa, hqb⟩
  · -- E2: a true entry of `q` is a false entry of `p`
    intro i hi
    have hqi : Pat R (n + 1) (i : ℕ) := (hq i).mp hi
    have hilt : (i : ℕ) ≤ n := by have := i.isLt; omega
    have hnot : ¬ (p i = true) := by
      intro hpt
      rcases (hp i).mp hpt with hpat | ⟨hin, hcorner⟩
      · by_cases hlt : (i : ℕ) + 3 < n
        · -- `p` and `q` are both periodic, with different phases
          rw [pat_lt hlt, hr] at hpat
          have hqa : (i : ℕ) % 3 = phi R r' := by
            have h := (pat_lt (X := R) (m := n + 1) (v := (i : ℕ)) (by omega)).mp hqi
            rwa [hr'] at h
          exact hphi (hpat.symm.trans hqa)
        · by_cases heq : (i : ℕ) + 3 = n
          · have hp2 : tb R (5 * r + 2) := by
              have h := (pat_eq3 (X := R) (m := n) (v := (i : ℕ)) heq).mp hpat
              rwa [hr] at h
            have hq2 : (i : ℕ) % 3 = phi R r' := by
              have h := (pat_lt (X := R) (m := n + 1) (v := (i : ℕ)) (by omega)).mp hqi
              rwa [hr'] at h
            have himod : (i : ℕ) % 3 = r % 3 := by
              have h1 : (i : ℕ) % 3 = n % 3 := by omega
              exact h1.trans (mod3_eq_of_mod12 hr)
            exact hD ⟨himod.symm.trans hq2, hp2⟩
          · -- `i` is one of the last three positions
            have hgt : n < (i : ℕ) + 3 := by omega
            have hic : (i : ℕ) = n - 2 ∨ (i : ℕ) = n - 1 ∨ (i : ℕ) = n := by omega
            rcases hic with hi' | hi' | hi'
            · have hp2 : tb R (5 * r + 3) := by
                have h := (pat_eq2 (X := R) (m := n) (v := (i : ℕ)) (by omega)).mp hpat
                rwa [hr] at h
              have hq2 : tb R (5 * r' + 2) := by
                have h := (pat_eq3 (X := R) (m := n + 1) (v := (i : ℕ)) (by omega)).mp hqi
                rwa [hr'] at h
              exact hE ⟨hq2, hp2⟩
            · have hp2 : tb R (5 * r + 4) := by
                have h := (pat_eq1 (X := R) (m := n) (v := (i : ℕ)) (by omega)).mp hpat
                rwa [hr] at h
              have hq2 : tb R (5 * r' + 3) := by
                have h := (pat_eq2 (X := R) (m := n + 1) (v := (i : ℕ)) (by omega)).mp hqi
                rwa [hr'] at h
              exact hF ⟨hq2, hp2⟩
            · exact (pat_ge (X := R) (m := n) (v := (i : ℕ)) (by omega)) hpat
      · -- the corner: `i = n`, where `q` reads the last stored bit and `p` the column bit
        have hq2 : tb R (5 * r' + 4) := by
          have h := (pat_eq1 (X := R) (m := n + 1) (v := (i : ℕ)) (by omega)).mp hqi
          rwa [hr'] at h
        have hc2 : tb K (5 * r' + 3) := by
          rwa [hr'] at hcorner
        exact hG ⟨hq2, hc2⟩
    by_cases hpi : p i = true
    · exact absurd hpi hnot
    · simpa using hpi

end Submission.Obl.row_pattern_pointwise

open Submission.Obl.row_pattern_pointwise in
theorem Submission.row_pattern_pointwise : ∀ (n : ℕ), 10 ≤ n → (n % 12 ≤ 3 ∨ n % 12 = 10 ∨ n % 12 = 11) → ∀ (p q : Fin (n + 1) → Bool), (∀ j : Fin (n + 1), (p j = true ↔ (((j : ℕ) + 3 < (n) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true)) ∨ ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true))) → (∀ j : Fin (n + 1), (q j = true ↔ ((j : ℕ) + 3 < (n + 1) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) → (∀ i j : Fin (n + 1), (i : ℕ) + 1 = (j : ℕ) → ¬ (q i = true ∧ q j = true)) ∧ (∀ i : Fin (n + 1), q i = true → p i = false) := by
  intro n hn hres p q hp hq
  have h12 : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hcases : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 10 ∨
      n % 12 = 11 := by omega
  have hp' : ∀ j : Fin (n + 1), p j = true ↔
      Pat R n (j : ℕ) ∨ ((j : ℕ) = n ∧ tb K (5 * ((n + 1) % 12) + 3)) := by
    intro j; exact hp j
  have hq' : ∀ j : Fin (n + 1), q j = true ↔ Pat R (n + 1) (j : ℕ) := by
    intro j; exact hq j
  rcases hcases with h | h | h | h | h | h
  · refine core n hn 0 1 h (succ_mod12_eq h) ?_ p q hp' hq'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · refine core n hn 1 2 h (succ_mod12_eq h) ?_ p q hp' hq'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · refine core n hn 2 3 h (succ_mod12_eq h) ?_ p q hp' hq'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · refine core n hn 3 4 h (succ_mod12_eq h) ?_ p q hp' hq'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · refine core n hn 10 11 h (succ_mod12_eq h) ?_ p q hp' hq'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · refine core n hn 11 0 h (succ_mod12_eq h) ?_ p q hp' hq'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
