import Mathlib
import ChallengeDeps
import Submission.Obl.row_pattern_pointwise
set_option linter.unusedVariables false

/-!
# `Submission.row_boundary_res1`

Boundary run case `n % 12 = 1`.
-/

namespace Submission.Obl.row_boundary_res1

open Submission.Obl.row_pattern_pointwise

/-- In the interior of the order `n+1` pattern the phase is `2` when `n % 12 = 1`. -/
lemma pat_succ_of_lt (n : ℕ) (hr : n % 12 = 1) {j : ℕ} (hj : j + 3 < n + 1) :
    (Pat R (n + 1) j ↔ j % 3 = 2) := by
  rw [pat_lt hj]
  have h12 : (n + 1) % 12 = 2 := by
    rw [succ_mod12_eq hr]
  rw [h12]
  have hphi : phi R 2 = 2 := by decide
  rw [hphi]

/-- In the interior of the order `n` pattern the phase is `0` when `n % 12 = 1`. -/
lemma pat_of_lt (n : ℕ) (hr : n % 12 = 1) {j : ℕ} (hj : j + 3 < n) :
    (Pat R n j ↔ j % 3 = 0) := by
  rw [pat_lt hj, hr]
  have hphi : phi R 1 = 0 := by decide
  rw [hphi]

lemma not_pat_n_sub3 (n : ℕ) (hn : 10 ≤ n) (hr : n % 12 = 1) : ¬ Pat R n (n - 3) := by
  intro h
  have h2 := (pat_eq3 (X := R) (m := n) (v := n - 3) (by omega)).mp h
  rw [hr] at h2
  exact (by decide : ¬ tb R (5 * 1 + 2)) h2

lemma not_pat_n_sub2 (n : ℕ) (hn : 10 ≤ n) (hr : n % 12 = 1) : ¬ Pat R n (n - 2) := by
  intro h
  have h2 := (pat_eq2 (X := R) (m := n) (v := n - 2) (by omega)).mp h
  rw [hr] at h2
  exact (by decide : ¬ tb R (5 * 1 + 3)) h2

lemma pat_n_sub1 (n : ℕ) (hn : 10 ≤ n) (hr : n % 12 = 1) : Pat R n (n - 1) := by
  refine (pat_eq1 (X := R) (m := n) (v := n - 1) (by omega)).mpr ?_
  rw [hr]
  decide

lemma not_pat_n (n : ℕ) (hn : 10 ≤ n) : ¬ Pat R n n :=
  pat_ge (X := R) (m := n) (v := n) le_rfl

lemma pat_succ_n_sub2 (n : ℕ) (hn : 10 ≤ n) (hr : n % 12 = 1) : Pat R (n + 1) (n - 2) := by
  have h12 : (n + 1) % 12 = 2 := by rw [succ_mod12_eq hr]
  refine (pat_eq3 (X := R) (m := n + 1) (v := n - 2) (by omega)).mpr ?_
  rw [h12]
  decide

lemma not_pat_succ_n_sub1 (n : ℕ) (hn : 10 ≤ n) (hr : n % 12 = 1) :
    ¬ Pat R (n + 1) (n - 1) := by
  have h12 : (n + 1) % 12 = 2 := by rw [succ_mod12_eq hr]
  intro h
  have h2 := (pat_eq2 (X := R) (m := n + 1) (v := n - 1) (by omega)).mp h
  rw [h12] at h2
  exact (by decide : ¬ tb R (5 * 2 + 3)) h2

lemma not_pat_succ_n (n : ℕ) (hn : 10 ≤ n) (hr : n % 12 = 1) : ¬ Pat R (n + 1) n := by
  have h12 : (n + 1) % 12 = 2 := by rw [succ_mod12_eq hr]
  intro h
  have h2 := (pat_eq1 (X := R) (m := n + 1) (v := n) (by omega)).mp h
  rw [h12] at h2
  exact (by decide : ¬ tb R (5 * 2 + 4)) h2

end Submission.Obl.row_boundary_res1

open Submission.Obl.row_pattern_pointwise Submission.Obl.row_boundary_res1 in
theorem Submission.row_boundary_res1 : ∀ (n : ℕ), 10 ≤ n → n % 12 = 1 → ∀ (p q : Fin (n + 1) → Bool), (∀ j : Fin (n + 1), (p j = true ↔ (((j : ℕ) + 3 < (n) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true)) ∨ ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true))) → (∀ j : Fin (n + 1), (q j = true ↔ ((j : ℕ) + 3 < (n + 1) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) → ∀ s : Fin (n + 1), (s : ℕ) + 5 > n → q s = false → ((s : ℕ) = 0 ∨ (∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true)) → ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧ ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro n hn hr p q hp hq s hs hqs hstart
  have hp' : ∀ j : Fin (n + 1), p j = true ↔
      Pat R n (j : ℕ) ∨ ((j : ℕ) = n ∧ tb K (5 * ((n + 1) % 12) + 3)) := by
    intro j; exact hp j
  have hq' : ∀ j : Fin (n + 1), q j = true ↔ Pat R (n + 1) (j : ℕ) := by
    intro j; exact hq j
  have h12 : (n + 1) % 12 = 2 := by rw [succ_mod12_eq hr]
  have h3 : n % 3 = 1 := by simpa using mod3_eq_of_mod12 hr
  have qT : ∀ j : Fin (n + 1), (j : ℕ) + 3 < n + 1 → (q j = true ↔ (j : ℕ) % 3 = 2) :=
    fun j hj => (hq' j).trans (pat_succ_of_lt n hr hj)
  have qF : ∀ j : Fin (n + 1), (j : ℕ) + 3 < n + 1 → (q j = false ↔ (j : ℕ) % 3 ≠ 2) := by
    intro j hj
    simp only [Bool.eq_false_iff, ne_eq, qT j hj]
  have pT : ∀ j : Fin (n + 1), (j : ℕ) + 3 < n → (p j = true ↔ (j : ℕ) % 3 = 0) := by
    intro j hj
    rw [hp' j]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact (pat_of_lt n hr hj).mp h
      · omega
    · intro h
      exact Or.inl ((pat_of_lt n hr hj).mpr h)
  have pF : ∀ j : Fin (n + 1), (j : ℕ) + 3 < n → (p j = false ↔ (j : ℕ) % 3 ≠ 0) := by
    intro j hj
    simp only [Bool.eq_false_iff, ne_eq, pT j hj]
  -- values at the last positions
  have qn5 : q ⟨n - 5, by omega⟩ = true :=
    (qT ⟨n - 5, by omega⟩ (by show n - 5 + 3 < n + 1; omega)).mpr
      (by show (n - 5) % 3 = 2; omega)
  have qn4 : q ⟨n - 4, by omega⟩ = false :=
    (qF ⟨n - 4, by omega⟩ (by show n - 4 + 3 < n + 1; omega)).mpr
      (by show (n - 4) % 3 ≠ 2; omega)
  have qn3 : q ⟨n - 3, by omega⟩ = false :=
    (qF ⟨n - 3, by omega⟩ (by show n - 3 + 3 < n + 1; omega)).mpr
      (by show (n - 3) % 3 ≠ 2; omega)
  have qn2 : q ⟨n - 2, by omega⟩ = true := (hq' _).mpr (pat_succ_n_sub2 n hn hr)
  have qn1 : q ⟨n - 1, by omega⟩ = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact not_pat_succ_n_sub1 n hn hr ((hq' _).mp h)
  have qn : q ⟨n, by omega⟩ = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact not_pat_succ_n n hn hr ((hq' _).mp h)
  have pn4 : p ⟨n - 4, by omega⟩ = true :=
    (pT ⟨n - 4, by omega⟩ (by show n - 4 + 3 < n; omega)).mpr
      (by show (n - 4) % 3 = 0; omega)
  have pn3 : p ⟨n - 3, by omega⟩ = false := by
    rw [Bool.eq_false_iff]
    intro h
    rcases (hp' _).mp h with hpv | ⟨hcontra, -⟩
    · exact not_pat_n_sub3 n hn hr hpv
    · have hval : ((⟨n - 3, by omega⟩ : Fin (n + 1)) : ℕ) = n - 3 := rfl
      rw [hval] at hcontra
      omega
  have pn2 : p ⟨n - 2, by omega⟩ = false := by
    rw [Bool.eq_false_iff]
    intro h
    rcases (hp' _).mp h with hpv | ⟨hcontra, -⟩
    · exact not_pat_n_sub2 n hn hr hpv
    · have hval : ((⟨n - 2, by omega⟩ : Fin (n + 1)) : ℕ) = n - 2 := rfl
      rw [hval] at hcontra
      omega
  have pn1 : p ⟨n - 1, by omega⟩ = true := by
    refine (hp' _).mpr (Or.inl ?_)
    exact pat_n_sub1 n hn hr
  have pn : p ⟨n, by omega⟩ = false := by
    rw [Bool.eq_false_iff]
    intro h
    have hc : tb K (5 * ((n + 1) % 12) + 3) := by
      rcases (hp' _).mp h with hpv | ⟨-, hcv⟩
      · exact absurd hpv (not_pat_n n hn)
      · exact hcv
    rw [h12] at hc
    exact (by decide : ¬ tb K (5 * 2 + 3)) hc
  have hs0 : (s : ℕ) ≠ 0 := by
    have := s.isLt
    omega
  have hcases : (s : ℕ) = n - 4 ∨ (s : ℕ) = n - 3 ∨ (s : ℕ) = n - 2 ∨
      (s : ℕ) = n - 1 ∨ (s : ℕ) = n := by
    have := s.isLt
    omega
  rcases hcases with h | h | h | h | h
  · -- s = n - 4 : the run is [n-4, n-3]
    let j0 : Fin (n + 1) := ⟨n - 3, by omega⟩
    have j0val : (j0 : ℕ) = n - 3 := rfl
    refine ⟨j0, ⟨pn3, ?_, ?_⟩, ?_⟩
    · show (s : ℕ) ≤ (j0 : ℕ)
      omega
    · intro k hk1 hk2
      have hk : (k : ℕ) = n - 4 ∨ (k : ℕ) = n - 3 := by
        have := k.isLt
        omega
      rcases hk with hk | hk
      · rw [show k = s from Fin.ext (by omega)]
        exact hqs
      · have hk3 : k = j0 := Fin.ext (by omega)
        rw [hk3]
        exact qn3
    · intro j hj
      obtain ⟨hpj, hsj, hqj⟩ := hj
      have hjle : (j : ℕ) ≤ n - 3 := by
        by_contra hcon
        have hge : n - 2 ≤ (j : ℕ) := by omega
        have hf : q ⟨n - 2, by omega⟩ = false :=
          hqj ⟨n - 2, by omega⟩ (by show (s : ℕ) ≤ n - 2; omega)
            (by show n - 2 ≤ (j : ℕ); omega)
        rw [qn2] at hf
        exact Bool.noConfusion hf
      have hjge : n - 4 ≤ (j : ℕ) := by omega
      have hjc : (j : ℕ) = n - 4 ∨ (j : ℕ) = n - 3 := by omega
      rcases hjc with hj' | hj'
      · exfalso
        have hpt : p j = true := by
          rw [show j = ⟨n - 4, by omega⟩ from Fin.ext hj']
          exact pn4
        rw [hpt] at hpj
        exact Bool.noConfusion hpj
      · exact Fin.ext hj'
  · -- s = n - 3 : not a run start, since q (n-4) = false
    exfalso
    rcases hstart with h0 | ⟨s', hs', hqs'⟩
    · exact hs0 h0
    · have hf : q s' = false := by
        rw [show s' = ⟨n - 4, by omega⟩ from Fin.ext (by show (s' : ℕ) = n - 4; omega)]
        exact qn4
      rw [hqs'] at hf
      exact Bool.noConfusion hf
  · -- s = n - 2 : q (n-2) = true contradicts q s = false
    exfalso
    have hf : q s = false := hqs
    rw [show s = ⟨n - 2, by omega⟩ from Fin.ext h] at hf
    rw [qn2] at hf
    exact Bool.noConfusion hf
  · -- s = n - 1 : the run is [n-1, n]
    let j0 : Fin (n + 1) := ⟨n, by omega⟩
    have j0val : (j0 : ℕ) = n := rfl
    refine ⟨j0, ⟨pn, ?_, ?_⟩, ?_⟩
    · show (s : ℕ) ≤ (j0 : ℕ)
      omega
    · intro k hk1 hk2
      have hk : (k : ℕ) = n - 1 ∨ (k : ℕ) = n := by
        have := k.isLt
        omega
      rcases hk with hk | hk
      · rw [show k = s from Fin.ext (by omega)]
        exact hqs
      · have hkn : k = j0 := Fin.ext (by omega)
        rw [hkn]
        exact qn
    · intro j hj
      obtain ⟨hpj, hsj, hqj⟩ := hj
      have hjge : n - 1 ≤ (j : ℕ) := by omega
      have hjle : (j : ℕ) ≤ n := by
        have := j.isLt
        omega
      have hjc : (j : ℕ) = n - 1 ∨ (j : ℕ) = n := by omega
      rcases hjc with hj' | hj'
      · exfalso
        have hpt : p j = true := by
          rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hj']
          exact pn1
        rw [hpt] at hpj
        exact Bool.noConfusion hpj
      · exact Fin.ext hj'
  · -- s = n : not a run start, since q (n-1) = false
    exfalso
    rcases hstart with h0 | ⟨s', hs', hqs'⟩
    · exact hs0 h0
    · have hf : q s' = false := by
        rw [show s' = ⟨n - 1, by omega⟩ from Fin.ext (by show (s' : ℕ) = n - 1; omega)]
        exact qn1
      rw [hqs'] at hf
      exact Bool.noConfusion hf
