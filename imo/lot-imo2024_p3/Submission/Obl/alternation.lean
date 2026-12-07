import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.alternation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.alternation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/alternation/`
belong to this obligation.
-/

namespace Submission.Obl.alternation

/-- Number of occurrences of `v` among `a 0, …, a (n-1)`. -/
private def cnt (a : ℕ → ℕ) (v n : ℕ) : ℕ :=
  (Finset.filter (fun i : ℕ => a i = v) (Finset.range n)).card

/-- The count of `v` after appending `a n = v` grows by one. -/
private lemma cnt_succ_of_eq {a : ℕ → ℕ} {v n : ℕ} (h : a n = v) :
    cnt a v (n + 1) = cnt a v n + 1 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem]
  simp

/-- The count of a value is monotone in time. -/
private lemma cnt_mono {a : ℕ → ℕ} {v : ℕ} {m n : ℕ} (h : m ≤ n) :
    cnt a v m ≤ cnt a v n := by
  unfold cnt
  exact Finset.card_le_card
    (Finset.filter_subset_filter (fun i : ℕ => a i = v) (Finset.range_mono h))

/-- If a value occurs arbitrarily late, its occurrence count is unbounded. -/
private lemma exists_cnt_gt {a : ℕ → ℕ} {j : ℕ}
    (hocc : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ a n = j) (K : ℕ) :
    ∃ S : ℕ, K < cnt a j S := by
  induction K with
  | zero =>
      obtain ⟨n, -, hn⟩ := hocc 0
      exact ⟨n + 1, by rw [cnt_succ_of_eq hn]; omega⟩
  | succ K ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨n, hnS, hn⟩ := hocc S
      refine ⟨n + 1, ?_⟩
      rw [cnt_succ_of_eq hn]
      have hle : cnt a j S ≤ cnt a j n := cnt_mono hnS
      omega

end Submission.Obl.alternation

theorem Submission.alternation : ∀ (a : ℕ → ℕ) (N C : ℕ), Imo2024P3.Condition a N → (∀ v : ℕ, C < v → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → a n ≠ v) → (∀ v : ℕ, 0 < v → v ≤ C → ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ a n = v) → (∃ V : ℕ, ∀ v : ℕ, V < v → ∃ M : ℕ, (∀ n : ℕ, M ≤ n → a n ≠ v) ∧ (Finset.filter (fun n : ℕ => a n = v) (Finset.range M)).card = C) → ∃ T : ℕ, ∀ n : ℕ, T ≤ n → ((a n ≤ C ∧ C < a (n + 1)) ∨ (C < a n ∧ a (n + 1) ≤ C)) := by
  intro a N C hcond hbig hinf hcount
  obtain ⟨hpos, hrec⟩ := hcond
  obtain ⟨V, hV⟩ := hcount
  -- (1) eventually no value in `(C, V]` occurs
  let Mv : ℕ → ℕ := fun v => if hv : C < v then Classical.choose (hbig v hv) else 0
  have hMv : ∀ v : ℕ, C < v → ∀ n : ℕ, Mv v ≤ n → a n ≠ v := by
    intro v hv n hn
    have hMvv : Mv v = Classical.choose (hbig v hv) := dite_eq_left hv
    rw [hMvv] at hn
    exact Classical.choose_spec (hbig v hv) n hn
  let T0 : ℕ := (Finset.Icc (C + 1) V).sup Mv
  have hT0 : ∀ v : ℕ, C < v → v ≤ V → ∀ n : ℕ, T0 ≤ n → a n ≠ v := by
    intro v hv hvV n hn
    have hmem : v ∈ Finset.Icc (C + 1) V := by
      rw [Finset.mem_Icc]
      exact ⟨by omega, hvV⟩
    exact hMv v hv n (le_trans (Finset.le_sup (f := Mv) hmem) hn)
  -- (2) for each small value, a time after which its count exceeds `C`
  have hex : ∀ j : ℕ, 1 ≤ j → j ≤ C → ∃ S : ℕ, C < Submission.Obl.alternation.cnt a j S := by
    intro j hj1 hjC
    exact Submission.Obl.alternation.exists_cnt_gt (fun M => hinf j (by omega) hjC M) C
  let Sv : ℕ → ℕ := fun j =>
    if hj : 1 ≤ j ∧ j ≤ C then Classical.choose (hex j hj.1 hj.2) else 0
  have hSv : ∀ j : ℕ, ∀ hj : 1 ≤ j ∧ j ≤ C,
      C < Submission.Obl.alternation.cnt a j (Sv j) := by
    intro j hj
    have hSvv : Sv j = Classical.choose (hex j hj.1 hj.2) := dite_eq_left hj
    rw [hSvv]
    exact Classical.choose_spec (hex j hj.1 hj.2)
  let T1 : ℕ := (Finset.Icc 1 C).sup Sv
  have hT1 : ∀ j : ℕ, 1 ≤ j → j ≤ C → C < Submission.Obl.alternation.cnt a j T1 := by
    intro j hj1 hjC
    have hmem : j ∈ Finset.Icc 1 C := by
      rw [Finset.mem_Icc]
      exact ⟨hj1, hjC⟩
    exact lt_of_lt_of_le (hSv j ⟨hj1, hjC⟩)
      (Submission.Obl.alternation.cnt_mono (Finset.le_sup (f := Sv) hmem))
  -- (3) put the bounds together
  refine ⟨max N (max T0 T1), ?_⟩
  intro n hn
  have hnN : N < n + 1 := by omega
  have hrecn : a (n + 1) = Submission.Obl.alternation.cnt a (a n) (n + 1) := by
    have h := hrec (n + 1) hnN
    simpa [Submission.Obl.alternation.cnt] using h
  have hge0 : 0 < a n := hpos n
  by_cases hsmall : a n ≤ C
  · refine Or.inl ⟨hsmall, ?_⟩
    rw [hrecn]
    exact lt_of_lt_of_le (hT1 (a n) (by omega) hsmall)
      (Submission.Obl.alternation.cnt_mono (by omega))
  · have hgt : C < a n := Nat.lt_of_not_le hsmall
    have hVlt : V < a n := by
      by_contra hleV
      exact (hT0 (a n) hgt (Nat.le_of_not_lt hleV) n (by omega)) rfl
    obtain ⟨M, hno, hcard⟩ := hV (a n) hVlt
    have hnM : n < M := by
      by_contra hge
      exact hno n (Nat.le_of_not_lt hge) rfl
    have hle_cnt : Submission.Obl.alternation.cnt a (a n) (n + 1) ≤ C := by
      calc Submission.Obl.alternation.cnt a (a n) (n + 1)
          ≤ Submission.Obl.alternation.cnt a (a n) M :=
            Finset.card_le_card
              (Finset.filter_subset_filter (fun i : ℕ => a i = a n)
                (Finset.range_mono (by omega)))
        _ = C := hcard
    exact Or.inr ⟨hgt, by rw [hrecn]; exact hle_cnt⟩
