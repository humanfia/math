import Mathlib
import ChallengeDeps
import Submission.Obl.extend_col
import Submission.Obl.extend_row
import Submission.Obl.col_pattern
import Submission.Obl.row_pattern
set_option linter.unusedVariables false

/-!
# `Submission.step_first_half`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.step_first_half`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/step_first_half/`
belong to this obligation.
-/

namespace Submission.Obl.step_first_half

/-- The canonical last-column pattern formula of order `m` at index `v`. -/
abbrev colF (m : ℕ) (v : ℕ) : Prop :=
  ((v + 3 < m ∧ v % 3 = ((216525349815715412 >>> (5 * (m % 12))) &&& 3)) ∨
   (v + 3 = m ∧ Nat.testBit 216525349815715412 (5 * (m % 12) + 2) = true) ∨
   (v + 2 = m ∧ Nat.testBit 216525349815715412 (5 * (m % 12) + 3) = true) ∨
   (v + 1 = m ∧ Nat.testBit 216525349815715412 (5 * (m % 12) + 4) = true))

/-- The canonical last-row pattern formula of order `m` at index `v`. -/
abbrev rowF (m : ℕ) (v : ℕ) : Prop :=
  ((v + 3 < m ∧ v % 3 = ((299637269399378450 >>> (5 * (m % 12))) &&& 3)) ∨
   (v + 3 = m ∧ Nat.testBit 299637269399378450 (5 * (m % 12) + 2) = true) ∨
   (v + 2 = m ∧ Nat.testBit 299637269399378450 (5 * (m % 12) + 3) = true) ∨
   (v + 1 = m ∧ Nat.testBit 299637269399378450 (5 * (m % 12) + 4) = true))

/-- The canonical last-column pattern of order `m` as a Boolean word. -/
def ColPat (m : ℕ) (i : Fin m) : Bool := decide (colF m (i : ℕ))

/-- The canonical last-row pattern of order `m` as a Boolean word. -/
def RowPat (m : ℕ) (j : Fin m) : Bool := decide (rowF m (j : ℕ))

lemma ColPat_spec (m : ℕ) (i : Fin m) : (ColPat m i = true ↔ colF m (i : ℕ)) := by
  unfold ColPat
  exact decide_eq_true_iff

lemma RowPat_spec (m : ℕ) (j : Fin m) : (RowPat m j = true ↔ rowF m (j : ℕ)) := by
  unfold RowPat
  exact decide_eq_true_iff

lemma eq_last_of_val_eq {n : ℕ} {i : Fin (n + 1)} (h : (i : ℕ) = n) : i = Fin.last n :=
  Fin.ext (by rw [h, Fin.val_last])

lemma eq_castSucc_of_val_lt {n : ℕ} {i : Fin (n + 1)} (h : (i : ℕ) < n) :
    i = Fin.castSucc ⟨(i : ℕ), h⟩ := Fin.ext rfl

/-- `colF (n+1)` at the last index is the last stored bit of the column literal. -/
lemma colF_last {n : ℕ} : colF (n + 1) n ↔
    Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true := by
  unfold colF
  have h1 : ¬ (n + 3 < n + 1) := by omega
  have h2 : ¬ (n + 3 = n + 1) := by omega
  have h3 : ¬ (n + 2 = n + 1) := by omega
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, b⟩)
    · omega
    · omega
    · omega
    · exact b
  · intro b
    exact Or.inr (Or.inr (Or.inr ⟨by omega, b⟩))

/-- `colF (n+1)` at index `n-1` is the third stored bit of the column literal. -/
lemma colF_pred_last {n : ℕ} (hn : 1 ≤ n) : colF (n + 1) (n - 1) ↔
    Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true := by
  unfold colF
  have h1 : ¬ (n - 1 + 3 < n + 1) := by omega
  have h2 : ¬ (n - 1 + 3 = n + 1) := by omega
  have h3 : n - 1 + 2 = n + 1 := by omega
  have h4 : ¬ (n - 1 + 1 = n + 1) := by omega
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, b⟩ | ⟨h, _⟩)
    · omega
    · omega
    · exact b
    · omega
  · intro b
    exact Or.inr (Or.inr (Or.inl ⟨h3, b⟩))

/-- `rowF m` at the index equal to `m` is false. -/
lemma not_rowF_self (m : ℕ) : ¬ rowF m m := by
  unfold rowF
  have h1 : ¬ (m + 3 < m) := by omega
  have h2 : ¬ (m + 3 = m) := by omega
  have h3 : ¬ (m + 2 = m) := by omega
  have h4 : ¬ (m + 1 = m) := by omega
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega

end Submission.Obl.step_first_half

open Submission.Obl.step_first_half

theorem Submission.step_first_half : ∀ (n : ℕ), 10 ≤ n → (n % 12 ≤ 3 ∨ n % 12 = 10 ∨ n % 12 = 11) → ∀ (S : Finset (Imo2022P6.Cell n)) (ord : List (Imo2022P6.Cell n)), ((∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Imo2022P6.Adjacent c c') ∧ ord.Nodup ∧ (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧ (∀ (pre post : List (Imo2022P6.Cell (n))) (c : Imo2022P6.Cell (n)), ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p)) → ((∀ i j : Fin (n), (i : ℕ) = (n) - 1 → ((i, j) ∈ S ↔ ((j : ℕ) + 3 < n ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true))) ∧ (∀ i j : Fin (n), (j : ℕ) = (n) - 1 → ((i, j) ∈ S ↔ ((i : ℕ) + 3 < n ∧ (i : ℕ) % 3 = ((216525349815715412 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((i : ℕ) + 3 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 2) = true) ∨ ((i : ℕ) + 2 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 3) = true) ∨ ((i : ℕ) + 1 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 4) = true)))) → ∃ (S' : Finset (Imo2022P6.Cell (n + 1))) (ord' : List (Imo2022P6.Cell (n + 1))), ((∀ c, c ∈ S' → ∀ c', c' ∈ S' → ¬ Imo2022P6.Adjacent c c') ∧ ord'.Nodup ∧ (∀ c, c ∈ ord' ↔ c ∉ S') ∧ ord' ≠ [] ∧ (∀ (pre post : List (Imo2022P6.Cell (n + 1))) (c : Imo2022P6.Cell (n + 1)), ord' = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p)) ∧ (((∀ i j : Fin (n + 1), (i : ℕ) = (n + 1) - 1 → ((i, j) ∈ S' ↔ ((j : ℕ) + 3 < n + 1 ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = n + 1 ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = n + 1 ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = n + 1 ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) ∧ (∀ i j : Fin (n + 1), (j : ℕ) = (n + 1) - 1 → ((i, j) ∈ S' ↔ ((i : ℕ) + 3 < n + 1 ∧ (i : ℕ) % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((i : ℕ) + 3 = n + 1 ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ ((i : ℕ) + 2 = n + 1 ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ ((i : ℕ) + 1 = n + 1 ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true))))) := by
  intro n hn hres S ord hcert hcanon
  obtain ⟨hrow, hcol⟩ := hcanon
  have hn1 : 1 ≤ n := by omega
  -- the last index of a board of order n
  let i0 : Fin n := ⟨n - 1, by omega⟩
  have hi0 : (i0 : ℕ) = n - 1 := rfl
  have hi0le : ∀ j : Fin n, (j : ℕ) ≤ (i0 : ℕ) := by
    intro j
    have := j.isLt
    omega
  -- the last-column pattern of the old board
  let p : Fin n → Bool := fun i => decide ((i, i0) ∈ S)
  have hp : ∀ i : Fin n, p i = true ↔ colF n (i : ℕ) := by
    intro i
    have h := hcol i i0 (by rw [hi0])
    simpa [p] using h
  -- the new column pattern: the canonical column pattern of order n+1, restricted
  let q : Fin n → Bool := fun i => ColPat (n + 1) (Fin.castSucc i)
  have hq : ∀ i : Fin n, q i = true ↔ colF (n + 1) (i : ℕ) := by
    intro i
    have h := ColPat_spec (n + 1) (Fin.castSucc i)
    simpa [q] using h
  obtain ⟨hc1, hc2, hc3⟩ := col_pattern n hn hres p q hp hq
  -- add the new column
  obtain ⟨S1, ord1, hcert1, hold1, hnew1⟩ :=
    extend_col n n S ord p q i0 hi0le
      (by
        intro i
        exact (hcol i i0 (by rw [hi0])).trans (hp i).symm)
      hcert hc1 hc2 hc3
  -- the last-row pattern of the n x (n+1) board
  let p2 : Fin (n + 1) → Bool :=
    Fin.lastCases (decide (Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true))
      (fun j => RowPat n j)
  let r : Fin (n + 1) → Bool := fun j => RowPat (n + 1) j
  have hp2 : ∀ j : Fin (n + 1), (p2 j = true ↔
      rowF n (j : ℕ) ∨
      ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true)) := by
    intro j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · have h := RowPat_spec n j'
      have hjn : ¬ ((j' : ℕ) = n) := by have := j'.isLt; omega
      simp [p2, h, hjn]
    · simp [p2, not_rowF_self n]
  have hr : ∀ j : Fin (n + 1), r j = true ↔ rowF (n + 1) (j : ℕ) := by
    intro j
    simpa [r] using RowPat_spec (n + 1) j
  obtain ⟨hr1, hr2, hr3, hcorner⟩ := row_pattern n hn hres p2 r hp2 hr
  -- the last-row pattern hypothesis of the row extension
  have hp2spec : ∀ j : Fin (n + 1), ((i0, j) ∈ S1 ↔ p2 j = true) := by
    intro j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · rw [hold1 i0 j']
      have h1 : (i0, j') ∈ S ↔ rowF n (j' : ℕ) := hrow i0 j' (by rw [hi0])
      have h2 : (RowPat n j' = true ↔ rowF n (j' : ℕ)) := RowPat_spec n j'
      have h3 : (p2 (Fin.castSucc j') = true ↔ RowPat n j' = true) := by
        simp [p2]
      exact h1.trans (h3.trans h2).symm
    · rw [hnew1 i0]
      have hqbit : q i0 = true ↔
          Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true :=
        (hq i0).trans (by simpa [hi0] using colF_pred_last hn1)
      have hp2last : p2 (Fin.last n) = true ↔
          Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true := by
        simp [p2]
      exact hqbit.trans hp2last.symm
  -- add the new row
  obtain ⟨S2, ord2, hcert2, hold2, hnew2⟩ :=
    extend_row n (n + 1) S1 ord1 p2 r i0 hi0le hp2spec hcert1 hr1 hr2 hr3
  refine ⟨S2, ord2, hcert2, ?_, ?_⟩
  · -- the last row of S2 is the canonical row pattern of order n+1
    intro i j hi
    have hival : (i : ℕ) = n := by
      have h : (n + 1) - 1 = n := by omega
      omega
    have hi_eq : i = Fin.last n := eq_last_of_val_eq hival
    rw [hi_eq]
    rw [hnew2 j]
    exact hr j
  · -- the last column of S2 is the canonical column pattern of order n+1
    intro i j hj
    have hjval : (j : ℕ) = n := by
      have h : (n + 1) - 1 = n := by omega
      omega
    have hj_eq : j = Fin.last n := eq_last_of_val_eq hjval
    rw [hj_eq]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', hi_eq⟩ | hi_eq
    · rw [hi_eq]
      rw [hold2 i' (Fin.last n)]
      rw [hnew1 i']
      rw [hq i']
      simp [colF]
    · rw [hi_eq]
      rw [hnew2 (Fin.last n)]
      rw [hcorner]
      simp
