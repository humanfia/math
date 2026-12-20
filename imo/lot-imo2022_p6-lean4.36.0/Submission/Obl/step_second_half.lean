import Mathlib
import ChallengeDeps
import Submission.Obl.extend_cert
import Submission.Obl.col_state_second
import Submission.Obl.row_state_second
set_option linter.unusedVariables false

/-!
# `Submission.step_second_half`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.step_second_half`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/step_second_half/`
belong to this obligation.
-/

namespace Submission.Obl.step_second_half

def RowPat (n j : ℕ) : Prop :=
  (((j) + 3 < (n) ∧ (j) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3))
   ∨ ((j) + 3 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true)
   ∨ ((j) + 2 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true)
   ∨ ((j) + 1 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true))

def ColPat (n i : ℕ) : Prop :=
  (((i) + 3 < (n) ∧ (i) % 3 = ((216525349815715412 >>> (5 * ((n) % 12))) &&& 3))
   ∨ ((i) + 3 = (n) ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 2) = true)
   ∨ ((i) + 2 = (n) ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 3) = true)
   ∨ ((i) + 1 = (n) ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 4) = true))

def RowOK (n : ℕ) (S : Finset (Imo2022P6.Cell n)) : Prop :=
  ∀ (i j : Fin n), (i : ℕ) = n - 1 → ((i, j) ∈ S ↔ RowPat n (j : ℕ))

def ColOK (n : ℕ) (S : Finset (Imo2022P6.Cell n)) : Prop :=
  ∀ (i j : Fin n), (j : ℕ) = n - 1 → ((i, j) ∈ S ↔ ColPat n (i : ℕ))

def Cert (n : ℕ) (S : Finset (Imo2022P6.Cell n)) (ord : List (Imo2022P6.Cell n)) : Prop :=
  ((∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Imo2022P6.Adjacent c c') ∧ ord.Nodup ∧
    (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧
    (∀ (pre post : List (Imo2022P6.Cell n)) (c : Imo2022P6.Cell n),
      ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p))

/-- The intermediate last row: old last row on the first `n` columns (`j < n`) and the
new-column cell `(n-1, n)` at `j = n`. -/
def Pmid (n : ℕ) (S : Finset (Imo2022P6.Cell n)) (q1 : Fin n → Prop) (j : Fin (n + 1)) : Prop :=
  (∃ (i : Fin n), (i : ℕ) = n - 1 ∧ ∃ (j' : Fin n), (j' : ℕ) = (j : ℕ) ∧ (i, j') ∈ S) ∨
    ((j : ℕ) = n ∧ ∃ (i : Fin n), (i : ℕ) = n - 1 ∧ q1 i)

lemma RowPat_pred (n : ℕ) :
    RowPat (n + 1) n ↔ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true := by
  have h1 : ¬ (n + 3 < n + 1) := by omega
  simp [RowPat, h1]

lemma ColPat_pred (n : ℕ) :
    ColPat (n + 1) n ↔ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true := by
  have h1 : ¬ (n + 3 < n + 1) := by omega
  simp [ColPat, h1]

lemma bit_eq (n : ℕ) (h1 : 4 ≤ n % 12) (h2 : n % 12 ≤ 9) :
    Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) =
      Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) := by
  have h : (n + 1) % 12 = 5 ∨ (n + 1) % 12 = 6 ∨ (n + 1) % 12 = 7 ∨
      (n + 1) % 12 = 8 ∨ (n + 1) % 12 = 9 ∨ (n + 1) % 12 = 10 := by omega
  rcases h with h | h | h | h | h | h <;> rw [h] <;> decide

lemma corner (n : ℕ) (h1 : 4 ≤ n % 12) (h2 : n % 12 ≤ 9) :
    RowPat (n + 1) n ↔ ColPat (n + 1) n := by
  rw [RowPat_pred, ColPat_pred, bit_eq n h1 h2]

end Submission.Obl.step_second_half

open Submission.Obl.step_second_half


theorem Submission.step_second_half : ∀ (n : ℕ), 10 ≤ n → (4 ≤ n % 12 ∧ n % 12 ≤ 9) → ∀ (S : Finset (Imo2022P6.Cell n)) (ord : List (Imo2022P6.Cell n)), ((∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Imo2022P6.Adjacent c c') ∧ ord.Nodup ∧ (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧ (∀ (pre post : List (Imo2022P6.Cell (n))) (c : Imo2022P6.Cell (n)), ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p)) → ((∀ i j : Fin (n), (i : ℕ) = (n) - 1 → ((i, j) ∈ S ↔ ((j : ℕ) + 3 < n ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true))) ∧ (∀ i j : Fin (n), (j : ℕ) = (n) - 1 → ((i, j) ∈ S ↔ ((i : ℕ) + 3 < n ∧ (i : ℕ) % 3 = ((216525349815715412 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((i : ℕ) + 3 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 2) = true) ∨ ((i : ℕ) + 2 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 3) = true) ∨ ((i : ℕ) + 1 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 4) = true)))) → ∃ (S' : Finset (Imo2022P6.Cell (n + 1))) (ord' : List (Imo2022P6.Cell (n + 1))), ((∀ c, c ∈ S' → ∀ c', c' ∈ S' → ¬ Imo2022P6.Adjacent c c') ∧ ord'.Nodup ∧ (∀ c, c ∈ ord' ↔ c ∉ S') ∧ ord' ≠ [] ∧ (∀ (pre post : List (Imo2022P6.Cell (n + 1))) (c : Imo2022P6.Cell (n + 1)), ord' = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p)) ∧ (((∀ i j : Fin (n + 1), (i : ℕ) = (n + 1) - 1 → ((i, j) ∈ S' ↔ ((j : ℕ) + 3 < n + 1 ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = n + 1 ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = n + 1 ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = n + 1 ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) ∧ (∀ i j : Fin (n + 1), (j : ℕ) = (n + 1) - 1 → ((i, j) ∈ S' ↔ ((i : ℕ) + 3 < n + 1 ∧ (i : ℕ) % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((i : ℕ) + 3 = n + 1 ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ ((i : ℕ) + 2 = n + 1 ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ ((i : ℕ) + 1 = n + 1 ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true))))) := by
  intro n h10 hrmid S ord hcert hstate
  obtain ⟨hr1, hr9⟩ := hrmid
  obtain ⟨hrow, hcol⟩ := hstate
  change Cert n S ord at hcert
  change RowOK n S at hrow
  change ColOK n S at hcol
  let q1 : Fin n → Prop := fun i => ColPat (n + 1) (i : ℕ)
  let q2 : Fin (n + 1) → Prop := fun j => RowPat (n + 1) (j : ℕ)
  have hcolc := Submission.col_state_second n h10 hr1 hr9
  have hrowc := Submission.row_state_second n h10 hr1 hr9
  have hB1 : ∀ i : Fin n, (∃ j : Fin n, (j : ℕ) = n - 1 ∧ (i, j) ∉ S) ↔ ¬ ColPat n (i : ℕ) := by
    intro i
    constructor
    · rintro ⟨j, hj, hmem⟩ hP
      exact hmem ((hcol i j hj).mpr hP)
    · intro hP
      refine ⟨⟨n - 1, by omega⟩, rfl, ?_⟩
      intro hmem
      exact hP ((hcol i ⟨n - 1, by omega⟩ rfl).mp hmem)
  have hB2 : ∀ j : Fin (n + 1), Pmid n S q1 j ↔ (((j : ℕ) < n ∧ RowPat n (j : ℕ)) ∨ ((j : ℕ) = n ∧ ColPat (n + 1) (n - 1))) := by
    intro j
    constructor
    · rintro (⟨i, hi, j', hj', hmem⟩ | ⟨hjn, i, hi, hq⟩)
      · left
        refine ⟨?_, ?_⟩
        · rw [← hj']; exact j'.isLt
        · have hh := (hrow i j' hi).mp hmem
          rwa [hj'] at hh
      · right
        refine ⟨hjn, ?_⟩
        change ColPat (n + 1) (i : ℕ) at hq
        rwa [hi] at hq
    · rintro (⟨hlt, hR⟩ | ⟨hjn, hC⟩)
      · left
        refine ⟨⟨n - 1, by omega⟩, rfl, ⟨⟨(j : ℕ), hlt⟩, rfl, ?_⟩⟩
        exact (hrow ⟨n - 1, by omega⟩ ⟨(j : ℕ), hlt⟩ rfl).mpr hR
      · right
        refine ⟨hjn, ⟨⟨n - 1, by omega⟩, rfl, ?_⟩⟩
        simpa using hC
  have hC1 : ∀ (i j : Fin n), (j : ℕ) = (i : ℕ) + 1 → ¬(q1 i ∧ q1 j) := by
    intro i j hij
    exact hcolc.1 i j hij
  have hC2 : ∀ (i : Fin n), q1 i → ∀ (j : Fin n), (j : ℕ) = n - 1 → (i, j) ∉ S := by
    intro i hi j hj hmem
    exact hcolc.2.1 i hi ((hcol i j hj).mp hmem)
  have hC3 : ∀ (a b : Fin n), (a : ℕ) ≤ (b : ℕ) → (∀ (i : Fin n), (a : ℕ) ≤ (i : ℕ) → (i : ℕ) ≤ (b : ℕ) → ¬ q1 i) → (∀ (i : Fin n), (i : ℕ) + 1 = (a : ℕ) → q1 i) → (∀ (i : Fin n), (i : ℕ) = (b : ℕ) + 1 → q1 i) → ∃! (i : Fin n), (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (b : ℕ) ∧ (∃ (j : Fin n), (j : ℕ) = n - 1 ∧ (i, j) ∉ S) := by
    intro a b hab hf hp hs
    have h := hcolc.2.2 a b hab hf hp hs
    simpa only [hB1, ColPat] using h
  have hD1 : ∀ (i j : Fin (n + 1)), (j : ℕ) = (i : ℕ) + 1 → ¬(q2 i ∧ q2 j) := by
    intro i j hij
    exact hrowc.1 i j hij
  have hD2 : ∀ (j : Fin (n + 1)), q2 j → ¬ Pmid n S q1 j := by
    intro j hj hP
    exact hrowc.2.1 j hj ((hB2 j).mp hP)
  have hD3 : ∀ (a b : Fin (n + 1)), (a : ℕ) ≤ (b : ℕ) → (∀ (j : Fin (n + 1)), (a : ℕ) ≤ (j : ℕ) → (j : ℕ) ≤ (b : ℕ) → ¬ q2 j) → (∀ (j : Fin (n + 1)), (j : ℕ) + 1 = (a : ℕ) → q2 j) → (∀ (j : Fin (n + 1)), (j : ℕ) = (b : ℕ) + 1 → q2 j) → ∃! (j : Fin (n + 1)), (a : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (b : ℕ) ∧ ¬ Pmid n S q1 j := by
    intro a b hab hf hp hs
    have h := hrowc.2.2 a b hab hf hp hs
    simpa only [hB2, RowPat, ColPat] using h
  obtain ⟨S', ord', hcert', hmem1, hmem2, hmem3⟩ :=
    Submission.extend_cert n (by omega) S ord q1 q2 hcert hC1 hC2 hC3 hD1 hD2 hD3
  refine ⟨S', ord', hcert', ?_, ?_⟩
  · change ∀ (i j : Fin (n + 1)), (i : ℕ) = (n + 1) - 1 → ((i, j) ∈ S' ↔ RowPat (n + 1) (j : ℕ))
    intro i j hi
    have hilast : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hilast, hmem3 j]
  · change ∀ (i j : Fin (n + 1)), (j : ℕ) = (n + 1) - 1 → ((i, j) ∈ S' ↔ ColPat (n + 1) (i : ℕ))
    intro i j hj
    have hjlast : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hjlast]
    by_cases hilt : (i : ℕ) < n
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = Fin.castSucc i' := ⟨⟨(i : ℕ), hilt⟩, by ext; simp⟩
      rw [hmem2 i']
      rfl
    · have hival : (i : ℕ) = n := by have := i.isLt; omega
      have hilast : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hilast, hmem3 (Fin.last n)]
      simp only [Fin.val_last]
      exact corner n hr1 hr9

