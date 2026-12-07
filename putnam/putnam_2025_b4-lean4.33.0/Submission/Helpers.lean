import Mathlib

open BigOperators Finset Matrix

namespace Submission.Helpers

variable {m : ℕ}

noncomputable def fstCol (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i : Fin (m + 2)) : ℕ :=
  Nat.find (p := fun j => j = m + 2 ∨ ∃ h : j < m + 2, A i ⟨j, h⟩ ≠ 0) ⟨m + 2, Or.inl rfl⟩

noncomputable def fstRow (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (j : Fin (m + 2)) : ℕ :=
  Nat.find (p := fun i => i = m + 2 ∨ ∃ h : i < m + 2, A ⟨i, h⟩ j ≠ 0) ⟨m + 2, Or.inl rfl⟩

lemma fstCol_le (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i : Fin (m + 2)) : fstCol A i ≤ m + 2 :=
  Nat.find_min' _ (Or.inl rfl)

lemma fstRow_le (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (j : Fin (m + 2)) : fstRow A j ≤ m + 2 :=
  Nat.find_min' _ (Or.inl rfl)

lemma fstCol_le_of_ne_zero (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i j : Fin (m + 2))
    (h : A i j ≠ 0) : fstCol A i ≤ (j : ℕ) :=
  Nat.find_min' _ (Or.inr ⟨j.isLt, h⟩)

lemma fstRow_le_of_ne_zero (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i j : Fin (m + 2))
    (h : A i j ≠ 0) : fstRow A j ≤ (i : ℕ) :=
  Nat.find_min' _ (Or.inr ⟨i.isLt, h⟩)

lemma fstCol_spec (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i : Fin (m + 2))
    (h : fstCol A i < m + 2) : A i ⟨fstCol A i, h⟩ ≠ 0 := by
  have hs : fstCol A i = m + 2 ∨ ∃ h' : fstCol A i < m + 2, A i ⟨fstCol A i, h'⟩ ≠ 0 :=
    Nat.find_spec (p := fun j => j = m + 2 ∨ ∃ h : j < m + 2, A i ⟨j, h⟩ ≠ 0)
      (⟨m + 2, Or.inl rfl⟩ : ∃ j, j = m + 2 ∨ ∃ h : j < m + 2, A i ⟨j, h⟩ ≠ 0)
  rcases hs with h' | ⟨h'', h3⟩
  · omega
  · simpa using h3

lemma fstRow_spec (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (j : Fin (m + 2))
    (h : fstRow A j < m + 2) : A ⟨fstRow A j, h⟩ j ≠ 0 := by
  have hs : fstRow A j = m + 2 ∨ ∃ h' : fstRow A j < m + 2, A ⟨fstRow A j, h'⟩ j ≠ 0 :=
    Nat.find_spec (p := fun i => i = m + 2 ∨ ∃ h : i < m + 2, A ⟨i, h⟩ j ≠ 0)
      (⟨m + 2, Or.inl rfl⟩ : ∃ i, i = m + 2 ∨ ∃ h : i < m + 2, A ⟨i, h⟩ j ≠ 0)
  rcases hs with h' | ⟨h'', h3⟩
  · omega
  · simpa using h3

/-- Entries are nondecreasing along a row. -/
lemma row_mono (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i : Fin (m + 2)) : ∀ j j' : Fin (m + 2), j ≤ j' → A i j ≤ A i j' := by
  have hstep : ∀ j : Fin (m + 1), A i (Fin.castSucc j) ≤ A i (Fin.succ j) := by
    intro j
    rcases hc i j with h | h <;> omega
  intro j j' hjj
  revert j
  induction j' using Fin.induction with
  | zero =>
      intro j h
      have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp h))
      subst hj
      exact le_rfl
  | succ j' ih =>
      intro j h
      rcases lt_or_eq_of_le h with h' | h'
      · have h'' : j ≤ Fin.castSucc j' := Fin.le_castSucc_iff.mpr h'
        exact le_trans (ih j h'') (hstep j')
      · subst h'
        exact le_rfl

/-- Entries are nondecreasing along a column. -/
lemma col_mono (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (j : Fin (m + 2)) : ∀ i i' : Fin (m + 2), i ≤ i' → A i j ≤ A i' j := by
  have hstep : ∀ i : Fin (m + 1), A (Fin.castSucc i) j ≤ A (Fin.succ i) j := by
    intro i
    rcases hb i j with h | h <;> omega
  intro i i' hii
  revert i
  induction i' using Fin.induction with
  | zero =>
      intro i h
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp h))
      subst hi
      exact le_rfl
  | succ i' ih =>
      intro i h
      rcases lt_or_eq_of_le h with h' | h'
      · have h'' : i ≤ Fin.castSucc i' := Fin.le_castSucc_iff.mpr h'
        exact le_trans (ih i h'') (hstep i')
      · subst h'
        exact le_rfl

/-- Support of a row is a terminal segment. -/
lemma row_supp (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i j : Fin (m + 2)) : A i j ≠ 0 ↔ fstCol A i ≤ (j : ℕ) := by
  constructor
  · intro h; exact fstCol_le_of_ne_zero A i j h
  · intro h
    have hL : fstCol A i < m + 2 := by have := fstCol_le A i; omega
    have h1 : A i ⟨fstCol A i, hL⟩ ≠ 0 := fstCol_spec A i hL
    have h2 : (⟨fstCol A i, hL⟩ : Fin (m + 2)) ≤ j := Fin.le_iff_val_le_val.mpr h
    have h3 := row_mono A hc i _ _ h2
    omega

/-- Support of a column is a terminal segment. -/
lemma col_supp (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (i j : Fin (m + 2)) : A i j ≠ 0 ↔ fstRow A j ≤ (i : ℕ) := by
  constructor
  · intro h; exact fstRow_le_of_ne_zero A i j h
  · intro h
    have hL : fstRow A j < m + 2 := by have := fstRow_le A j; omega
    have h1 : A ⟨fstRow A j, hL⟩ j ≠ 0 := fstRow_spec A j hL
    have h2 : (⟨fstRow A j, hL⟩ : Fin (m + 2)) ≤ i := Fin.le_iff_val_le_val.mpr h
    have h3 := col_mono A hb j _ _ h2
    omega

/-- Number of nonzero entries in row `i`. -/
noncomputable def rsize (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i : Fin (m + 2)) : ℕ :=
  (Finset.univ.filter (fun j : Fin (m + 2) => A i j ≠ 0)).card

/-- Number of nonzero entries in column `j`. -/
noncomputable def csize (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (j : Fin (m + 2)) : ℕ :=
  (Finset.univ.filter (fun i : Fin (m + 2) => A i j ≠ 0)).card

/-- Row depth of a cell: distance from the first nonzero entry of its row. -/
noncomputable def rdep (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i j : Fin (m + 2)) : ℕ :=
  if fstCol A i ≤ (j : ℕ) then (j : ℕ) + 1 - fstCol A i else 0

/-- Column depth of a cell: distance from the first nonzero entry of its column. -/
noncomputable def cdep (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i j : Fin (m + 2)) : ℕ :=
  if fstRow A j ≤ (i : ℕ) then (i : ℕ) + 1 - fstRow A j else 0

lemma rdep_eq_of_le (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) {i j : Fin (m + 2)}
    (h : fstCol A i ≤ (j : ℕ)) : rdep A i j = (j : ℕ) + 1 - fstCol A i := by
  unfold rdep; rw [if_pos h]

lemma rdep_eq_zero_of_lt (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) {i j : Fin (m + 2)}
    (h : (j : ℕ) < fstCol A i) : rdep A i j = 0 := by
  unfold rdep; rw [if_neg (by omega)]

lemma cdep_eq_of_le (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) {i j : Fin (m + 2)}
    (h : fstRow A j ≤ (i : ℕ)) : cdep A i j = (i : ℕ) + 1 - fstRow A j := by
  unfold cdep; rw [if_pos h]

lemma cdep_eq_zero_of_lt (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) {i j : Fin (m + 2)}
    (h : (i : ℕ) < fstRow A j) : cdep A i j = 0 := by
  unfold cdep; rw [if_neg (by omega)]

lemma rdep_le (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i j : Fin (m + 2)) : rdep A i j ≤ m + 2 := by
  unfold rdep
  split
  · have := fstCol_le A i; have := j.isLt; omega
  · exact Nat.zero_le _

lemma cdep_le (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i j : Fin (m + 2)) : cdep A i j ≤ m + 2 := by
  unfold cdep
  split
  · have := fstRow_le A j; have := i.isLt; omega
  · exact Nat.zero_le _

lemma rdep_succ (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) {i : Fin (m + 2)} (j : Fin (m + 1))
    (h : fstCol A i ≤ (Fin.succ j : ℕ)) :
    rdep A i (Fin.succ j) = rdep A i (Fin.castSucc j) + 1 := by
  by_cases h' : fstCol A i ≤ (Fin.castSucc j : ℕ)
  · rw [rdep_eq_of_le A h, rdep_eq_of_le A h']
    simp only [Fin.val_castSucc, Fin.val_succ] at h' ⊢
    omega
  · have hEq : fstCol A i = (Fin.succ j : ℕ) := by
      simp only [Fin.val_castSucc, Fin.val_succ] at h h' ⊢
      omega
    have hlt : ((Fin.castSucc j : Fin (m + 2)) : ℕ) < fstCol A i := by
      simp only [Fin.val_castSucc] at h' ⊢
      omega
    rw [rdep_eq_of_le A h, rdep_eq_zero_of_lt A hlt, hEq]
    simp only [Fin.val_succ]
    omega

lemma cdep_succ (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) {j : Fin (m + 2)} (i : Fin (m + 1))
    (h : fstRow A j ≤ (Fin.succ i : ℕ)) :
    cdep A (Fin.succ i) j = cdep A (Fin.castSucc i) j + 1 := by
  by_cases h' : fstRow A j ≤ (Fin.castSucc i : ℕ)
  · rw [cdep_eq_of_le A h, cdep_eq_of_le A h']
    simp only [Fin.val_castSucc, Fin.val_succ] at h' ⊢
    omega
  · have hEq : fstRow A j = (Fin.succ i : ℕ) := by
      simp only [Fin.val_castSucc, Fin.val_succ] at h h' ⊢
      omega
    have hlt : ((Fin.castSucc i : Fin (m + 2)) : ℕ) < fstRow A j := by
      simp only [Fin.val_castSucc] at h' ⊢
      omega
    rw [cdep_eq_of_le A h, cdep_eq_zero_of_lt A hlt, hEq]
    simp only [Fin.val_succ]
    omega

lemma card_fin_filter_le (n L : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n => L ≤ (j : ℕ))).card = n - L := by
  rw [Finset.card_filter]
  rw [Fin.sum_univ_eq_sum_range (fun t => if L ≤ t then 1 else 0) n]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : L ≤ n
      · rw [if_pos h]; omega
      · rw [if_neg h]; omega

lemma rsize_eq (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i : Fin (m + 2)) : rsize A i = m + 2 - fstCol A i := by
  unfold rsize
  have h1 : (Finset.univ.filter (fun j : Fin (m + 2) => A i j ≠ 0))
      = (Finset.univ.filter (fun j : Fin (m + 2) => fstCol A i ≤ (j : ℕ))) := by
    apply Finset.filter_congr
    intro j _
    exact row_supp A hc i j
  rw [h1, card_fin_filter_le]

lemma csize_eq (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (j : Fin (m + 2)) : csize A j = m + 2 - fstRow A j := by
  unfold csize
  have h1 : (Finset.univ.filter (fun i : Fin (m + 2) => A i j ≠ 0))
      = (Finset.univ.filter (fun i : Fin (m + 2) => fstRow A j ≤ (i : ℕ))) := by
    apply Finset.filter_congr
    intro i _
    exact col_supp A hb i j
  rw [h1, card_fin_filter_le]

lemma le_rdep (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1) :
    ∀ i j : Fin (m + 2), A i j ≤ rdep A i j := by
  intro i
  refine Fin.induction ?zero ?succ
  case zero =>
    by_cases h0 : A i 0 = 0
    · rw [h0]; exact Nat.zero_le _
    · have hval : (i : ℕ) = m + 1 := by
        rcases Nat.lt_or_ge (i : ℕ) (m + 1) with h | h
        · exact absurd (ha i 0 (by simp only [Fin.val_zero, Nat.add_zero]; omega)) h0
        · have := i.isLt; omega
      have hle0 : fstCol A i ≤ ((0 : Fin (m + 2)) : ℕ) := fstCol_le_of_ne_zero A i 0 h0
      have hle0' : fstCol A i ≤ 0 := by simpa using hle0
      have hrdep : rdep A i 0 = 1 := by
        rw [rdep_eq_of_le A hle0]
        simp only [Fin.val_zero]
        omega
      have his : i = Fin.succ (⟨m, m.lt_succ_self⟩ : Fin (m + 1)) := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      have hA1 : A i 0 ≤ 1 := by
        rw [his]
        rcases hb (⟨m, m.lt_succ_self⟩ : Fin (m + 1)) (0 : Fin (m + 2)) with h | h
        · rw [h]
          have hz : A (Fin.castSucc (⟨m, m.lt_succ_self⟩ : Fin (m + 1))) 0 = 0 :=
            ha _ 0 (by simp)
          omega
        · rw [h]
          have hz : A (Fin.castSucc (⟨m, m.lt_succ_self⟩ : Fin (m + 1))) 0 = 0 :=
            ha _ 0 (by simp)
          omega
      rw [hrdep]
      exact hA1
  case succ =>
    intro j ih
    have hstep : A i (Fin.succ j) ≤ A i (Fin.castSucc j) + 1 := by
      rcases hc i j with h | h <;> omega
    by_cases hL : fstCol A i ≤ (Fin.succ j : ℕ)
    · have hrd := rdep_succ A j hL
      omega
    · have hz : A i (Fin.succ j) = 0 := by
        by_contra hne
        exact absurd ((row_supp A hc i (Fin.succ j)).mp hne) hL
      rw [hz]
      exact Nat.zero_le _

lemma le_cdep (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1) :
    ∀ i j : Fin (m + 2), A i j ≤ cdep A i j := by
  intro i j
  revert i
  refine Fin.induction ?zero ?succ
  case zero =>
    by_cases h0 : A 0 j = 0
    · rw [h0]; exact Nat.zero_le _
    · have hval : (j : ℕ) = m + 1 := by
        rcases Nat.lt_or_ge (j : ℕ) (m + 1) with h | h
        · exact absurd (ha 0 j (by simp only [Fin.val_zero, Nat.zero_add]; omega)) h0
        · have := j.isLt; omega
      have hle0 : fstRow A j ≤ ((0 : Fin (m + 2)) : ℕ) := fstRow_le_of_ne_zero A 0 j h0
      have hle0' : fstRow A j ≤ 0 := by simpa using hle0
      have hcdep : cdep A 0 j = 1 := by
        rw [cdep_eq_of_le A hle0]
        simp only [Fin.val_zero]
        omega
      have hjs : j = Fin.succ (⟨m, m.lt_succ_self⟩ : Fin (m + 1)) := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      have hA1 : A 0 j ≤ 1 := by
        rw [hjs]
        rcases hc (0 : Fin (m + 2)) (⟨m, m.lt_succ_self⟩ : Fin (m + 1)) with h | h
        · rw [h]
          have hz : A 0 (Fin.castSucc (⟨m, m.lt_succ_self⟩ : Fin (m + 1))) = 0 :=
            ha _ _ (by simp)
          omega
        · rw [h]
          have hz : A 0 (Fin.castSucc (⟨m, m.lt_succ_self⟩ : Fin (m + 1))) = 0 :=
            ha _ _ (by simp)
          omega
      rw [hcdep]
      exact hA1
  case succ =>
    intro i ih
    have hstep : A (Fin.succ i) j ≤ A (Fin.castSucc i) j + 1 := by
      rcases hb i j with h | h <;> omega
    by_cases hL : fstRow A j ≤ (Fin.succ i : ℕ)
    · have hrd := cdep_succ A i hL
      omega
    · have hz : A (Fin.succ i) j = 0 := by
        by_contra hne
        exact absurd ((col_supp A hb (Fin.succ i) j).mp hne) hL
      rw [hz]
      exact Nat.zero_le _

lemma two_mul_sum_range_sub (n L : ℕ) :
    2 * (∑ t ∈ Finset.range n, (if L ≤ t then t + 1 - L else 0)) = (n - L) * (n - L + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      by_cases h : L ≤ n
      · rw [if_pos h]
        have e1 : n + 1 - L = (n - L) + 1 := by omega
        rw [e1]
        ring
      · rw [if_neg h]
        have h2 : n + 1 - L = 0 := by omega
        have h3 : n - L = 0 := by omega
        rw [h2, h3]

lemma sum_rdep (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i : Fin (m + 2)) :
    2 * (∑ j : Fin (m + 2), rdep A i j) = rsize A i * (rsize A i + 1) := by
  have h1 : (∑ j : Fin (m + 2), rdep A i j)
      = ∑ t ∈ Finset.range (m + 2),
          (if fstCol A i ≤ t then t + 1 - fstCol A i else 0) :=
    Fin.sum_univ_eq_sum_range (fun t => if fstCol A i ≤ t then t + 1 - fstCol A i else 0) (m + 2)
  rw [h1, two_mul_sum_range_sub, rsize_eq A hc i]

lemma sum_cdep (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (j : Fin (m + 2)) :
    2 * (∑ i : Fin (m + 2), cdep A i j) = csize A j * (csize A j + 1) := by
  have h1 : (∑ i : Fin (m + 2), cdep A i j)
      = ∑ t ∈ Finset.range (m + 2),
          (if fstRow A j ≤ t then t + 1 - fstRow A j else 0) :=
    Fin.sum_univ_eq_sum_range (fun t => if fstRow A j ≤ t then t + 1 - fstRow A j else 0) (m + 2)
  rw [h1, two_mul_sum_range_sub, csize_eq A hb j]


/-- Cardinality of a finite interval of `Fin n`. -/
lemma card_fin_filter_between (n L i : ℕ) (hi : i < n) :
    ((Finset.univ : Finset (Fin n)).filter (fun s : Fin n => L ≤ (s : ℕ) ∧ (s : ℕ) ≤ i)).card
      = if L ≤ i then i + 1 - L else 0 := by
  by_cases h : L ≤ i
  · rw [if_pos h]
    have hset : (Finset.univ.filter (fun s : Fin n => L ≤ (s : ℕ) ∧ (s : ℕ) ≤ i))
        = (Finset.univ.filter (fun s : Fin n => L ≤ (s : ℕ)))
          \ (Finset.univ.filter (fun s : Fin n => i < (s : ℕ))) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      omega
    rw [hset, Finset.card_sdiff]
    have hsub : (Finset.univ.filter (fun s : Fin n => i < (s : ℕ)))
        ⊆ (Finset.univ.filter (fun s : Fin n => L ≤ (s : ℕ))) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      omega
    rw [Finset.inter_eq_left.mpr hsub]
    have hB : ((Finset.univ : Finset (Fin n)).filter (fun s : Fin n => i < (s : ℕ))).card
        = n - (i + 1) := by
      have h2 := card_fin_filter_le n (i + 1)
      rwa [show (Finset.univ.filter (fun s : Fin n => i + 1 ≤ (s : ℕ)))
          = (Finset.univ.filter (fun s : Fin n => i < (s : ℕ))) from by
        apply Finset.filter_congr
        intro s _
        omega] at h2
    rw [card_fin_filter_le n L, hB]
    omega
  · rw [if_neg h]
    have hempty : (Finset.univ.filter (fun s : Fin n => L ≤ (s : ℕ) ∧ (s : ℕ) ≤ i)).card = 0 := by
      rw [Finset.card_filter]
      apply Finset.sum_eq_zero
      intro s _
      have hs : ¬(L ≤ (s : ℕ) ∧ (s : ℕ) ≤ i) := by omega
      simp [hs]
    rw [hempty]

/-- `cdep` counts the rows between the first nonzero row of the column and row `i`. -/
lemma cdep_eq_card (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i j : Fin (m + 2)) :
    cdep A i j = ((Finset.univ : Finset (Fin (m + 2))).filter
      (fun s : Fin (m + 2) => fstRow A j ≤ (s : ℕ) ∧ (s : ℕ) ≤ (i : ℕ))).card := by
  unfold cdep
  split
  · rename_i h
    rw [card_fin_filter_between (m + 2) (fstRow A j) (i : ℕ) i.isLt, if_pos h]
  · rename_i h
    rw [card_fin_filter_between (m + 2) (fstRow A j) (i : ℕ) i.isLt, if_neg h]

/-- Row sum of `cdep`, expressed as a sum of row sizes. -/
lemma sum_cdep_row (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (i : Fin (m + 2)) :
    ∑ j : Fin (m + 2), cdep A i j
      = ∑ s : Fin (m + 2), (if (s : ℕ) ≤ (i : ℕ) then rsize A s else 0) := by
  have hcell : ∀ j : Fin (m + 2), cdep A i j
      = ∑ s : Fin (m + 2), (if fstRow A j ≤ (s : ℕ) ∧ (s : ℕ) ≤ (i : ℕ) then 1 else 0) := by
    intro j
    rw [cdep_eq_card A i j, Finset.card_filter]
  calc ∑ j : Fin (m + 2), cdep A i j
      = ∑ j : Fin (m + 2), ∑ s : Fin (m + 2),
          (if fstRow A j ≤ (s : ℕ) ∧ (s : ℕ) ≤ (i : ℕ) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        exact hcell j
    _ = ∑ s : Fin (m + 2), ∑ j : Fin (m + 2),
          (if fstRow A j ≤ (s : ℕ) ∧ (s : ℕ) ≤ (i : ℕ) then 1 else 0) := Finset.sum_comm
    _ = ∑ s : Fin (m + 2), ∑ j : Fin (m + 2),
          (if (s : ℕ) ≤ (i : ℕ) then 1 else 0) * (if fstRow A j ≤ (s : ℕ) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro j _
        by_cases h1 : (s : ℕ) ≤ (i : ℕ) <;> by_cases h2 : fstRow A j ≤ (s : ℕ) <;>
          simp [h1, h2]
    _ = ∑ s : Fin (m + 2),
          (∑ j : Fin (m + 2), (if fstRow A j ≤ (s : ℕ) then 1 else 0))
            * (if (s : ℕ) ≤ (i : ℕ) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ s : Fin (m + 2), rsize A s * (if (s : ℕ) ≤ (i : ℕ) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        congr 1
        rw [← Finset.card_filter]
        unfold rsize
        congr 1
        apply Finset.filter_congr
        intro j _
        exact (col_supp A hb s j).symm
    _ = ∑ s : Fin (m + 2), (if (s : ℕ) ≤ (i : ℕ) then rsize A s else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : (s : ℕ) ≤ (i : ℕ) <;> simp [h]

/-- Extend row sizes to a function on `ℕ`. -/
noncomputable def rowExt (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (t : ℕ) : ℕ :=
  if h : t < m + 2 then rsize A ⟨t, h⟩ else 0

lemma rowExt_eq (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) {t : ℕ} (h : t < m + 2) :
    rowExt A t = rsize A ⟨t, h⟩ := by
  unfold rowExt
  rw [dif_pos h]

lemma sum_range_ite_le (g : ℕ → ℕ) (n i : ℕ) (hi : i < n) :
    (∑ t ∈ Finset.range n, (if t ≤ i then g t else 0)) = ∑ t ∈ Finset.range (i + 1), g t := by
  rw [← Finset.sum_filter]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Row sum of `cdep` in range form. -/
lemma sum_cdep_row' (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (i : Fin (m + 2)) :
    ∑ j : Fin (m + 2), cdep A i j = ∑ s ∈ Finset.range ((i : ℕ) + 1), rowExt A s := by
  have h1 : (∑ s : Fin (m + 2), (if (s : ℕ) ≤ (i : ℕ) then rsize A s else 0))
      = ∑ t ∈ Finset.range (m + 2), (if t ≤ (i : ℕ) then rowExt A t else 0) := by
    rw [Finset.sum_fin_eq_sum_range
      (fun s : Fin (m + 2) => (if (s : ℕ) ≤ (i : ℕ) then rsize A s else 0))]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' : t < m + 2 := Finset.mem_range.mp ht
    rw [dif_pos ht']
    by_cases h : t ≤ (i : ℕ)
    · rw [if_pos h, if_pos h]
      exact (rowExt_eq A ht').symm
    · rw [if_neg h, if_neg h]
  rw [sum_cdep_row A hb i, h1, sum_range_ite_le (rowExt A) (m + 2) (i : ℕ) i.isLt]

/-- Swapping a double sum over a triangular region. -/
lemma sum_sum_range_le (g : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ s ∈ Finset.range (i + 1), g s)
      = ∑ s ∈ Finset.range n, (n - s) * g s := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ g n,
        Finset.sum_range_succ (fun s => (n + 1 - s) * g s) n]
      have h1 : (∑ s ∈ Finset.range n, (n + 1 - s) * g s)
          = ∑ s ∈ Finset.range n, ((n - s) * g s + g s) := by
        apply Finset.sum_congr rfl
        intro s hs
        have hs' := Finset.mem_range.mp hs
        have h2 : n + 1 - s = (n - s) + 1 := by omega
        rw [h2, add_mul, one_mul]
      rw [h1, Finset.sum_add_distrib]
      have h3 : (n + 1 - n) * g n = g n := by simp
      rw [h3]
      ring



/-- First column index that is nonzero in row `i` is at least `m+1-i`. -/
lemma fstCol_ge (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (i : Fin (m + 2)) : m + 1 - (i : ℕ) ≤ fstCol A i := by
  by_cases hi : fstCol A i < m + 2
  · have h1 : A i ⟨fstCol A i, hi⟩ ≠ 0 := fstCol_spec A i hi
    by_contra hcon
    have h2 : (i : ℕ) + fstCol A i ≤ m := by omega
    exact h1 (ha i ⟨fstCol A i, hi⟩ h2)
  · have h2 := fstCol_le A i
    omega

lemma rsize_le (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i : Fin (m + 2)) : rsize A i ≤ (i : ℕ) + 1 := by
  rw [rsize_eq A hc i]
  have h1 := fstCol_ge A ha i
  have h2 := fstCol_le A i
  omega

/-- The first nonzero column index is antitone in the row index. -/
lemma fstCol_anti (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    {i i' : Fin (m + 2)} (h : i ≤ i') : fstCol A i' ≤ fstCol A i := by
  by_cases hi : fstCol A i < m + 2
  · have h1 : A i ⟨fstCol A i, hi⟩ ≠ 0 := fstCol_spec A i hi
    have h2 : A i' ⟨fstCol A i, hi⟩ ≠ 0 := by
      intro hz
      have h3 := col_mono A hb ⟨fstCol A i, hi⟩ i i' h
      omega
    exact fstCol_le_of_ne_zero A i' _ h2
  · have h2 := fstCol_le A i'
    have h3 := fstCol_le A i
    omega

/-- Row sizes are nondecreasing in the row index. -/
lemma rsize_mono (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    {i i' : Fin (m + 2)} (h : i ≤ i') : rsize A i ≤ rsize A i' := by
  rw [rsize_eq A hc i, rsize_eq A hc i']
  have h1 := fstCol_anti A hb h
  omega

lemma rowExt_le (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (t : ℕ) : rowExt A t ≤ t + 1 := by
  unfold rowExt
  split
  · rename_i h
    exact rsize_le A ha hc ⟨t, h⟩
  · omega

lemma rowExt_mono (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (t : ℕ) (h : t + 1 < m + 2) : rowExt A t ≤ rowExt A (t + 1) := by
  have h1 : t < m + 2 := by omega
  rw [rowExt_eq A h1, rowExt_eq A h]
  exact rsize_mono A hb hc (Fin.le_iff_val_le_val.mpr (by simp))

lemma sum_rowExt_eq (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) :
    (∑ t ∈ Finset.range (m + 2), rowExt A t) = ∑ i : Fin (m + 2), rsize A i := by
  rw [Finset.sum_fin_eq_sum_range (fun i : Fin (m + 2) => rsize A i)]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  rw [rowExt_eq A ht', dif_pos ht']

lemma sum_rsize_eq_card (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) :
    (∑ i : Fin (m + 2), rsize A i) = #{p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0} := by
  have h1 : (∑ i : Fin (m + 2), rsize A i)
      = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (if A i j ≠ 0 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold rsize
    rw [Finset.card_filter]
  have h2 : (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (if A i j ≠ 0 then 1 else 0))
      = ∑ p : Fin (m + 2) × Fin (m + 2), (if A p.1 p.2 ≠ 0 then 1 else 0) := by
    have h3 := Finset.sum_product (Finset.univ : Finset (Fin (m + 2)))
      (Finset.univ : Finset (Fin (m + 2)))
      (fun p : Fin (m + 2) × Fin (m + 2) => if A p.1 p.2 ≠ 0 then 1 else 0)
    simpa using h3.symm
  rw [h1, h2, ← Finset.card_filter]

/-- Sum of the entrywise minimum of the two depth bounds. -/
noncomputable def wsum (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) : ℕ :=
  ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), min (rdep A i j) (cdep A i j)

lemma sum_le_wsum (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1) :
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j) ≤ wsum A := by
  unfold wsum
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact le_min (le_rdep A ha hb hc i j) (le_cdep A ha hb hc i j)

/-- Double sum of `cdep` equals the row-size weighted bound. -/
lemma sum_cdep_eq (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1) :
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), cdep A i j)
      = ∑ t ∈ Finset.range (m + 2), (m + 2 - t) * rowExt A t := by
  have h1 : (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), cdep A i j)
      = ∑ i : Fin (m + 2), ∑ s ∈ Finset.range ((i : ℕ) + 1), rowExt A s :=
    Finset.sum_congr rfl (fun i _ => sum_cdep_row' A hb i)
  have h2 : (∑ i : Fin (m + 2), ∑ s ∈ Finset.range ((i : ℕ) + 1), rowExt A s)
      = ∑ t ∈ Finset.range (m + 2), ∑ s ∈ Finset.range (t + 1), rowExt A s := by
    rw [Finset.sum_fin_eq_sum_range
      (fun i : Fin (m + 2) => ∑ s ∈ Finset.range ((i : ℕ) + 1), rowExt A s)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [dif_pos (Finset.mem_range.mp ht)]
  rw [h1, h2, sum_sum_range_le (rowExt A) (m + 2)]

lemma wsum_le_rb1 (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨ A (Fin.succ i) j = A (Fin.castSucc i) j + 1) :
    wsum A ≤ ∑ t ∈ Finset.range (m + 2), (m + 2 - t) * rowExt A t := by
  unfold wsum
  calc ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), min (rdep A i j) (cdep A i j)
      ≤ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), cdep A i j := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact min_le_right _ _
    _ = ∑ t ∈ Finset.range (m + 2), (m + 2 - t) * rowExt A t := sum_cdep_eq A hb

lemma two_mul_wsum_le (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨ A i (Fin.succ j) = A i (Fin.castSucc j) + 1) :
    2 * wsum A ≤ ∑ t ∈ Finset.range (m + 2), rowExt A t * (rowExt A t + 1) := by
  have hle : wsum A ≤ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), rdep A i j := by
    unfold wsum
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact min_le_left _ _
  have h2 : 2 * (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), rdep A i j)
      = ∑ i : Fin (m + 2), rsize A i * (rsize A i + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact sum_rdep A hc i
  have h3 : (∑ i : Fin (m + 2), rsize A i * (rsize A i + 1))
      = ∑ t ∈ Finset.range (m + 2), rowExt A t * (rowExt A t + 1) := by
    rw [Finset.sum_fin_eq_sum_range (fun i : Fin (m + 2) => rsize A i * (rsize A i + 1))]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    rw [dif_pos ht', rowExt_eq A ht']
  calc 2 * wsum A ≤ 2 * (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), rdep A i j) :=
        Nat.mul_le_mul_left 2 hle
    _ = ∑ i : Fin (m + 2), rsize A i * (rsize A i + 1) := h2
    _ = ∑ t ∈ Finset.range (m + 2), rowExt A t * (rowExt A t + 1) := h3


lemma two_mul_sum_range_add (n : ℕ) : 2 * (∑ i ∈ Finset.range n, i) + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      nlinarith [ih]

lemma two_mul_sum_range_id (n : ℕ) : 2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) := by
  have h := two_mul_sum_range_add n
  have h2 : n * (n - 1) = n * n - n := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

lemma sum_range_sub_self (m : ℕ) :
    ∑ j ∈ Finset.range m, (m - j) = ∑ t ∈ Finset.range (m + 1), t := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : ∀ j ∈ Finset.range m, (m + 1 - j) = (m - j) + 1 := by
        intro j hj
        have := Finset.mem_range.mp hj
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ih]
      simp only [smul_eq_mul, mul_one]
      omega

/-- Along a sequence whose steps grow by at most one, values are bounded below. -/
lemma c_gap (c : ℕ → ℕ) (n : ℕ) (h2 : ∀ i, i + 1 ≤ n → c (i + 1) ≤ c i + 1) :
    ∀ i j, i ≤ j → j ≤ n → c j ≤ c i + (j - i) := by
  intro i j
  induction j with
  | zero =>
      intro hij _
      have h0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst h0
      simp
  | succ j ih =>
      intro hij hj
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · have hij' : i ≤ j := by omega
        have hj' : j ≤ n := by omega
        have h1 := ih hij' hj'
        have h3 := h2 j (by omega)
        omega
      · have hji : j + 1 = i := by omega
        subst hji
        simp

lemma sum_range_sub_le (n h : ℕ) (hle : h ≤ n + 1) :
    h * (h - 1) ≤ 2 * (∑ i ∈ Finset.range n, (h - (n - i))) := by
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · rw [h0]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have h1 : (∑ i ∈ Finset.range n, ((k + 1) - (n - i))) = ∑ j ∈ Finset.range n, (k - j) := by
      rw [← Finset.sum_range_reflect (fun j => k - j) n]
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      omega
    rw [h1, Nat.add_sub_cancel]
    have h2 : (∑ j ∈ Finset.range k, (k - j)) ≤ ∑ j ∈ Finset.range n, (k - j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j _ _
        exact Nat.zero_le _
    have h3 : (∑ j ∈ Finset.range k, (k - j)) = ∑ t ∈ Finset.range (k + 1), t :=
      sum_range_sub_self k
    have h4 : 2 * (∑ t ∈ Finset.range (k + 1), t) = (k + 1) * k := by
      have h5 := two_mul_sum_range_id (k + 1)
      rw [Nat.add_sub_cancel] at h5
      exact h5
    omega

lemma c_lemma_step (n : ℕ) (c : ℕ → ℕ)
    (h1 : ∀ i, c i ≤ i + 1) (h2 : ∀ i, i + 1 ≤ n → c (i + 1) ≤ c i + 1) :
    3 * (c n) ^ 2 ≤ 2 * (∑ i ∈ Finset.range n, c i) + (2 * n + 3) * c n := by
  have hle : c n ≤ n + 1 := h1 n
  have hB : c n * (c n - 1) ≤ 2 * (∑ i ∈ Finset.range n, c i) := by
    have hsub : ∀ i ∈ Finset.range n, c n - (n - i) ≤ c i := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hg := c_gap c n h2 i n (by omega) (by omega)
      omega
    have hsum : (∑ i ∈ Finset.range n, (c n - (n - i))) ≤ ∑ i ∈ Finset.range n, c i :=
      Finset.sum_le_sum hsub
    have hle2 := sum_range_sub_le n (c n) hle
    omega
  have hstep : 3 * (c n) ^ 2 ≤ c n * (c n - 1) + (2 * n + 3) * c n := by
    rcases Nat.eq_zero_or_pos (c n) with h0 | h0
    · rw [h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, c n = k + 1 := ⟨c n - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      nlinarith [hle]
  omega

lemma c_lemma (n : ℕ) (c : ℕ → ℕ)
    (h1 : ∀ i, c i ≤ i + 1) (h2 : ∀ i, i + 1 < n → c (i + 1) ≤ c i + 1) :
    3 * (∑ i ∈ Finset.range n, (c i) ^ 2) ≤ (2 * n + 1) * (∑ i ∈ Finset.range n, c i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep : 3 * (c n) ^ 2 ≤ 2 * (∑ i ∈ Finset.range n, c i) + (2 * n + 3) * c n :=
        c_lemma_step n c h1 (fun i hi => h2 i (by omega))
      have ih' := ih (fun i hi => h2 i (by omega))
      nlinarith [ih', hstep]

lemma telescope (n : ℕ) :
    (∑ i ∈ Finset.range n, (((i : ℤ) + 1) * (2 * (n : ℤ) - 3 * (i : ℤ) - 2))) = 0 := by
  set g : ℕ → ℤ := fun j => -((j : ℤ)) ^ 3 + ((n : ℤ) - 1) * ((j : ℤ)) ^ 2 + (n : ℤ) * (j : ℤ) with hg
  have h : ∀ i : ℕ, (((i : ℤ) + 1) * (2 * (n : ℤ) - 3 * (i : ℤ) - 2)) = g (i + 1) - g i := by
    intro i
    simp only [hg]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_range_sub]
  simp only [hg]
  ring


lemma arith (n : ℕ) (M : ℕ → ℕ) (h1 : ∀ i, M i ≤ i + 1)
    (h2 : ∀ i, i + 1 < n → M i ≤ M (i + 1)) :
    6 * (∑ i ∈ Finset.range n, (n - i) * M i) + 3 * (∑ i ∈ Finset.range n, M i * (M i + 1))
      ≤ 4 * (n + 2) * (∑ i ∈ Finset.range n, M i) := by
  set c : ℕ → ℕ := fun i => i + 1 - M i with hc
  have hc1 : ∀ i, c i ≤ i + 1 := by
    intro i
    simp only [hc]
    exact Nat.sub_le _ _
  have hc2 : ∀ i, i + 1 < n → c (i + 1) ≤ c i + 1 := by
    intro i hi
    have h := h2 i hi
    simp only [hc]
    omega
  have hclem := c_lemma n c hc1 hc2
  have hident : ∀ i ∈ Finset.range n,
      (6 * ((n : ℤ) - (i : ℤ)) * (M i : ℤ) + 3 * (M i : ℤ) * ((M i : ℤ) + 1)
        - 4 * ((n : ℤ) + 2) * (M i : ℤ))
        = 3 * ((c i : ℤ)) ^ 2 - (2 * (n : ℤ) + 1) * (c i : ℤ)
          + (((i : ℤ) + 1) * (2 * (n : ℤ) - 3 * (i : ℤ) - 2)) := by
    intro i _
    have hci : (c i : ℤ) = (i : ℤ) + 1 - (M i : ℤ) := by
      simp only [hc]
      have := h1 i
      omega
    rw [hci]
    ring
  have hsum : (∑ i ∈ Finset.range n, (6 * ((n : ℤ) - (i : ℤ)) * (M i : ℤ) + 3 * (M i : ℤ) * ((M i : ℤ) + 1)
      - 4 * ((n : ℤ) + 2) * (M i : ℤ))) ≤ 0 := by
    rw [Finset.sum_congr rfl hident, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, telescope]
    have hz : (3 : ℤ) * ((∑ i ∈ Finset.range n, (c i) ^ 2 : ℕ) : ℤ)
        ≤ ((2 * n + 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range n, c i : ℕ) : ℤ) := by
      exact_mod_cast hclem
    have hcast1 : (∑ i ∈ Finset.range n, ((c i : ℤ)) ^ 2)
        = ((∑ i ∈ Finset.range n, (c i) ^ 2 : ℕ) : ℤ) := by
      push_cast
      rfl
    have hcast2 : (∑ i ∈ Finset.range n, (c i : ℤ))
        = ((∑ i ∈ Finset.range n, c i : ℕ) : ℤ) := by
      push_cast
      rfl
    have hcast3 : (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast1, hcast2, hcast3]
    linarith [hz]
  have hS1 : ((∑ i ∈ Finset.range n, (n - i) * M i : ℕ) : ℤ)
      = ∑ i ∈ Finset.range n, ((n : ℤ) - (i : ℤ)) * (M i : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hni : ((n : ℤ) - (i : ℤ)) = ((n - i : ℕ) : ℤ) := by omega
    rw [hni]
    push_cast
    ring
  have hS2 : ((∑ i ∈ Finset.range n, M i * (M i + 1) : ℕ) : ℤ)
      = ∑ i ∈ Finset.range n, (M i : ℤ) * ((M i : ℤ) + 1) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hS0 : ((∑ i ∈ Finset.range n, M i : ℕ) : ℤ)
      = ∑ i ∈ Finset.range n, (M i : ℤ) := by
    rw [Nat.cast_sum]
  have hgoalZ : 6 * ((∑ i ∈ Finset.range n, (n - i) * M i : ℕ) : ℤ)
      + 3 * ((∑ i ∈ Finset.range n, M i * (M i + 1) : ℕ) : ℤ)
      - 4 * ((n : ℤ) + 2) * ((∑ i ∈ Finset.range n, M i : ℕ) : ℤ) ≤ 0 := by
    rw [hS1, hS2, hS0]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [show (∑ i ∈ Finset.range n, (6 * (((n : ℤ) - (i : ℤ)) * (M i : ℤ))
          + 3 * ((M i : ℤ) * ((M i : ℤ) + 1)) - 4 * ((n : ℤ) + 2) * (M i : ℤ)))
        = (∑ i ∈ Finset.range n, (6 * ((n : ℤ) - (i : ℤ)) * (M i : ℤ) + 3 * (M i : ℤ) * ((M i : ℤ) + 1)
          - 4 * ((n : ℤ) + 2) * (M i : ℤ))) from by
      apply Finset.sum_congr rfl
      intro i _
      ring]
    exact hsum
  have h4 : (4 : ℤ) * ((n : ℤ) + 2) * ((∑ i ∈ Finset.range n, M i : ℕ) : ℤ)
      = ((4 * (n + 2) * (∑ i ∈ Finset.range n, M i) : ℕ) : ℤ) := by
    push_cast
    ring
  have hgoalZ' : (6 * (∑ i ∈ Finset.range n, (n - i) * M i : ℕ) : ℤ)
      + 3 * (∑ i ∈ Finset.range n, M i * (M i + 1) : ℕ)
      ≤ ((4 * (n + 2) * (∑ i ∈ Finset.range n, M i) : ℕ) : ℤ) := by
    rw [← h4]
    linarith [hgoalZ]
  exact_mod_cast hgoalZ'


end Submission.Helpers
