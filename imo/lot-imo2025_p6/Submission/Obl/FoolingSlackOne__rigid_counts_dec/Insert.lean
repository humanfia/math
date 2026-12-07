import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Insertion and update lemmas for monotone chains

Bookkeeping lemmas used by `Submission.FoolingSlackOne.rigid_counts_dec`:

* `card_filter_val_lt`, `card_filter_val_le`: the initial (final) segment of `Fin L`
  cut out by an index bound has the expected cardinality.
* `strictMono_insertNth`, `strictAnti_insertNth`: `Fin.insertNth` of a value that sits in
  the right place of a strictly monotone sequence is again strictly monotone.
* `strictMono_update`, `strictAnti_update`: replacing one entry of a strictly monotone
  sequence by a value that sits in the right place keeps it strictly monotone.
* `inc_chain_insertNth`, `dec_chain_insertNth`, `inc_chain_update`, `dec_chain_update`:
  the corresponding statements for the rows and columns of a chain.
-/

namespace Submission.Obl.FoolingSlackOne__rigid_counts_dec

open Finset

/-! ## Cardinalities of index segments -/

lemma card_filter_val_lt (L m : ℕ) (hm : m ≤ L) :
    (univ.filter (fun i : Fin L => i.val < m)).card = m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hlt
  · simp
  · have h : (univ.filter (fun i : Fin L => i.val < m)) = Finset.Iio (⟨m, hlt⟩ : Fin L) := by
      ext i
      simp [Finset.mem_Iio, Fin.lt_def]
    rw [h, Fin.card_Iio]

lemma card_filter_val_le (L m : ℕ) (hm : m ≤ L) :
    (univ.filter (fun i : Fin L => m ≤ i.val)).card = L - m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hlt
  · simp
  · have h : (univ.filter (fun i : Fin L => m ≤ i.val)) =
        univ \ Finset.Iio (⟨m, hlt⟩ : Fin L) := by
      ext i
      simp [Finset.mem_Iio, Fin.lt_def]
    rw [h, Finset.card_sdiff]
    simp [Fin.card_Iio]

/-! ## `Fin.insertNth` preserves strict monotonicity -/

lemma strictMono_insertNth {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    {k : Fin (m + 1)} {y : Fin n}
    (hleft : ∀ i : Fin m, i.val < k.val → f i < y)
    (hright : ∀ i : Fin m, k.val ≤ i.val → y < f i) :
    StrictMono (Fin.insertNth k y f) := by
  intro a b hab
  rcases Fin.eq_self_or_eq_succAbove k a with ha | ⟨ia, ha⟩
  · rw [ha] at hab ⊢
    rcases Fin.eq_self_or_eq_succAbove k b with hb | ⟨ib, hb⟩
    · rw [hb] at hab
      exact absurd hab (lt_irrefl k)
    · rw [hb] at hab ⊢
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      apply hright
      have hle : k ≤ ib.castSucc := by
        by_contra h
        rw [not_le] at h
        rw [Fin.succAbove_of_castSucc_lt _ _ h] at hab
        exact absurd hab (not_lt.mpr (le_of_lt h))
      simpa [Fin.le_def] using hle
  · rw [ha] at hab ⊢
    rcases Fin.eq_self_or_eq_succAbove k b with hb | ⟨ib, hb⟩
    · rw [hb] at hab ⊢
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      apply hleft
      have h := (Fin.succAbove_lt_iff k ia).mp hab
      simpa [Fin.lt_def] using h
    · rw [hb] at hab ⊢
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hf (Fin.succAbove_lt_succAbove_iff.mp hab)

lemma strictAnti_insertNth {m n : ℕ} {f : Fin m → Fin n} (hf : StrictAnti f)
    {k : Fin (m + 1)} {y : Fin n}
    (hleft : ∀ i : Fin m, i.val < k.val → y < f i)
    (hright : ∀ i : Fin m, k.val ≤ i.val → f i < y) :
    StrictAnti (Fin.insertNth k y f) := by
  intro a b hab
  rcases Fin.eq_self_or_eq_succAbove k b with hb | ⟨ib, hb⟩
  · rw [hb] at hab ⊢
    rcases Fin.eq_self_or_eq_succAbove k a with ha | ⟨ia, ha⟩
    · rw [ha] at hab
      exact absurd hab (lt_irrefl k)
    · rw [ha] at hab ⊢
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      apply hleft
      have h := (Fin.succAbove_lt_iff k ia).mp hab
      simpa [Fin.lt_def] using h
  · rw [hb] at hab ⊢
    rcases Fin.eq_self_or_eq_succAbove k a with ha | ⟨ia, ha⟩
    · rw [ha] at hab ⊢
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      apply hright
      have hle : k ≤ ib.castSucc := by
        by_contra h
        rw [not_le] at h
        rw [Fin.succAbove_of_castSucc_lt _ _ h] at hab
        exact absurd hab (not_lt.mpr (le_of_lt h))
      simpa [Fin.le_def] using hle
    · rw [ha] at hab ⊢
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hf (Fin.succAbove_lt_succAbove_iff.mp hab)

/-! ## `Function.update` preserves strict monotonicity -/

lemma strictMono_update {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    {k : Fin m} {y : Fin n}
    (hleft : ∀ i : Fin m, i < k → f i < y)
    (hright : ∀ i : Fin m, k < i → y < f i) :
    StrictMono (Function.update f k y) := by
  intro a b hab
  rcases eq_or_ne b k with hb | hb
  · rw [hb] at hab ⊢
    rw [Function.update_self, Function.update_of_ne (ne_of_lt hab)]
    exact hleft a hab
  · rcases eq_or_ne a k with ha | ha
    · rw [ha] at hab ⊢
      rw [Function.update_self, Function.update_of_ne (ne_of_gt hab)]
      exact hright b hab
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]
      exact hf hab

lemma strictAnti_update {m n : ℕ} {f : Fin m → Fin n} (hf : StrictAnti f)
    {k : Fin m} {y : Fin n}
    (hleft : ∀ i : Fin m, i < k → y < f i)
    (hright : ∀ i : Fin m, k < i → f i < y) :
    StrictAnti (Function.update f k y) := by
  intro a b hab
  rcases eq_or_ne b k with hb | hb
  · rw [hb] at hab ⊢
    rw [Function.update_self, Function.update_of_ne (ne_of_lt hab)]
    exact hleft a hab
  · rcases eq_or_ne a k with ha | ha
    · rw [ha] at hab ⊢
      rw [Function.update_self, Function.update_of_ne (ne_of_gt hab)]
      exact hright b hab
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]
      exact hf hab

/-! ## Chain-level statements -/

/-- Inserting a cell between the `k`-th and the next cell of an increasing chain,
at the right place, gives an increasing chain of length `L + 1`. -/
lemma inc_chain_insertNth {n L : ℕ} {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {k : Fin (L + 1)} {ry cy : Fin n}
    (hr_left : ∀ i : Fin L, i.val < k.val → row i < ry)
    (hr_right : ∀ i : Fin L, k.val ≤ i.val → ry < row i)
    (hc_left : ∀ i : Fin L, i.val < k.val → col i < cy)
    (hc_right : ∀ i : Fin L, k.val ≤ i.val → cy < col i) :
    (∀ i j : Fin (L + 1), i < j →
        Fin.insertNth (α := fun _ => Fin n) k ry row i <
          Fin.insertNth (α := fun _ => Fin n) k ry row j) ∧
    (∀ i j : Fin (L + 1), i < j →
        Fin.insertNth (α := fun _ => Fin n) k cy col i <
          Fin.insertNth (α := fun _ => Fin n) k cy col j) :=
  ⟨strictMono_insertNth hrow hr_left hr_right,
   strictMono_insertNth hcol hc_left hc_right⟩

/-- Inserting a cell between the `k`-th and the next cell of a decreasing chain,
at the right place, gives a decreasing chain of length `D + 1`. -/
lemma dec_chain_insertNth {n D : ℕ} {row col : Fin D → Fin n}
    (hrow : ∀ i j : Fin D, i < j → row i < row j)
    (hcol : ∀ i j : Fin D, i < j → col j < col i)
    {k : Fin (D + 1)} {ry cy : Fin n}
    (hr_left : ∀ i : Fin D, i.val < k.val → row i < ry)
    (hr_right : ∀ i : Fin D, k.val ≤ i.val → ry < row i)
    (hc_left : ∀ i : Fin D, i.val < k.val → cy < col i)
    (hc_right : ∀ i : Fin D, k.val ≤ i.val → col i < cy) :
    (∀ i j : Fin (D + 1), i < j →
        Fin.insertNth (α := fun _ => Fin n) k ry row i <
          Fin.insertNth (α := fun _ => Fin n) k ry row j) ∧
    (∀ i j : Fin (D + 1), i < j →
        Fin.insertNth (α := fun _ => Fin n) k cy col i >
          Fin.insertNth (α := fun _ => Fin n) k cy col j) :=
  ⟨strictMono_insertNth hrow hr_left hr_right,
   strictAnti_insertNth hcol hc_left hc_right⟩

/-- Replacing the `k`-th cell of an increasing chain by a cell that sits in the right
place gives an increasing chain of the same length. -/
lemma inc_chain_update {n L : ℕ} {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {k : Fin L} {ry cy : Fin n}
    (hr_left : ∀ i : Fin L, i < k → row i < ry)
    (hr_right : ∀ i : Fin L, k < i → ry < row i)
    (hc_left : ∀ i : Fin L, i < k → col i < cy)
    (hc_right : ∀ i : Fin L, k < i → cy < col i) :
    (∀ i j : Fin L, i < j → Function.update row k ry i < Function.update row k ry j) ∧
    (∀ i j : Fin L, i < j → Function.update col k cy i < Function.update col k cy j) :=
  ⟨strictMono_update hrow hr_left hr_right,
   strictMono_update hcol hc_left hc_right⟩

/-- Replacing the `k`-th cell of a decreasing chain by a cell that sits in the right
place gives a decreasing chain of the same length. -/
lemma dec_chain_update {n D : ℕ} {row col : Fin D → Fin n}
    (hrow : ∀ i j : Fin D, i < j → row i < row j)
    (hcol : ∀ i j : Fin D, i < j → col j < col i)
    {k : Fin D} {ry cy : Fin n}
    (hr_left : ∀ i : Fin D, i < k → row i < ry)
    (hr_right : ∀ i : Fin D, k < i → ry < row i)
    (hc_left : ∀ i : Fin D, i < k → cy < col i)
    (hc_right : ∀ i : Fin D, k < i → col i < cy) :
    (∀ i j : Fin D, i < j → Function.update row k ry i < Function.update row k ry j) ∧
    (∀ i j : Fin D, i < j → Function.update col k cy i > Function.update col k cy j) :=
  ⟨strictMono_update hrow hr_left hr_right,
   strictAnti_update hcol hc_left hc_right⟩

end Submission.Obl.FoolingSlackOne__rigid_counts_dec
