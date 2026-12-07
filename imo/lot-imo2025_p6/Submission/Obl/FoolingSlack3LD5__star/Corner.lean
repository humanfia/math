import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlack3LD5__star.Basic
set_option linter.unusedVariables false

/-!
# The corner cell `(u - 1, v - 1)` is white

Suppose the corner cell `(r, c)` (with `r.val + 1 = u`, `c.val + 1 = v`) were black.

* If it is a cell of the decreasing chain `J`, the `J` cut condition is violated: its row is
  `u - 1 < u` but its column is `v - 1 < v`.
* If it is a cell of the increasing chain `I`, then it is not a `J` cell, and every `J` cell is
  strictly above-right or strictly below-left of it; inserting the corner into `J` gives a
  decreasing chain of length `D + 1`, against the maximality of `D`.
* If it is on neither chain, every `I` cell is strictly above-left or strictly below-right of
  it, so inserting it into `I` gives an increasing chain of length `L + 1`, against the
  maximality of `L`.
-/

namespace Submission.Obl.FoolingSlack3LD5__star

open Imo2025P6

variable {n : ℕ}

/-- **The corner cell is white.** -/
theorem corner_not_mem {B : Finset (Point n)}
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcolB : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hLmax : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ B) →
        (∀ i j : Fin L', i < j → row' i < row' j) →
        (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L)
    (hDmax : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ B) →
        (∀ i j : Fin D', i < j → row' i < row' j) →
        (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D)
    (hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j))
    {u v : ℕ} (hu1 : 1 ≤ u)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    {r c : Fin n} (hr : r.val + 1 = u) (hc : c.val + 1 = v) : (r, c) ∉ B := by
  classical
  intro hxB
  by_cases hIx : ∃ i : Fin L, (row i, col i) = (r, c)
  · -- the corner is a cell of `I`: insert it into `J`
    obtain ⟨i0, hi0⟩ := hIx
    have hxJ : ∀ j : Fin D, (row2 j, col2 j) ≠ (r, c) := by
      intro j hj
      exact hdisj i0 j (by rw [hi0, hj])
    -- the `J` cells are strictly above-right or strictly below-left of the corner
    have hNE : ∀ j : Fin D, (row2 j).val < u →
        (row2 j).val < r.val ∧ c.val < (col2 j).val := by
      intro j hj
      have h1 : (row2 j).val < u := hj
      have h2 : v ≤ (col2 j).val := (hcutJ j).mp hj
      have hne : (row2 j).val ≠ u - 1 := by
        intro he
        have hreq : row2 j = r := Fin.ext (by omega)
        have hmem : (r, col2 j) ∈ B := by rw [← hreq]; exact hJ j
        have hceq : col2 j = c := row_unique hrowB hmem hxB
        exact hxJ j (by rw [hreq, hceq])
      omega
    have hSW : ∀ j : Fin D, ¬ (row2 j).val < u →
        r.val < (row2 j).val ∧ (col2 j).val < c.val := by
      intro j hj
      have h2 : ¬ v ≤ (col2 j).val := fun h => hj ((hcutJ j).mpr h)
      have hne : (col2 j).val ≠ v - 1 := by
        intro he
        have hceq : col2 j = c := Fin.ext (by omega)
        have hmem : (row2 j, c) ∈ B := by rw [← hceq]; exact hJ j
        have hreq : row2 j = r := col_unique hcolB hmem hxB
        exact hxJ j (by rw [hreq, hceq])
      omega
    -- the insertion position
    set m : ℕ := (Finset.univ.filter (fun j : Fin D => (row2 j).val < u)).card with hmdef
    have hm : ∀ j : Fin D, (row2 j).val < u ↔ j.val < m :=
      Submission.Obl.FoolingSlackLD5__level_seg.filter_lt_eq hJrow hmdef
    have hm_le : m ≤ D := by
      have := Finset.card_le_card (Finset.filter_subset (fun j : Fin D => (row2 j).val < u)
        Finset.univ)
      simpa [hmdef] using this
    obtain ⟨row2', col2', hmem', hrow', hcol'⟩ :=
      insert_dec_chain (B := B) (r := r) (c := c) (a := m) hJrow hJcol hm_le
        (fun j => by
          have hiff : (row2 j).val < r.val ↔ (row2 j).val < u := by
            constructor
            · intro h; omega
            · intro h
              have hne : (row2 j).val ≠ u - 1 := by
                intro he
                have hreq : row2 j = r := Fin.ext (by omega)
                have hmem : (r, col2 j) ∈ B := by rw [← hreq]; exact hJ j
                have hceq : col2 j = c := row_unique hrowB hmem hxB
                exact hxJ j (by rw [hreq, hceq])
              omega
          exact hiff.trans (hm j))
        (fun j => by
          have hiff : c.val < (col2 j).val ↔ v ≤ (col2 j).val := by omega
          exact hiff.trans ((hcutJ j).symm.trans (hm j)))
        (fun j he => by
          have hmem : (r, col2 j) ∈ B := by rw [← he]; exact hJ j
          have hceq : col2 j = c := row_unique hrowB hmem hxB
          exact hxJ j (by rw [he, hceq]))
        (fun j he => by
          have hmem : (row2 j, c) ∈ B := by rw [← he]; exact hJ j
          have hreq : row2 j = r := col_unique hcolB hmem hxB
          exact hxJ j (by rw [hreq, he]))
        hJ hxB
    have := hDmax (D + 1) row2' col2' hmem' hrow' hcol'
    omega
  · -- the corner is not a cell of `I`: insert it into `I`
    set k : ℕ := (Finset.univ.filter (fun i : Fin L => (row i).val < u)).card with hkdef
    have hk : ∀ i : Fin L, (row i).val < u ↔ i.val < k :=
      Submission.Obl.FoolingSlackLD5__level_seg.filter_lt_eq hIrow hkdef
    have hk_le : k ≤ L := by
      have := Finset.card_le_card (Finset.filter_subset (fun i : Fin L => (row i).val < u)
        Finset.univ)
      simpa [hkdef] using this
    obtain ⟨row', col', hmem', hrow', hcol'⟩ :=
      insert_inc_chain (B := B) (r := r) (c := c) (a := k) hIrow hIcol hk_le
        (fun i => by
          have hiff : (row i).val < r.val ↔ (row i).val < u := by
            constructor
            · intro h; omega
            · intro h
              have hne : (row i).val ≠ u - 1 := by
                intro he
                have hreq : row i = r := Fin.ext (by omega)
                have hmem : (r, col i) ∈ B := by rw [← hreq]; exact hI i
                have hceq : col i = c := row_unique hrowB hmem hxB
                exact hIx ⟨i, by rw [hreq, hceq]⟩
              omega
          exact hiff.trans (hk i))
        (fun i => by
          have hiff : (col i).val < c.val ↔ (col i).val < v := by
            constructor
            · intro h; omega
            · intro h
              have hne : (col i).val ≠ v - 1 := by
                intro he
                have hceq : col i = c := Fin.ext (by omega)
                have hmem : (row i, c) ∈ B := by rw [← hceq]; exact hI i
                have hreq : row i = r := col_unique hcolB hmem hxB
                exact hIx ⟨i, by rw [hreq, hceq]⟩
              omega
          exact hiff.trans ((hcutI i).symm.trans (hk i)))
        (fun i he => by
          have hmem : (r, col i) ∈ B := by rw [← he]; exact hI i
          have hceq : col i = c := row_unique hrowB hmem hxB
          exact hIx ⟨i, by rw [he, hceq]⟩)
        (fun i he => by
          have hmem : (row i, c) ∈ B := by rw [← he]; exact hI i
          have hreq : row i = r := col_unique hcolB hmem hxB
          exact hIx ⟨i, by rw [hreq, he]⟩)
        hI hxB
    have := hLmax (L + 1) row' col' hmem' hrow' hcol'
    omega

end Submission.Obl.FoolingSlack3LD5__star
