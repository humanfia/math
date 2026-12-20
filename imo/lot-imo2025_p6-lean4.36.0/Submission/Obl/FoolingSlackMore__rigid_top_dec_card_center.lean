import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlack3LD5__star.Basic
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMore.rigid_top_dec_card_center`

For a permutation board, a maximum decreasing chain of black cells and an admissible cut
`(u, v)` for it (`1 ≤ u, v ≤ n - 1`, every chain cell NE or SW of the cut), the centre cell
`(u - 1, v - 1)` is not black.

Proof. Suppose that `(r, c)`, with `r.val + 1 = u` and `c.val + 1 = v`, were black.

* If it is a cell of the chain, the cut condition fails on it: its row is `< u` but its
  column is `v - 1 < v`.
* Otherwise no chain cell shares its row or its column with `(r, c)` (the board is a
  permutation board), so every chain cell is strictly NE or strictly SW of `(r, c)`. The
  chain cells with row `< u` form an initial segment of the chain, of length `m`; inserting
  `(r, c)` at position `m` gives a decreasing chain of black cells of length `D + 1`, against
  the maximality of `D`.
-/

open Imo2025P6

theorem Submission.FoolingSlackMore.rigid_top_dec_card_center : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (D : ℕ) (row2 col2 : Fin D → Fin n), (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (r c : Fin n), r.val + 1 = u → c.val + 1 = v → (r, c) ∉ all_black := by
  classical
  intro n _ hn B hcard hrowB hcolB D row2 col2 hJ hJrow hJcol hDmax u v hu1 hu2 hv1 hv2 hcut r c hr hc hxB
  -- the corner is not a cell of the chain
  by_cases hJx : ∃ j : Fin D, (row2 j, col2 j) = (r, c)
  · -- the corner is a chain cell: its row is `< u` but its column is `< v`
    obtain ⟨j0, hj0⟩ := hJx
    have h1 : (row2 j0).val = r.val := by
      simpa using congrArg (fun p : Point n => p.1.val) hj0
    have h2 : (col2 j0).val = c.val := by
      simpa using congrArg (fun p : Point n => p.2.val) hj0
    have hlt : (row2 j0).val < u := by omega
    have hge : v ≤ (col2 j0).val := (hcut j0).mp hlt
    omega
  · -- the corner is not a chain cell
    have hJxne : ∀ j : Fin D, (row2 j, col2 j) ≠ (r, c) := fun j hj => hJx ⟨j, hj⟩
    -- every chain cell with row `< u` is strictly NE of the corner,
    -- and every chain cell with row `≥ u` is strictly SW of it
    have hNE : ∀ j : Fin D, (row2 j).val < u → (row2 j).val < r.val ∧ c.val < (col2 j).val := by
      intro j hj
      have h2 : v ≤ (col2 j).val := (hcut j).mp hj
      have hne : (row2 j).val ≠ u - 1 := by
        intro he
        have hreq : row2 j = r := Fin.ext (by omega)
        have hmem : (r, col2 j) ∈ B := by rw [← hreq]; exact hJ j
        have hceq : col2 j = c := Submission.Obl.FoolingSlack3LD5__star.row_unique hrowB hmem hxB
        exact hJxne j (by rw [hreq, hceq])
      omega
    -- the insertion position: the chain cells with row `< u` are a prefix
    set m : ℕ := (Finset.univ.filter (fun j : Fin D => (row2 j).val < u)).card with hmdef
    have hm : ∀ j : Fin D, (row2 j).val < u ↔ j.val < m :=
      Submission.Obl.FoolingSlackLD5__level_seg.filter_lt_eq hJrow hmdef
    have hm_le : m ≤ D := by
      have := Finset.card_le_card (Finset.filter_subset (fun j : Fin D => (row2 j).val < u)
        Finset.univ)
      simpa [hmdef] using this
    obtain ⟨row2', col2', hmem', hrow', hcol'⟩ :=
      Submission.Obl.FoolingSlack3LD5__star.insert_dec_chain (B := B) (r := r) (c := c) (a := m)
        hJrow hJcol hm_le
        (fun j => by
          constructor
          · intro h
            exact (hm j).mp (by omega)
          · intro h
            exact (hNE j ((hm j).mpr h)).1)
        (fun j => by
          constructor
          · intro h
            exact (hm j).mp ((hcut j).mpr (by omega))
          · intro h
            exact (hNE j ((hm j).mpr h)).2)
        (fun j he => by
          have hmem : (r, col2 j) ∈ B := by rw [← he]; exact hJ j
          have hceq : col2 j = c := Submission.Obl.FoolingSlack3LD5__star.row_unique hrowB hmem hxB
          exact hJxne j (by rw [he, hceq]))
        (fun j he => by
          have hmem : (row2 j, c) ∈ B := by rw [← he]; exact hJ j
          have hreq : row2 j = r := Submission.Obl.FoolingSlack3LD5__star.col_unique hcolB hmem hxB
          exact hJxne j (by rw [hreq, he]))
        hJ hxB
    have := hDmax (D + 1) row2' col2' hmem' hrow' hcol'
    omega
