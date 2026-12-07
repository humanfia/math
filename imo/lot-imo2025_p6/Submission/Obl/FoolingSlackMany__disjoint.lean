import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackMany__disjoint.Cover
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMany.disjoint`

Deep slack (`L + D < n - 1`) with two disjoint maximum chains: there is a separated white set
of target size `n - 1 + L + D - 2`.

The proof is the star-at-a-cut construction: the accepted `CutSetup` of o195 gives an
admissible cut `(u,v)` with `1 <= u,v <= n-1` (its internal lemmas are slack-free), the
accepted count modules o203/o204/o205/o206 give the star's whiteness and cardinality
`|S0| + coin = 2n - 3`, the accepted conflict classification o197 identifies the non-separated
pairs, and the explicit cover of x0434 (formalised in `.../Cover.lean`) removes at most
`n - L - D` star cells, all but the (isolated) coin cells of which are needed.
-/

open Submission.Obl.FoolingSlackMany__disjoint in
theorem Submission.FoolingSlackMany.disjoint : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D < n - 1 ∧ (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n hninst h2 all_black hcard hrow hcol L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hlt
  obtain ⟨hdeep, hdisj⟩ := hlt
  let c : Submission.Obl.FoolingSlackMore__rigid_top_dec_cut.CutSetup n :=
    { hn := h2
      black := all_black
      L := L
      D := D
      row := row
      col := col
      row2 := row2
      col2 := col2
      hcard := hcard
      hrow := hrow
      hcol := hcol
      hI := hI
      hIrow := hIrow
      hIcol := hIcol
      hJ := hJ
      hJrow := hJrow
      hJcol := hJcol
      hLmax := hLmax
      hDmax := hDmax
      hdisj := hdisj }
  have hLD2 : c.L + c.D ≤ n - 2 := by
    show L + D ≤ n - 2
    omega
  obtain ⟨S, hSw, hSsep, hScard⟩ := exists_separated_set c hLD2
  exact ⟨S, hSw, hSsep, hScard⟩
