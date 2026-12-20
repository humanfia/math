import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackMore__rigid_top_dec_cut
import Submission.Obl.FoolingSlackMore__rigid_top_dec_card
import Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict
import Submission.Obl.FoolingSlackMore__rigid_top_dec_cover
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMore.rigid_top_inc_forced`

The rigid deep-slack case with the top black cell on every maximum increasing chain.

The proof uses the *star* construction at an admissible cut, in the form of the four star
lemmas of the sibling obligation `o184` (its split `s069`, children `o195`-`o198`).  Rigidity
makes the two given maximum chains disjoint; the cut lemma gives a cut `(u,v)` with numeric
coordinates such that every increasing-chain cell is above `u` iff left of `v` and every
decreasing-chain cell is above `u` iff right of `v`.  The star consists of `(u-1,v-1)`, the
vertical neighbour of every black cell away from row `u-1`, and the horizontal neighbour of
every black cell away from column `v-1`.  The card lemma gives `S0.card + coin = 2n-3` and
whiteness; the conflict lemma classifies every non-separated pair of star cells as a pair of
flags of two black cells in one quadrant; the cover lemma gives a set `W` of star cells with
`W.card + coin <= n - L - D` meeting every such pair.  Then `S0 \ W` is white and separated
with at least `(2n-3-coin) - (n-L-D-coin) = n-1+L+D-2` cells.
-/

namespace Submission.Obl.FoolingSlackMore__rigid_top_inc_forced

open Imo2025P6

/-- The star of the board `B` at the numeric cut `(u,v)` (centre `(u-1,v-1)`). -/
abbrev rsStar {n : ℕ} (u v : ℕ) (B : Finset (Point n)) (z : Point n) : Prop :=
  (z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨
  (∃ x : Point n, x ∈ B ∧ x.2 = z.2 ∧
    ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨
  (∃ x : Point n, x ∈ B ∧ x.1 = z.1 ∧
    ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)))

/-- A coin cell: a cell that is both a vertical and a horizontal flag. -/
abbrev rsCoin {n : ℕ} (u v : ℕ) (B : Finset (Point n)) (z : Point n) : Prop :=
  (∃ x : Point n, x ∈ B ∧ x.2 = z.2 ∧
    ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∧
  (∃ x : Point n, x ∈ B ∧ x.1 = z.1 ∧
    ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)))

/-- Two cells are separated by a black cell in their closed bounding box. -/
abbrev rsSep {n : ℕ} (B : Finset (Point n)) (z z' : Point n) : Prop :=
  ∃ b ∈ B, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
    min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val

end Submission.Obl.FoolingSlackMore__rigid_top_inc_forced

open Submission.Obl.FoolingSlackMore__rigid_top_inc_forced

theorem Submission.FoolingSlackMore.rigid_top_inc_forced : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D < n - 2 → (∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n) (row2' : Fin D → Fin n) (col2' : Fin D → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → (∀ i : Fin D, (row2' i, col2' i) ∈ all_black) → (∀ i j : Fin D, i < j → row2' i < row2' j) → (∀ i j : Fin D, i < j → col2' j < col2' i) → (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))) → ¬((∃ (r0 : Fin n), r0.val = 0 ∧ ∃ (c0 : Fin n), (r0, c0) ∈ all_black ∧ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ (r0, c0))) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ (r0, c0))))) ∨ (∃ (r0 : Fin n), r0.val = n - 1 ∧ ∃ (c0 : Fin n), (r0, c0) ∈ all_black ∧ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ (r0, c0))) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ (r0, c0)))))) → (∀ (r0 : Fin n), r0.val = 0 → ∀ (c0 : Fin n), (r0, c0) ∈ all_black → ¬ (∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ (r0, c0)))) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2  := by
  intro n inst h2 B hcard hrow hcol L D row col row2 col2
    hmemL hrowL hcolL hmemD hrowD hcolD hmaxL hmaxD hLDle hLDlt hrig hnotfree hforced
  classical
  have hdisj : ∀ i : Fin L, ∀ j : Fin D, (row i, col i) ≠ (row2 j, col2 j) :=
    fun i j => hrig row col row2 col2 hmemL hrowL hcolL hmemD hrowD hcolD i j
  -- the admissible cut
  obtain ⟨u, v, hu1, hu2, hv1, hv2, hIcut, hJcut⟩ :=
    Submission.FoolingSlackMore.rigid_top_dec_cut n h2 B hcard hrow hcol L D row col row2 col2
      hmemL hrowL hcolL hmemD hrowD hcolD hmaxL hmaxD hLDlt hdisj
  -- the star and the coin filter
  let S0 : Finset (Imo2025P6.Point n) := Finset.univ.filter (fun z => rsStar u v B z)
  have hS0 : ∀ z : Imo2025P6.Point n, z ∈ S0 ↔ rsStar u v B z := by
    intro z
    simp [S0]
  obtain ⟨hS0white, hS0card⟩ :=
    Submission.FoolingSlackMore.rigid_top_dec_card n h2 B hcard hrow hcol L D row col row2 col2
      hmemL hrowL hcolL hmemD hrowD hcolD hmaxL hmaxD hLDlt hdisj u v hu1 hu2 hv1 hv2 hIcut hJcut
      S0 hS0
  obtain ⟨W, hWS0, hWcard, hK1, hK2, hK3, hK4⟩ :=
    Submission.FoolingSlackMore.rigid_top_dec_cover n h2 B hcard hrow hcol L D row col row2 col2
      hmemL hrowL hcolL hmemD hrowD hcolD hmaxL hmaxD hLDlt hdisj u v hu1 hu2 hv1 hv2 hIcut hJcut
      S0 hS0
  -- S0 \ W is separated
  have hsep : ∀ z ∈ S0 \ W, ∀ z' ∈ S0 \ W, z ≠ z' → rsSep B z z' := by
    intro z hz z' hz' hne
    obtain ⟨hzS0, hzW⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hz'S0, hz'W⟩ := Finset.mem_sdiff.mp hz'
    by_contra hns
    have hconf := Submission.FoolingSlackMore.rigid_top_dec_conflict n h2 B hcard hrow hcol
      u v hu1 hu2 hv1 hv2 S0 hS0 z hzS0 z' hz'S0 hne hns
    -- clause 1 (NW)
    rcases hconf with ⟨x, hxB, y, hyB, hc1, hc2, hc3, hc4, ho⟩
      | ⟨x, hxB, y, hyB, hc1, hc2, hc3, hc4, ho⟩
      | ⟨x, hxB, y, hyB, hc1, hc2, hc3, hc4, ho⟩
      | ⟨x, hxB, y, hyB, hc1, hc2, hc3, hc4, ho⟩
    · have hK := hK1 x hxB y hyB ⟨hc1, hc2, hc3, hc4⟩
      rcases ho with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · rcases hK with hadj | ⟨b, hb, hbox⟩ | hW3 | hW4
        · exact hne (Prod.ext (by apply Fin.ext; omega) (by apply Fin.ext; omega))
        · exact hns ⟨b, hb, by omega, by omega, by omega, by omega⟩
        · exact hzW (hW3 z ⟨e1, e2⟩)
        · exact hz'W (hW4 z' ⟨e3, e4⟩)
      · rcases hK with hadj | ⟨b, hb, hbox⟩ | hW3 | hW4
        · exact hne (Prod.ext (by apply Fin.ext; omega) (by apply Fin.ext; omega))
        · exact hns ⟨b, hb, by omega, by omega, by omega, by omega⟩
        · exact hz'W (hW3 z' ⟨e1, e2⟩)
        · exact hzW (hW4 z ⟨e3, e4⟩)
    · have hK := hK2 x hxB y hyB ⟨hc1, hc2, hc3, hc4⟩
      rcases ho with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · rcases hK with hadj | ⟨b, hb, hbox⟩ | hW3 | hW4
        · exact hne (Prod.ext (by apply Fin.ext; omega) (by apply Fin.ext; omega))
        · exact hns ⟨b, hb, by omega, by omega, by omega, by omega⟩
        · exact hzW (hW3 z ⟨e1, e2⟩)
        · exact hz'W (hW4 z' ⟨e3, e4⟩)
      · rcases hK with hadj | ⟨b, hb, hbox⟩ | hW3 | hW4
        · exact hne (Prod.ext (by apply Fin.ext; omega) (by apply Fin.ext; omega))
        · exact hns ⟨b, hb, by omega, by omega, by omega, by omega⟩
        · exact hz'W (hW3 z' ⟨e1, e2⟩)
        · exact hzW (hW4 z ⟨e3, e4⟩)
    · have hK := hK3 x hxB y hyB ⟨hc1, hc2, hc3, hc4⟩
      rcases ho with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · rcases hK with hadj | ⟨b, hb, hbox⟩ | hW3 | hW4
        · exact hne (Prod.ext (by apply Fin.ext; omega) (by apply Fin.ext; omega))
        · exact hns ⟨b, hb, by omega, by omega, by omega, by omega⟩
        · exact hzW (hW3 z ⟨e1, e2⟩)
        · exact hz'W (hW4 z' ⟨e3, e4⟩)
      · rcases hK with hadj | ⟨b, hb, hbox⟩ | hW3 | hW4
        · exact hne (Prod.ext (by apply Fin.ext; omega) (by apply Fin.ext; omega))
        · exact hns ⟨b, hb, by omega, by omega, by omega, by omega⟩
        · exact hz'W (hW3 z' ⟨e1, e2⟩)
        · exact hzW (hW4 z ⟨e3, e4⟩)
    · have hK := hK4 x hxB y hyB ⟨hc1, hc2, hc3, hc4⟩
      rcases ho with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · rcases hK with hadj | ⟨b, hb, hbox⟩ | hW3 | hW4
        · exact hne (Prod.ext (by apply Fin.ext; omega) (by apply Fin.ext; omega))
        · exact hns ⟨b, hb, by omega, by omega, by omega, by omega⟩
        · exact hzW (hW3 z ⟨e1, e2⟩)
        · exact hz'W (hW4 z' ⟨e3, e4⟩)
      · rcases hK with hadj | ⟨b, hb, hbox⟩ | hW3 | hW4
        · exact hne (Prod.ext (by apply Fin.ext; omega) (by apply Fin.ext; omega))
        · exact hns ⟨b, hb, by omega, by omega, by omega, by omega⟩
        · exact hz'W (hW3 z' ⟨e1, e2⟩)
        · exact hzW (hW4 z ⟨e3, e4⟩)
  -- cardinality
  have htarget : n - 1 + L + D - 2 ≤ (S0 \ W).card := by
    rw [Finset.card_sdiff_of_subset hWS0]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq htarget
  refine ⟨T, ?_, ?_, ?_⟩
  · intro z hz
    exact hS0white z (Finset.mem_sdiff.mp (hTsub hz)).1
  · intro z hz z' hz' hne
    exact hsep z (hTsub hz) z' (hTsub hz') hne
  · rw [hTcard]
