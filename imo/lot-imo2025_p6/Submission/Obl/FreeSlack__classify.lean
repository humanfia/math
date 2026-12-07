import Mathlib
import ChallengeDeps
import Submission.Obl.FreeSlack__classify.Pair
set_option linter.unusedVariables false

/-!
# `Submission.FreeSlack.classify`

Conflict classification for the slot set: every two distinct slot cells are separated by a
black cell, except possibly an own flag of the row of `x` paired with a cross flag whose
source row is the row of `x`.  Moreover, if the cross flag and the own flag of one row
coincide, then every two distinct slot cells are separated.

The proof is in `Submission/Obl/FreeSlack__classify/`: `Setup` holds the vocabulary of the
statement and the structure of a permutation matrix cut by two chains, `Core` the generic pair
separations, `Coincide` the coincidence analysis and `Pair` the case analysis over the three
kinds of slot cells.
-/

theorem Submission.FreeSlack.classify : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)), B.card = n → (∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) → (∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ B) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ B) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → ∀ (x : Imo2025P6.Point n), x ∈ B → (∀ i : Fin L, (row i, col i) ≠ x) → (∀ i : Fin D, (row2 i, col2 i) ≠ x) → ∀ (k : Fin n) (cst : Fin n), (k, cst) ∈ B ∧ (k, cst) ∈ (Finset.univ : Finset (Fin L)).image (fun i => (row i, col i)) ∧ (k, cst) ∈ (Finset.univ : Finset (Fin D)).image (fun i => (row2 i, col2 i)) → ((∀ z : Imo2025P6.Point n, ∀ z' : Imo2025P6.Point n, ((z.1 ≠ k ∧ ∃ q : Fin n, ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨ (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B) ∨ (z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧ ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val))) ∨ (z.1 = k ∧ (z.2.val + 1 = cst.val ∨ cst.val + 1 = z.2.val))) → ((z'.1 ≠ k ∧ ∃ q : Fin n, ((z'.1.val < k.val ∧ q.val = z'.1.val + 1) ∨ (k.val < z'.1.val ∧ q.val + 1 = z'.1.val)) ∧ (q, z'.2) ∈ B) ∨ (z'.1 ≠ k ∧ ∃ c : Fin n, (z'.1, c) ∈ B ∧ ((z'.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z'.2.val ∧ cst.val < c.val))) ∨ (z'.1 = k ∧ (z'.2.val + 1 = cst.val ∨ cst.val + 1 = z'.2.val))) → z ≠ z' → (∃ b ∈ B, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∨ (((z.1 = x.1 ∧ (z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧ ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val)))) ∨ (z.1 ≠ k ∧ ∃ b : Fin n, z.1 = b ∧ ((b.val < k.val ∧ x.1.val = b.val + 1) ∨ (k.val < b.val ∧ x.1.val + 1 = b.val)) ∧ (x.1, z.2) ∈ B)) ∨ ((z'.1 = x.1 ∧ (z'.1 ≠ k ∧ ∃ c : Fin n, (z'.1, c) ∈ B ∧ ((z'.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z'.2.val ∧ cst.val < c.val)))) ∨ (z'.1 ≠ k ∧ ∃ b : Fin n, z'.1 = b ∧ ((b.val < k.val ∧ x.1.val = b.val + 1) ∨ (k.val < b.val ∧ x.1.val + 1 = b.val)) ∧ (x.1, z'.2) ∈ B)))) ∧ ((∃ w : Imo2025P6.Point n, (w.1 ≠ k ∧ ∃ q : Fin n, ((w.1.val < k.val ∧ q.val = w.1.val + 1) ∨ (k.val < w.1.val ∧ q.val + 1 = w.1.val)) ∧ (q, w.2) ∈ B) ∧ (w.1 ≠ k ∧ ∃ c : Fin n, (w.1, c) ∈ B ∧ ((w.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = w.2.val ∧ cst.val < c.val)))) → ∀ z : Imo2025P6.Point n, ∀ z' : Imo2025P6.Point n, ((z.1 ≠ k ∧ ∃ q : Fin n, ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨ (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B) ∨ (z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧ ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val))) ∨ (z.1 = k ∧ (z.2.val + 1 = cst.val ∨ cst.val + 1 = z.2.val))) → ((z'.1 ≠ k ∧ ∃ q : Fin n, ((z'.1.val < k.val ∧ q.val = z'.1.val + 1) ∨ (k.val < z'.1.val ∧ q.val + 1 = z'.1.val)) ∧ (q, z'.2) ∈ B) ∨ (z'.1 ≠ k ∧ ∃ c : Fin n, (z'.1, c) ∈ B ∧ ((z'.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z'.2.val ∧ cst.val < c.val))) ∨ (z'.1 = k ∧ (z'.2.val + 1 = cst.val ∨ cst.val + 1 = z'.2.val))) → z ≠ z' → (∃ b ∈ B, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val))) := by
  intro n hn0 hn B hcard hrowB hcolB L D row col row2 col2 hmemI hrowI hcolI hmemJ hrowJ hcolJ
    hmaxI hmaxJ hLD x hxB hxI hxJ k cst hk
  classical
  have hrowB' : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q :=
    fun p hp q hq h => hrowB p hp q hq (by rw [h])
  let σ : Fin n → Fin n :=
    fun r => Classical.choose (Submission.Lib.FoolingStructure.exists_black_row hcard hrowB' r)
  have hσmem : ∀ r : Fin n, (r, σ r) ∈ B := fun r =>
    Classical.choose_spec (Submission.Lib.FoolingStructure.exists_black_row hcard hrowB' r)
  have hC : Submission.Obl.FreeSlack__classify.Ctx B σ L D row col row2 col2 x k cst :=
    { hcard := hcard
      hrowB := hrowB
      hcolB := hcolB
      hmemSig := hσmem
      hgraph := fun r c h =>
        Submission.Obl.FreeSlack__classify.eq_of_rowB hrowB h (hσmem r)
      hrow := hrowI
      hcol := hcolI
      hmem := hmemI
      hrow2 := hrowJ
      hcol2 := hcolJ
      hmem2 := hmemJ
      hLD := hLD
      hxB := hxB
      hxI := hxI
      hxJ := hxJ
      hkB := hk.1
      hkI := hk.2.1
      hkj := hk.2.2 }
  refine ⟨?_, ?_⟩
  · intro z z' hz hz' hne
    exact hC.pair_sep_or_exc hz hz' hne
  · intro hco z z' hz hz' hne
    exact hC.pair_sep_of_coincide hco hz hz' hne
