import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.FreeSlack.classify_easy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FreeSlack__classify_easy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FreeSlack__classify_easy/`
belong to this obligation.

The proof is pure board combinatorics; the chain hypotheses are not used. Every slot cell has a
black *anchor*:

* a cross flag `(r, c)` with source `q` has anchor `(q, c)` (same column, one row towards `k`);
* an own flag `(r, c)` of the row `r` has anchor `(r, σ r)` (same row, one column towards `cst`);
* a cross-row cell `(k, c)` has anchor `(k, cst)`.

For two distinct slot cells that are not one cross flag and one own flag, one of the two anchors
lies in the closed bounding box.
-/

namespace Submission.Obl.FreeSlack__classify_easy

open Imo2025P6

variable {n : ℕ}

/-- A black cell `(r, c)` whose row is the row of `z` or of `z'` and whose column lies between
the columns of `z` and `z'` separates `z` from `z'`. -/
private lemma sep_row {B : Finset (Point n)} {r c : Fin n} {z z' : Point n}
    (hb : (r, c) ∈ B) (hr : r = z.1 ∨ r = z'.1)
    (h1 : min z.2.val z'.2.val ≤ c.val) (h2 : c.val ≤ max z.2.val z'.2.val) :
    ∃ b' ∈ B, min z.1.val z'.1.val ≤ b'.1.val ∧ b'.1.val ≤ max z.1.val z'.1.val ∧
      min z.2.val z'.2.val ≤ b'.2.val ∧ b'.2.val ≤ max z.2.val z'.2.val := by
  refine ⟨(r, c), hb, ?_, ?_, h1, h2⟩
  · show min z.1.val z'.1.val ≤ r.val
    rcases hr with h | h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact min_le_right _ _
  · show r.val ≤ max z.1.val z'.1.val
    rcases hr with h | h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _

/-- A black cell `(q, c)` whose column is the column of `z` or of `z'` and whose row lies
between the rows of `z` and `z'` separates `z` from `z'`. -/
private lemma sep_col {B : Finset (Point n)} {q c : Fin n} {z z' : Point n}
    (hb : (q, c) ∈ B) (hc : c = z.2 ∨ c = z'.2)
    (h1 : min z.1.val z'.1.val ≤ q.val) (h2 : q.val ≤ max z.1.val z'.1.val) :
    ∃ b' ∈ B, min z.1.val z'.1.val ≤ b'.1.val ∧ b'.1.val ≤ max z.1.val z'.1.val ∧
      min z.2.val z'.2.val ≤ b'.2.val ∧ b'.2.val ≤ max z.2.val z'.2.val := by
  refine ⟨(q, c), hb, h1, h2, ?_, ?_⟩
  · show min z.2.val z'.2.val ≤ c.val
    rcases hc with h | h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact min_le_right _ _
  · show c.val ≤ max z.2.val z'.2.val
    rcases hc with h | h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _

end Submission.Obl.FreeSlack__classify_easy

open Submission.Obl.FreeSlack__classify_easy

theorem Submission.FreeSlack.classify_easy : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)), B.card = n → (∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) → (∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ B) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ B) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → ∀ (x : Imo2025P6.Point n), x ∈ B → (∀ i : Fin L, (row i, col i) ≠ x) → (∀ i : Fin D, (row2 i, col2 i) ≠ x) → ∀ (k : Fin n) (cst : Fin n), (k, cst) ∈ B ∧ (k, cst) ∈ (Finset.univ : Finset (Fin L)).image (fun i => (row i, col i)) ∧ (k, cst) ∈ (Finset.univ : Finset (Fin D)).image (fun i => (row2 i, col2 i)) → ∀ (σ : Fin n → Fin n), (∀ (r c : Fin n), (r, c) ∈ B ↔ c = σ r) → Function.Injective σ → cst = σ k → ∀ z : Imo2025P6.Point n, ∀ z' : Imo2025P6.Point n, (z.1 ≠ k ∧ ∃ q : Fin n, ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨ (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B) ∨ (z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧ ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val))) ∨ (z.1 = k ∧ (z.2.val + 1 = cst.val ∨ cst.val + 1 = z.2.val)) → (z'.1 ≠ k ∧ ∃ q : Fin n, ((z'.1.val < k.val ∧ q.val = z'.1.val + 1) ∨ (k.val < z'.1.val ∧ q.val + 1 = z'.1.val)) ∧ (q, z'.2) ∈ B) ∨ (z'.1 ≠ k ∧ ∃ c : Fin n, (z'.1, c) ∈ B ∧ ((z'.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z'.2.val ∧ cst.val < c.val))) ∨ (z'.1 = k ∧ (z'.2.val + 1 = cst.val ∨ cst.val + 1 = z'.2.val)) → z ≠ z' → ¬((z.1 ≠ k ∧ ∃ q : Fin n, ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨ (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B) ∧ (z'.1 ≠ k ∧ ∃ c : Fin n, (z'.1, c) ∈ B ∧ ((z'.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z'.2.val ∧ cst.val < c.val)))) → ¬((z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧ ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val))) ∧ (z'.1 ≠ k ∧ ∃ q : Fin n, ((z'.1.val < k.val ∧ q.val = z'.1.val + 1) ∨ (k.val < z'.1.val ∧ q.val + 1 = z'.1.val)) ∧ (q, z'.2) ∈ B)) → (∃ b' ∈ B, min z.1.val z'.1.val ≤ b'.1.val ∧ b'.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b'.2.val ∧ b'.2.val ≤ max z.2.val z'.2.val) := by
  intro n inst hn B hcard hrowinj hcolinj L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD x hxB hxI hxJ
    k cst hkc σ hσ hinj hcst z z' hz hz' hne hnc1 hnc2
  -- the black cell of every row, and the column of a black cell
  have hblack : ∀ r : Fin n, (r, σ r) ∈ B := fun r => (hσ r (σ r)).mpr rfl
  have hcoef : ∀ (r c : Fin n), (r, c) ∈ B → c = σ r := fun r c h => (hσ r c).mp h
  -- no row other than `k` has black column `cst`
  have key : ∀ {u : Fin n}, u ≠ k → σ u ≠ cst := by
    intro u hu h
    exact hu (hinj (by rw [h, hcst]))
  rcases hz with ⟨hzk, q, hq, hqB⟩ | ⟨hzk, c, hcB, hc⟩ | ⟨hzk, hc⟩
  · -- ===== `z` is a cross flag =====
    rcases hz' with ⟨hz'k, q', hq', hq'B⟩ | ⟨hz'k, c', hc'B, hc'⟩ | ⟨hz'k, hc'⟩
    · -- ---- cross flag / cross flag ----
      have hzne : z.1 ≠ z'.1 := by
        intro he
        have hv : z.1.val = z'.1.val := by rw [he]
        have hqval : q.val = q'.val := by omega
        have hqq : q = q' := Fin.ext hqval
        refine hne (Prod.ext he ?_)
        rw [hcoef q z.2 hqB, hcoef q' z'.2 hq'B, hqq]
      rcases lt_or_gt_of_ne hzne with hlt | hgt
      · by_cases hK : z.1.val < k.val
        · exact sep_col hqB (Or.inl rfl) (by omega) (by omega)
        · exact sep_col hq'B (Or.inr rfl) (by omega) (by omega)
      · by_cases hK : z'.1.val < k.val
        · exact sep_col hq'B (Or.inr rfl) (by omega) (by omega)
        · exact sep_col hqB (Or.inl rfl) (by omega) (by omega)
    · -- ---- cross flag / own flag: excluded by hypothesis ----
      exact absurd ⟨⟨hzk, q, hq, hqB⟩, ⟨hz'k, c', hc'B, hc'⟩⟩ hnc1
    · -- ---- cross flag / cross-row cell ----
      have hz'v : z'.1.val = k.val := by rw [hz'k]
      exact sep_col hqB (Or.inl rfl) (by omega) (by omega)
  · -- ===== `z` is an own flag =====
    have hczv : c.val = (σ z.1).val := by rw [hcoef z.1 c hcB]
    rcases hz' with ⟨hz'k, q', hq', hq'B⟩ | ⟨hz'k, c', hc'B, hc'⟩ | ⟨hz'k, hc'⟩
    · -- ---- own flag / cross flag: excluded by hypothesis ----
      exact absurd ⟨⟨hzk, c, hcB, hc⟩, ⟨hz'k, q', hq', hq'B⟩⟩ hnc2
    · -- ---- own flag / own flag ----
      have hc'zv : c'.val = (σ z'.1).val := by rw [hcoef z'.1 c' hc'B]
      have hσne : (σ z.1).val ≠ (σ z'.1).val := by
        intro h
        have hz1 : z.1 = z'.1 := hinj (Fin.ext h)
        exact hne (Prod.ext hz1 (Fin.ext (by omega)))
      by_cases hA : (σ z.1).val < cst.val
      · by_cases hA' : (σ z'.1).val < cst.val
        · by_cases hab : (σ z.1).val < (σ z'.1).val
          · exact sep_row (hblack z.1) (Or.inl rfl) (by omega) (by omega)
          · exact sep_row (hblack z'.1) (Or.inr rfl) (by omega) (by omega)
        · exact sep_row (hblack z.1) (Or.inl rfl) (by omega) (by omega)
      · by_cases hA' : (σ z'.1).val < cst.val
        · exact sep_row (hblack z.1) (Or.inl rfl) (by omega) (by omega)
        · by_cases hab : (σ z.1).val < (σ z'.1).val
          · exact sep_row (hblack z'.1) (Or.inr rfl) (by omega) (by omega)
          · exact sep_row (hblack z.1) (Or.inl rfl) (by omega) (by omega)
    · -- ---- own flag / cross-row cell ----
      have hz'v : z'.1.val = k.val := by rw [hz'k]
      exact sep_row (hblack z.1) (Or.inl rfl) (by omega) (by omega)
  · -- ===== `z` is a cross-row cell =====
    have hzv : z.1.val = k.val := by rw [hzk]
    rcases hz' with ⟨hz'k, q', hq', hq'B⟩ | ⟨hz'k, c', hc'B, hc'⟩ | ⟨hz'k, hc'⟩
    · -- ---- cross-row cell / cross flag ----
      exact sep_col hq'B (Or.inr rfl) (by omega) (by omega)
    · -- ---- cross-row cell / own flag ----
      have hc'zv : c'.val = (σ z'.1).val := by rw [hcoef z'.1 c' hc'B]
      exact sep_row (hblack z'.1) (Or.inr rfl) (by omega) (by omega)
    · -- ---- cross-row cell / cross-row cell ----
      have hz'v : z'.1.val = k.val := by rw [hz'k]
      rcases hc with h1 | h1 <;> rcases hc' with h2 | h2
      · exfalso
        exact hne (Prod.ext (by rw [hzk, hz'k]) (Fin.ext (by omega)))
      · refine ⟨(k, cst), hkc.1, ?_, ?_, ?_, ?_⟩
        · show min z.1.val z'.1.val ≤ k.val
          omega
        · show k.val ≤ max z.1.val z'.1.val
          omega
        · show min z.2.val z'.2.val ≤ cst.val
          omega
        · show cst.val ≤ max z.2.val z'.2.val
          omega
      · refine ⟨(k, cst), hkc.1, ?_, ?_, ?_, ?_⟩
        · show min z.1.val z'.1.val ≤ k.val
          omega
        · show k.val ≤ max z.1.val z'.1.val
          omega
        · show min z.2.val z'.2.val ≤ cst.val
          omega
        · show cst.val ≤ max z.2.val z'.2.val
          omega
      · exfalso
        exact hne (Prod.ext (by rw [hzk, hz'k]) (Fin.ext (by omega)))
