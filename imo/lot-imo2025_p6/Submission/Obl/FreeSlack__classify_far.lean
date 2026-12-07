import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingSlots
set_option linter.unusedVariables false

/-!
# `Submission.FreeSlack.classify_far`

Far-side own/cross separation of the slot construction of the free edge case (PROOF.md §3).

The frozen context already supplies the column map `σ` of the board with `(r, c) ∈ B ↔ c = σ r`,
its injectivity, `cst = σ k`, the covering fact (F1)

`∀ r, r ≠ x.1 → (r is an increasing-chain row) ∨ (r is a decreasing-chain row)`

and the four structural facts (F3)–(F6): an increasing-chain row below `k` has column below
`cst` and above `k` has column above `cst`, while a decreasing-chain row below `k` has column
above `cst` and above `k` has column below `cst`.

Given a cross flag `z = X(b) = (b, σ q)` with source row `q` (the neighbour of `b` towards `k`)
and an own flag `z' = W(a) = (a, σ a ± 1)` (the neighbour of the black cell of row `a` on the
side away from `cst`), with `z` and `z'` not exceptional (`a ≠ x.1`, `q ≠ x.1`), the black cell
`(a, σ a)` of the own row is in the closed bounding box whenever `σ a` lies between `σ q` and
the own column:

* if `σ a < cst` the own column is `σ a - 1`, so it suffices that `σ a < σ q`;
* if `cst < σ a` the own column is `σ a + 1`, so it suffices that `σ q < σ a`.

On the *near* side (the own row between the cross flag and the cross row) the black cell of the
cross flag's source row is already in the box (`sep_crossFlag_of_far`). On the *far* side the
comparison of `σ a` and `σ q` is decided by (F1) and (F3)–(F6), splitting on the side of the
cross flag's row `b` versus `k` and on the side of `σ a` versus `cst`: this is the four-case
argument of PROOF.md §3. The four cases are the statements of the split's children
`far_left_lo`, `far_left_hi`, `far_right_lo`, `far_right_hi`; they are proved here directly, so
this module needs no stub.
-/

namespace Submission.Obl.FreeSlack__classify_far

open Imo2025P6

variable {n : ℕ}

/-- A strictly increasing chain: a smaller row has a smaller column. -/
theorem chain_col_lt {L : ℕ} {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (h : row i < row j) : col i < col j :=
  hcol i j (Submission.Lib.FoolingSlots.lt_of_lt_of_monotone hrow h)

/-- A strictly decreasing chain: a smaller row has a larger column. -/
theorem chain_col_gt {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {i j : Fin D} (h : row2 i < row2 j) : col2 j < col2 i :=
  hcol2 i j (Submission.Lib.FoolingSlots.lt_of_lt_of_monotone hrow2 h)

end Submission.Obl.FreeSlack__classify_far

open Submission.Obl.FreeSlack__classify_far

theorem Submission.FreeSlack.classify_far : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)), B.card = n → (∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) → (∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ B) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ B) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → ∀ (x : Imo2025P6.Point n), x ∈ B → (∀ i : Fin L, (row i, col i) ≠ x) → (∀ i : Fin D, (row2 i, col2 i) ≠ x) → ∀ (k : Fin n) (cst : Fin n), (k, cst) ∈ B ∧ (k, cst) ∈ (Finset.univ : Finset (Fin L)).image (fun i => (row i, col i)) ∧ (k, cst) ∈ (Finset.univ : Finset (Fin D)).image (fun i => (row2 i, col2 i)) → ∀ (σ : Fin n → Fin n), (∀ (r c : Fin n), (r, c) ∈ B ↔ c = σ r) → Function.Injective σ → cst = σ k → (∀ r : Fin n, r ≠ x.1 → (∃ i : Fin L, row i = r) ∨ (∃ j : Fin D, row2 j = r)) → (∀ i : Fin L, (row i).val < k.val → (col i).val < cst.val) → (∀ i : Fin L, k.val < (row i).val → cst.val < (col i).val) → (∀ j : Fin D, (row2 j).val < k.val → cst.val < (col2 j).val) → (∀ j : Fin D, k.val < (row2 j).val → (col2 j).val < cst.val) → ∀ z : Imo2025P6.Point n, ∀ z' : Imo2025P6.Point n, (z.1 ≠ k ∧ ∃ q : Fin n, ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨ (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B) → (z'.1 ≠ k ∧ ∃ c : Fin n, (z'.1, c) ∈ B ∧ ((z'.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z'.2.val ∧ cst.val < c.val))) → z ≠ z' → ¬((z.1 = x.1 ∧ (z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧ ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val)))) ∨ (z.1 ≠ k ∧ ∃ b : Fin n, z.1 = b ∧ ((b.val < k.val ∧ x.1.val = b.val + 1) ∨ (k.val < b.val ∧ x.1.val + 1 = b.val)) ∧ (x.1, z.2) ∈ B)) → ¬((z'.1 = x.1 ∧ (z'.1 ≠ k ∧ ∃ c : Fin n, (z'.1, c) ∈ B ∧ ((z'.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z'.2.val ∧ cst.val < c.val)))) ∨ (z'.1 ≠ k ∧ ∃ b : Fin n, z'.1 = b ∧ ((b.val < k.val ∧ x.1.val = b.val + 1) ∨ (k.val < b.val ∧ x.1.val + 1 = b.val)) ∧ (x.1, z'.2) ∈ B)) → (∃ b' ∈ B, min z.1.val z'.1.val ≤ b'.1.val ∧ b'.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b'.2.val ∧ b'.2.val ≤ max z.2.val z'.2.val) := by
  intro n _ hn B hcard hrowB hcolB L D row col row2 col2
    hmem hrow hcol hmem2 hrow2 hcol2 hLmax hDmax hLD x hxB hxI hxJ k cst hk
    σ hrep hσinj hσk hcover hIabove hIbelow hJabove hJbelow z z' hz hz' hne hexc hexc'
  classical
  -- the black cell of every row, and the black column of a black cell
  have hσmem : ∀ r : Fin n, (r, σ r) ∈ B := fun r => (hrep r (σ r)).mpr rfl
  have hσuniq : ∀ (r c : Fin n), (r, c) ∈ B → c = σ r := by
    intro r c hc
    exact (congrArg Prod.snd (hrowB (r, σ r) (hσmem r) (r, c) hc rfl)).symm
  -- unpack the cross flag `z` and the own flag `z'`
  have hbk : z.1 ≠ k := hz.1
  obtain ⟨q, hqadj, hqB⟩ := hz.2
  have hak : z'.1 ≠ k := hz'.1
  obtain ⟨c, hcB, hcside⟩ := hz'.2
  have hz2 : z.2 = σ q := hσuniq q z.2 hqB
  have hcσ : c = σ z'.1 := hσuniq z'.1 c hcB
  -- non-exceptionality: the own row is not the row of `x`, the source row is not it
  have hax : z'.1 ≠ x.1 := by
    intro h
    exact hexc' (Or.inl ⟨h, hak, c, hcB, hcside⟩)
  have hqx : q ≠ x.1 := by
    intro h
    apply hexc
    refine Or.inr ⟨hbk, z.1, rfl, ?_, ?_⟩
    · rcases hqadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by rw [h] at h2; exact h2⟩
      · exact Or.inr ⟨h1, by rw [h] at h2; exact h2⟩
    · simpa [h] using hqB
  -- the cross flag is the library cross flag of row `z.1` for the cross row `k`
  have hqcr : q = Submission.Lib.FoolingSlots.crossRow k z.1 := by
    apply Fin.ext
    rcases hqadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Submission.Lib.FoolingSlots.crossRow_of_lt h1]
      exact h2
    · rw [Submission.Lib.FoolingSlots.crossRow_of_gt h1]
      omega
  have hzcf : Submission.Lib.FoolingSlots.crossFlag σ k z.1 = z := by
    ext
    · rw [Submission.Lib.FoolingSlots.crossFlag_fst]
    · rw [Submission.Lib.FoolingSlots.crossFlag_snd, ← hqcr, hz2]
  -- the own black column is not the cross column
  have hσne : (σ z'.1).val ≠ cst.val := by
    intro h
    have h1 : σ z'.1 = σ k := by rw [← hσk]; exact Fin.ext h
    exact hak (hσinj h1)
  -- every row other than the row of `x` carries the black cell of a chain
  have hchain : ∀ r : Fin n, r ≠ x.1 →
      (∃ i : Fin L, row i = r ∧ col i = σ r) ∨
        (∃ j : Fin D, row2 j = r ∧ col2 j = σ r) := by
    intro r hr
    rcases hcover r hr with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine Or.inl ⟨i, hi, ?_⟩
      have h := hmem i
      rw [hi] at h
      exact hσuniq r (col i) h
    · refine Or.inr ⟨j, hj, ?_⟩
      have h := hmem2 j
      rw [hj] at h
      exact hσuniq r (col2 j) h
  -- the own column is `σ z'.1 - 1` on the `lo` side, `σ z'.1 + 1` on the `hi` side
  have hw_lo : (σ z'.1).val < cst.val → z'.2.val + 1 = (σ z'.1).val := by
    intro hlt
    rcases hcside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hcσ] at h1
      exact h1
    · rw [hcσ] at h1 h2
      omega
  have hw_hi : cst.val < (σ z'.1).val → (σ z'.1).val + 1 = z'.2.val := by
    intro hlt
    rcases hcside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hcσ] at h1 h2
      omega
    · rw [hcσ] at h1
      exact h1

  -- ===== far case 1: `z.1 < k`, `z'.1 ≤ z.1`, `σ z'.1 < cst` =====
  have far_left_lo :
      (z.1.val < k.val ∧ z'.1.val ≤ z.1.val ∧ (σ z'.1).val < cst.val) →
      ∃ b' ∈ B, min z.1.val z'.1.val ≤ b'.1.val ∧ b'.1.val ≤ max z.1.val z'.1.val ∧
        min z.2.val z'.2.val ≤ b'.2.val ∧ b'.2.val ≤ max z.2.val z'.2.val := by
    rintro ⟨hbk', hle', hlo'⟩
    have hqv : q.val = z.1.val + 1 := by
      rcases hqadj with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · omega
    have ha_lt_k : z'.1.val < k.val := by omega
    have ha_lt_q : z'.1.val < q.val := by omega
    -- the own row is an increasing-chain row
    have haI : ∃ i : Fin L, row i = z'.1 ∧ col i = σ z'.1 := by
      rcases hchain z'.1 hax with ⟨i, hi, hci⟩ | ⟨j, hj, hcj⟩
      · exact ⟨i, hi, hci⟩
      · exfalso
        have h1 := hJabove j (by rw [hj]; exact ha_lt_k)
        rw [hcj] at h1
        omega
    -- the own black column is left of the cross flag's column
    have hsig : (σ z'.1).val < (σ q).val := by
      by_cases hqk : q = k
      · rw [hqk, ← hσk]
        exact hlo'
      · have hq_le : q.val ≤ k.val := by omega
        have hq_lt_k : q.val < k.val :=
          lt_of_le_of_ne hq_le (fun h => hqk (Fin.ext h))
        rcases hchain q hqx with ⟨i, hi, hci⟩ | ⟨j, hj, hcj⟩
        · obtain ⟨i₀, hi₀, hci₀⟩ := haI
          have hrowlt : row i₀ < row i := by
            rw [hi₀, hi]
            simpa using ha_lt_q
          have hcol' := chain_col_lt hrow hcol hrowlt
          rw [hci₀, hci] at hcol'
          exact hcol'
        · have h1 := hJabove j (by rw [hj]; exact hq_lt_k)
          rw [hcj] at h1
          omega
    have hw := hw_lo hlo'
    have hz2v : z.2.val = (σ q).val := congrArg Fin.val hz2
    refine ⟨(z'.1, σ z'.1), hσmem z'.1, ?_, ?_, ?_, ?_⟩
    · show min z.1.val z'.1.val ≤ (z'.1).val
      omega
    · show (z'.1).val ≤ max z.1.val z'.1.val
      omega
    · show min z.2.val z'.2.val ≤ (σ z'.1).val
      omega
    · show (σ z'.1).val ≤ max z.2.val z'.2.val
      omega

  -- ===== far case 2: `z.1 < k`, `z'.1 ≤ z.1`, `cst < σ z'.1` =====
  have far_left_hi :
      (z.1.val < k.val ∧ z'.1.val ≤ z.1.val ∧ cst.val < (σ z'.1).val) →
      ∃ b' ∈ B, min z.1.val z'.1.val ≤ b'.1.val ∧ b'.1.val ≤ max z.1.val z'.1.val ∧
        min z.2.val z'.2.val ≤ b'.2.val ∧ b'.2.val ≤ max z.2.val z'.2.val := by
    rintro ⟨hbk', hle', hhi'⟩
    have hqv : q.val = z.1.val + 1 := by
      rcases hqadj with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · omega
    have ha_lt_k : z'.1.val < k.val := by omega
    have ha_lt_q : z'.1.val < q.val := by omega
    -- the own row is a decreasing-chain row
    have haJ : ∃ j : Fin D, row2 j = z'.1 ∧ col2 j = σ z'.1 := by
      rcases hchain z'.1 hax with ⟨i, hi, hci⟩ | ⟨j, hj, hcj⟩
      · exfalso
        have h1 := hIabove i (by rw [hi]; exact ha_lt_k)
        rw [hci] at h1
        omega
      · exact ⟨j, hj, hcj⟩
    -- the cross flag's column is left of the own black column
    have hsig : (σ q).val < (σ z'.1).val := by
      by_cases hqk : q = k
      · rw [hqk, ← hσk]
        exact hhi'
      · have hq_le : q.val ≤ k.val := by omega
        have hq_lt_k : q.val < k.val :=
          lt_of_le_of_ne hq_le (fun h => hqk (Fin.ext h))
        rcases hchain q hqx with ⟨i, hi, hci⟩ | ⟨j, hj, hcj⟩
        · have h1 := hIabove i (by rw [hi]; exact hq_lt_k)
          rw [hci] at h1
          omega
        · obtain ⟨j₀, hj₀, hcj₀⟩ := haJ
          have hrowlt : row2 j₀ < row2 j := by
            rw [hj₀, hj]
            simpa using ha_lt_q
          have hcol' := chain_col_gt hrow2 hcol2 hrowlt
          rw [hcj₀, hcj] at hcol'
          exact hcol'
    have hw := hw_hi hhi'
    have hz2v : z.2.val = (σ q).val := congrArg Fin.val hz2
    refine ⟨(z'.1, σ z'.1), hσmem z'.1, ?_, ?_, ?_, ?_⟩
    · show min z.1.val z'.1.val ≤ (z'.1).val
      omega
    · show (z'.1).val ≤ max z.1.val z'.1.val
      omega
    · show min z.2.val z'.2.val ≤ (σ z'.1).val
      omega
    · show (σ z'.1).val ≤ max z.2.val z'.2.val
      omega

  -- ===== far case 3: `k < z.1`, `z.1 ≤ z'.1`, `σ z'.1 < cst` =====
  have far_right_lo :
      (k.val < z.1.val ∧ z.1.val ≤ z'.1.val ∧ (σ z'.1).val < cst.val) →
      ∃ b' ∈ B, min z.1.val z'.1.val ≤ b'.1.val ∧ b'.1.val ≤ max z.1.val z'.1.val ∧
        min z.2.val z'.2.val ≤ b'.2.val ∧ b'.2.val ≤ max z.2.val z'.2.val := by
    rintro ⟨hbk', hle', hlo'⟩
    have hqv : q.val + 1 = z.1.val := by
      rcases hqadj with ⟨h1, -⟩ | ⟨-, h2⟩
      · omega
      · exact h2
    have hk_lt_a : k.val < z'.1.val := by omega
    have hq_lt_a : q.val < z'.1.val := by omega
    -- the own row is a decreasing-chain row
    have haJ : ∃ j : Fin D, row2 j = z'.1 ∧ col2 j = σ z'.1 := by
      rcases hchain z'.1 hax with ⟨i, hi, hci⟩ | ⟨j, hj, hcj⟩
      · exfalso
        have h1 := hIbelow i (by rw [hi]; exact hk_lt_a)
        rw [hci] at h1
        omega
      · exact ⟨j, hj, hcj⟩
    -- the own black column is left of the cross flag's column
    have hsig : (σ z'.1).val < (σ q).val := by
      by_cases hqk : q = k
      · rw [hqk, ← hσk]
        exact hlo'
      · have hk_le : k.val ≤ q.val := by omega
        have hk_lt_q : k.val < q.val :=
          lt_of_le_of_ne hk_le (fun h => hqk (Fin.ext h.symm))
        rcases hchain q hqx with ⟨i, hi, hci⟩ | ⟨j, hj, hcj⟩
        · have h1 := hIbelow i (by rw [hi]; exact hk_lt_q)
          rw [hci] at h1
          omega
        · obtain ⟨j₀, hj₀, hcj₀⟩ := haJ
          have hrowlt : row2 j < row2 j₀ := by
            rw [hj, hj₀]
            simpa using hq_lt_a
          have hcol' := chain_col_gt hrow2 hcol2 hrowlt
          rw [hcj₀, hcj] at hcol'
          exact hcol'
    have hw := hw_lo hlo'
    have hz2v : z.2.val = (σ q).val := congrArg Fin.val hz2
    refine ⟨(z'.1, σ z'.1), hσmem z'.1, ?_, ?_, ?_, ?_⟩
    · show min z.1.val z'.1.val ≤ (z'.1).val
      omega
    · show (z'.1).val ≤ max z.1.val z'.1.val
      omega
    · show min z.2.val z'.2.val ≤ (σ z'.1).val
      omega
    · show (σ z'.1).val ≤ max z.2.val z'.2.val
      omega

  -- ===== far case 4: `k < z.1`, `z.1 ≤ z'.1`, `cst < σ z'.1` =====
  have far_right_hi :
      (k.val < z.1.val ∧ z.1.val ≤ z'.1.val ∧ cst.val < (σ z'.1).val) →
      ∃ b' ∈ B, min z.1.val z'.1.val ≤ b'.1.val ∧ b'.1.val ≤ max z.1.val z'.1.val ∧
        min z.2.val z'.2.val ≤ b'.2.val ∧ b'.2.val ≤ max z.2.val z'.2.val := by
    rintro ⟨hbk', hle', hhi'⟩
    have hqv : q.val + 1 = z.1.val := by
      rcases hqadj with ⟨h1, -⟩ | ⟨-, h2⟩
      · omega
      · exact h2
    have hk_lt_a : k.val < z'.1.val := by omega
    have hq_lt_a : q.val < z'.1.val := by omega
    -- the own row is an increasing-chain row
    have haI : ∃ i : Fin L, row i = z'.1 ∧ col i = σ z'.1 := by
      rcases hchain z'.1 hax with ⟨i, hi, hci⟩ | ⟨j, hj, hcj⟩
      · exact ⟨i, hi, hci⟩
      · exfalso
        have h1 := hJbelow j (by rw [hj]; exact hk_lt_a)
        rw [hcj] at h1
        omega
    -- the cross flag's column is left of the own black column
    have hsig : (σ q).val < (σ z'.1).val := by
      by_cases hqk : q = k
      · rw [hqk, ← hσk]
        exact hhi'
      · have hk_le : k.val ≤ q.val := by omega
        have hk_lt_q : k.val < q.val :=
          lt_of_le_of_ne hk_le (fun h => hqk (Fin.ext h.symm))
        rcases hchain q hqx with ⟨i, hi, hci⟩ | ⟨j, hj, hcj⟩
        · obtain ⟨i₀, hi₀, hci₀⟩ := haI
          have hrowlt : row i < row i₀ := by
            rw [hi, hi₀]
            simpa using hq_lt_a
          have hcol' := chain_col_lt hrow hcol hrowlt
          rw [hci, hci₀] at hcol'
          exact hcol'
        · have h1 := hJbelow j (by rw [hj]; exact hk_lt_q)
          rw [hcj] at h1
          omega
    have hw := hw_hi hhi'
    have hz2v : z.2.val = (σ q).val := congrArg Fin.val hz2
    refine ⟨(z'.1, σ z'.1), hσmem z'.1, ?_, ?_, ?_, ?_⟩
    · show min z.1.val z'.1.val ≤ (z'.1).val
      omega
    · show (z'.1).val ≤ max z.1.val z'.1.val
      omega
    · show min z.2.val z'.2.val ≤ (σ z'.1).val
      omega
    · show (σ z'.1).val ≤ max z.2.val z'.2.val
      omega

  -- ===== the case split =====
  rcases lt_or_gt_of_ne (fun h => hbk (Fin.ext h)) with hlt | hgt
  · -- the cross flag is above the cross row
    rcases le_or_gt z'.1.val z.1.val with hle | hge
    · -- far side
      rcases lt_or_gt_of_ne hσne with hlo | hhi
      · exact far_left_lo ⟨hlt, hle, hlo⟩
      · exact far_left_hi ⟨hlt, hle, hhi⟩
    · -- near side: the black cell of the cross flag's source row is in the box
      have hfar : (z.1.val < k.val ∧ z.1.val + 1 ≤ z'.1.val) ∨
          (k.val < z.1.val ∧ z'.1.val + 1 ≤ z.1.val) := Or.inl ⟨hlt, by omega⟩
      obtain ⟨bb, hbb, hbox⟩ := Submission.Lib.FoolingSlots.sep_crossFlag_of_far
        (B := B) (σ := σ) (rstar := k) (r := z'.1) (r' := z.1) hσmem z' rfl hfar
      rw [hzcf] at hbox
      exact ⟨bb, hbb, by
        simpa only [Submission.Lib.Fooling.BetweenBox]
          using Submission.Lib.Fooling.betweenBox_comm hbox⟩
  · -- the cross flag is below the cross row
    rcases le_or_gt z.1.val z'.1.val with hle | hge
    · -- far side
      rcases lt_or_gt_of_ne hσne with hlo | hhi
      · exact far_right_lo ⟨hgt, hle, hlo⟩
      · exact far_right_hi ⟨hgt, hle, hhi⟩
    · -- near side
      have hfar : (z.1.val < k.val ∧ z.1.val + 1 ≤ z'.1.val) ∨
          (k.val < z.1.val ∧ z'.1.val + 1 ≤ z.1.val) := Or.inr ⟨hgt, by omega⟩
      obtain ⟨bb, hbb, hbox⟩ := Submission.Lib.FoolingSlots.sep_crossFlag_of_far
        (B := B) (σ := σ) (rstar := k) (r := z'.1) (r' := z.1) hσmem z' rfl hfar
      rw [hzcf] at hbox
      exact ⟨bb, hbb, by
        simpa only [Submission.Lib.Fooling.BetweenBox]
          using Submission.Lib.Fooling.betweenBox_comm hbox⟩
