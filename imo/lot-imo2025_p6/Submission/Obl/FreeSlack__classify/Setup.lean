import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingStructure
import Submission.Lib.FoolingSlots
import Submission.Lib.TightStructure
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Setup for `Submission.FreeSlack.classify`

The vocabulary of the frozen statement (slot cells, the exceptional pairs), and the
elementary structure of a board cut by a maximum increasing chain `I` and a maximum
decreasing chain `J` with `L + D = n`:

* the column map `σ`, its graph property, its injectivity;
* every row but `x.1` is a row of one of the two chains (`edge_row_cover`), and no row but
  `k` is a row of both (`eq_k_of_mem_both`);
* the side facts around the shared cell `(k, cst)`, re-exported from
  `Submission.Lib.TightStructure`;
* the strict monotonicity of `σ` along each chain, re-exported from the same module.
-/

namespace Submission.Obl.FreeSlack__classify

open Imo2025P6

variable {n : ℕ}

/-! ## The predicates of the frozen statement -/

/-- A cross flag of the cross cell `k`: `z = (r, σ (crossRow k r))` with `r ≠ k`, written
with the black cell of the neighbouring row towards `k`. -/
def CrossFlagF (k : Fin n) (B : Finset (Point n)) (z : Point n) : Prop :=
  z.1 ≠ k ∧ ∃ q : Fin n,
    ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨ (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧
      (q, z.2) ∈ B

/-- An own flag of the cross cell `k`: the neighbour of the row's black cell on the side away
from the cross column. -/
def OwnFlagF (k cst : Fin n) (B : Finset (Point n)) (z : Point n) : Prop :=
  z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧
    ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val))

/-- One of the two cells of the cross row next to the cross column. -/
def RowKF (k cst : Fin n) (z : Point n) : Prop :=
  z.1 = k ∧ (z.2.val + 1 = cst.val ∨ cst.val + 1 = z.2.val)

/-- The slot predicate of the frozen statement. -/
def SlotF (k cst : Fin n) (B : Finset (Point n)) (z : Point n) : Prop :=
  (z.1 ≠ k ∧ ∃ q : Fin n, ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨ (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B) ∨ (z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧ ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val))) ∨ (z.1 = k ∧ (z.2.val + 1 = cst.val ∨ cst.val + 1 = z.2.val))

/-- The exceptional cell of the frozen statement: an own flag of the row of `x`, or a cross
flag whose source row is the row of `x`. -/
def ExcF (k cst : Fin n) (B : Finset (Point n)) (x z : Point n) : Prop :=
  (z.1 = x.1 ∧ (z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧ ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val)))) ∨ (z.1 ≠ k ∧ ∃ b : Fin n, z.1 = b ∧ ((b.val < k.val ∧ x.1.val = b.val + 1) ∨ (k.val < b.val ∧ x.1.val + 1 = b.val)) ∧ (x.1, z.2) ∈ B)

theorem slotF_iff_cases (k cst : Fin n) (B : Finset (Point n)) (z : Point n) :
    SlotF k cst B z ↔ (CrossFlagF k B z ∨ OwnFlagF k cst B z ∨ RowKF k cst z) :=
  Iff.rfl

/-! ## The column map `σ` -/

section Basic

variable [NeZero n]
variable {B : Finset (Point n)} {σ : Fin n → Fin n}

/-- The graph property of the column map: the column of a black cell is `σ` of its row. -/
theorem sigma_graph (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hmem : ∀ r : Fin n, (r, σ r) ∈ B) {r c : Fin n} (h : (r, c) ∈ B) : c = σ r := by
  have h2 := hmem r
  have heq : (r, c) = (r, σ r) := hrowB _ h _ h2 rfl
  exact (Prod.ext_iff.mp heq).2

/-- Two cells of one row of a permutation matrix are equal. -/
theorem eq_of_rowB (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {r : Fin n} {c c' : Fin n} (h : (r, c) ∈ B) (h' : (r, c') ∈ B) : c = c' := by
  have heq : (r, c) = (r, c') := hrowB _ h _ h' rfl
  exact (Prod.ext_iff.mp heq).2

/-- Two cells of one column of a permutation matrix are equal. -/
theorem eq_of_colB (hcolB : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    {c : Fin n} {r r' : Fin n} (h : (r, c) ∈ B) (h' : (r', c) ∈ B) : r = r' := by
  have heq : (r, c) = (r', c) := hcolB _ h _ h' rfl
  exact (Prod.ext_iff.mp heq).1

/-- In a permutation matrix the column map is injective. -/
theorem sigma_inj (hmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hcolB : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) : Function.Injective σ := by
  intro r r' h
  exact eq_of_colB hcolB (hmem r) (by rw [h]; exact hmem r')

/-! ## Rows of the chains -/

section Chains

variable {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}

/-- `(r, σ r)` is a cell of the increasing chain when `r` is one of its rows. -/
theorem mem_chainSet_I (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B) {r : Fin n}
    (h : r ∈ Submission.Lib.TightStructure.chainRows row) :
    (r, σ r) ∈ Submission.Lib.FoolingStructure.chainSet row col := by
  obtain ⟨i, rfl⟩ := Submission.Lib.TightStructure.mem_chainRows.mp h
  rw [show σ (row i) = col i from (hσgraph _ _ (hmem i)).symm]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- `(r, σ r)` is a cell of the decreasing chain when `r` is one of its rows. -/
theorem mem_chainSet_J (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B) {r : Fin n}
    (h : r ∈ Submission.Lib.TightStructure.chainRows row2) :
    (r, σ r) ∈ Submission.Lib.FoolingStructure.chainSet row2 col2 := by
  obtain ⟨i, rfl⟩ := Submission.Lib.TightStructure.mem_chainRows.mp h
  rw [show σ (row2 i) = col2 i from (hσgraph _ _ (hmem2 i)).symm]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- The two chains share at most one cell, so a row that belongs to both is the shared row. -/
theorem eq_k_of_mem_both
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    {k cst : Fin n}
    (hkI : (k, cst) ∈ Submission.Lib.FoolingStructure.chainSet row col)
    (hkj : (k, cst) ∈ Submission.Lib.FoolingStructure.chainSet row2 col2)
    {r : Fin n} (hr : r ∈ Submission.Lib.TightStructure.chainRows row)
    (hr2 : r ∈ Submission.Lib.TightStructure.chainRows row2) : r = k := by
  have hcard := Submission.Lib.FoolingStructure.chainSet_inter_card_le_one hrow hcol hrow2 hcol2
  have h1 := mem_chainSet_I hσgraph hmem hr
  have h2 := mem_chainSet_J hσgraph hmem2 hr2
  have hm1 : (r, σ r) ∈ Submission.Lib.FoolingStructure.chainSet row col ∩
      Submission.Lib.FoolingStructure.chainSet row2 col2 := Finset.mem_inter.mpr ⟨h1, h2⟩
  have hm2 : (k, cst) ∈ Submission.Lib.FoolingStructure.chainSet row col ∩
      Submission.Lib.FoolingStructure.chainSet row2 col2 := Finset.mem_inter.mpr ⟨hkI, hkj⟩
  have heq : (r, σ r) = (k, cst) := Finset.card_le_one.mp hcard _ hm1 _ hm2
  exact (Prod.ext_iff.mp heq).1

/-- `(k, cst)` is the unique shared cell, so any cell of both chains is `(k, cst)`. -/
theorem cell_eq_k
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {k cst : Fin n}
    (hkI : (k, cst) ∈ Submission.Lib.FoolingStructure.chainSet row col)
    (hkj : (k, cst) ∈ Submission.Lib.FoolingStructure.chainSet row2 col2)
    {p : Point n}
    (h1 : p ∈ Submission.Lib.FoolingStructure.chainSet row col)
    (h2 : p ∈ Submission.Lib.FoolingStructure.chainSet row2 col2) : p = (k, cst) := by
  have hcard := Submission.Lib.FoolingStructure.chainSet_inter_card_le_one hrow hcol hrow2 hcol2
  exact Finset.card_le_one.mp hcard _ (Finset.mem_inter.mpr ⟨h1, h2⟩) _
    (Finset.mem_inter.mpr ⟨hkI, hkj⟩)

/-- **Edge case: every row but the row of `x` is a row of one of the two chains.** -/
theorem edge_row_cover
    (hcard : B.card = n)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hLD : L + D = n)
    {x : Point n} (hxB : x ∈ B)
    (hxI : ∀ i : Fin L, (row i, col i) ≠ x)
    (hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x)
    (hmemσ : ∀ r : Fin n, (r, σ r) ∈ B)
    (r : Fin n) (hrx : r ≠ x.1) :
    r ∈ Submission.Lib.TightStructure.chainRows row ∨
      r ∈ Submission.Lib.TightStructure.chainRows row2 := by
  classical
  have hle : (B \ (Submission.Lib.FoolingStructure.chainSet row col ∪
      Submission.Lib.FoolingStructure.chainSet row2 col2)).card ≤ 1 :=
    Submission.Lib.FoolingStructure.edge_outside_card_le_one hrow hcol hrow2 hcol2
      hmem hmem2 hcard hLD
  have hxsub : x ∈ B \ (Submission.Lib.FoolingStructure.chainSet row col ∪
      Submission.Lib.FoolingStructure.chainSet row2 col2) := by
    refine Finset.mem_sdiff.mpr ⟨hxB, ?_⟩
    intro hxu
    rcases Finset.mem_union.mp hxu with h | h
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact hxI i hi
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact hxJ i hi
  have hcell : (r, σ r) ∈ B := hmemσ r
  have hnot : (r, σ r) ∉ B \ (Submission.Lib.FoolingStructure.chainSet row col ∪
      Submission.Lib.FoolingStructure.chainSet row2 col2) := by
    intro h
    exact hrx (congrArg Prod.fst (Finset.card_le_one.mp hle _ h x hxsub))
  have hunion : (r, σ r) ∈ Submission.Lib.FoolingStructure.chainSet row col ∪
      Submission.Lib.FoolingStructure.chainSet row2 col2 := by
    by_contra hc
    exact hnot (Finset.mem_sdiff.mpr ⟨hcell, hc⟩)
  rcases Finset.mem_union.mp hunion with h | h
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact Or.inl (Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i, congrArg Prod.fst hi⟩)
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact Or.inr (Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i, congrArg Prod.fst hi⟩)

/-- The row of the free cell is not the shared row. -/
theorem x_row_ne_k
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {x : Point n} (hxB : x ∈ B)
    (hxI : ∀ i : Fin L, (row i, col i) ≠ x)
    {k cst : Fin n} (hkB : (k, cst) ∈ B)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingStructure.chainSet row col) :
    x.1 ≠ k := by
  intro h
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hkI
  have h1 : (k, x.2) ∈ B := by rw [← h]; exact hxB
  have hx2 : x.2 = cst := eq_of_rowB hrowB h1 hkB
  have hx : x = (row i, col i) := by
    refine Prod.ext ?_ ?_
    · rw [h]; exact (congrArg Prod.fst hi).symm
    · rw [hx2]; exact (congrArg Prod.snd hi).symm
  exact hxI i hx.symm

end Chains

/-! ## Side facts and monotonicity, from `Submission.Lib.TightStructure` -/

section Sides

variable {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
variable {k cst : Fin n}

/-- The four side facts around the shared cell. -/
theorem side_facts
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hkI : k ∈ Submission.Lib.TightStructure.chainRows row)
    (hkj : k ∈ Submission.Lib.TightStructure.chainRows row2)
    (hσk : σ k = cst) :
    (∀ r, r ∈ Submission.Lib.TightStructure.chainRows row → r < k → σ r < cst) ∧
    (∀ r, r ∈ Submission.Lib.TightStructure.chainRows row2 → r < k → cst < σ r) ∧
    (∀ r, r ∈ Submission.Lib.TightStructure.chainRows row → k < r → cst < σ r) ∧
    (∀ r, r ∈ Submission.Lib.TightStructure.chainRows row2 → k < r → σ r < cst) :=
  Submission.Lib.TightStructure.sigma_side hσgraph hmem hrow hcol hmem2 hrow2 hcol2 hkI hkj hσk

/-- The non-strict side facts, valid also at the shared row. -/
theorem side_facts_le
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hkI : k ∈ Submission.Lib.TightStructure.chainRows row)
    (hkj : k ∈ Submission.Lib.TightStructure.chainRows row2)
    (hσk : σ k = cst) :
    (∀ r, r ∈ Submission.Lib.TightStructure.chainRows row → r ≤ k → σ r ≤ cst) ∧
    (∀ r, r ∈ Submission.Lib.TightStructure.chainRows row2 → r ≤ k → cst ≤ σ r) ∧
    (∀ r, r ∈ Submission.Lib.TightStructure.chainRows row → k ≤ r → cst ≤ σ r) ∧
    (∀ r, r ∈ Submission.Lib.TightStructure.chainRows row2 → k ≤ r → σ r ≤ cst) :=
  Submission.Lib.TightStructure.sigma_side_le hσgraph hmem hrow hcol hmem2 hrow2 hcol2 hkI hkj hσk

/-- Strict monotonicity of `σ` along the increasing chain. -/
theorem sigma_lt_I
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {r r' : Fin n} (hr : r ∈ Submission.Lib.TightStructure.chainRows row)
    (hr' : r' ∈ Submission.Lib.TightStructure.chainRows row) (h : r < r') : σ r < σ r' :=
  Submission.Lib.TightStructure.sigma_lt_of_I_rows hσgraph hmem hrow hcol hr hr' h

/-- Antitonicity of `σ` along the decreasing chain. -/
theorem sigma_lt_J
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {r r' : Fin n} (hr : r ∈ Submission.Lib.TightStructure.chainRows row2)
    (hr' : r' ∈ Submission.Lib.TightStructure.chainRows row2) (h : r < r') : σ r' < σ r :=
  Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2 hr hr' h

end Sides

end Basic

end Submission.Obl.FreeSlack__classify
