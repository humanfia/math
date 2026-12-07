-- Adapted from: here:o058
import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingStructure
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# The row structure of a TIGHT board (`L + D = n + 1`), for o059 / o061-o068

In the tight case a maximum increasing chain `I` (rows `row`, columns `col`) and a maximum
decreasing chain `J` (rows `row2`, columns `col2`) cover the board
(`chains_union_eq_of_tight`) and meet in exactly one cell `x* = (r*, c*)`.  Writing `A` for
the rows of `I` and `B` for the rows of `J`, this file proves the facts that the case
analysis of the V-set construction (x0173's set; the o065-o068 splits of x0185's 10:31Z
post) uses:

* `tight_row_cover` — every row is a row of one of the two chains;
* `col_eq_sigma` / `col2_eq_sigma` — `col i = σ (row i)`, `col2 j = σ (row2 j)`, so the
  chains' columns are the board's columns of those rows;
* `row_injective` / `row2_injective`;
* `sigma_mono_on_I` / `sigma_antitone_on_J` — `σ` is strictly increasing along `I`'s rows
  and strictly decreasing along `J`'s rows;
* `exists_shared_cell` — the two chains meet in exactly one cell `x*`;
* `shared_le_I` / `shared_ge_I` / `shared_le_J` / `shared_ge_J` (and their strict forms) —
  above `r*` the `I`-rows have `σ < c*` and the `J`-rows `σ > c*`, below `r*` the other way;
* `sigma_succ_gt_of_I_above`, `sigma_succ_lt_of_J_above`,
  `sigma_pred_lt_of_I_below`, `sigma_pred_gt_of_J_below` — the row identification of the
  V-set: on an `I`-row above `r*` the next row's black column is to the right of this row's
  black cell, on a `J`-row to the left, and symmetrically below `r*`.
-/

namespace Submission.Lib.TightStructure

open Imo2025P6

variable {n : ℕ} {L D : ℕ}

/-- The rows of a chain. -/
noncomputable def chainRows (row : Fin L → Fin n) : Finset (Fin n) := Finset.univ.image row

theorem mem_chainRows {row : Fin L → Fin n} {r : Fin n} :
    r ∈ chainRows row ↔ ∃ i : Fin L, row i = r := by
  classical
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem chainRows_iff_cells {row col : Fin L → Fin n} {r : Fin n} :
    r ∈ chainRows row ↔ ∃ c : Fin n, (r, c) ∈ Finset.univ.image (fun i => (row i, col i)) := by
  classical
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := mem_chainRows.mp h
    exact ⟨col i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  · rintro ⟨c, hi⟩
    obtain ⟨i, -, hi'⟩ := Finset.mem_image.mp hi
    exact mem_chainRows.mpr ⟨i, (by simpa using (congrArg Prod.fst hi'))⟩

section Tight

variable [NeZero n] {B : Finset (Imo2025P6.Point n)} {σ : Fin n → Fin n}
variable {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}

/-- The chains' columns are the board's columns of their rows. -/
theorem col_eq_sigma (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B) (i : Fin L) : col i = σ (row i) :=
  hσgraph (row i) (col i) (hmem i)

theorem col2_eq_sigma (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B) (i : Fin D) : col2 i = σ (row2 i) :=
  hσgraph (row2 i) (col2 i) (hmem2 i)

/-- The row map of an increasing chain is injective. -/
theorem row_injective (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    Function.Injective row := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hrow i j hlt; rw [h] at this; exact absurd this (lt_irrefl _)
  · have := hrow j i hlt; rw [h] at this; exact absurd this (lt_irrefl _)

theorem row2_injective (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j) :
    Function.Injective row2 := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hrow2 i j hlt; rw [h] at this; exact absurd this (lt_irrefl _)
  · have := hrow2 j i hlt; rw [h] at this; exact absurd this (lt_irrefl _)

/-- The cells of an increasing chain are distinct. -/
theorem incCells_inj (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    Function.Injective (fun i : Fin L => (row i, col i)) := by
  intro i j h
  by_contra hne
  rw [Prod.mk.injEq] at h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hrow i j hlt; omega
  · have := hrow j i hlt; omega

theorem decCells_inj (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j) :
    Function.Injective (fun i : Fin D => (row2 i, col2 i)) := by
  intro i j h
  by_contra hne
  rw [Prod.mk.injEq] at h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hrow2 i j hlt; omega
  · have := hrow2 j i hlt; omega

/-- **`σ` is strictly increasing along the rows of the increasing chain.** -/
theorem sigma_mono_on_I (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (hij : i < j) : σ (row i) < σ (row j) := by
  rw [← col_eq_sigma hσgraph hmem i, ← col_eq_sigma hσgraph hmem j]
  exact hcol i j hij

/-- **`σ` is strictly decreasing along the rows of the decreasing chain.** -/
theorem sigma_antitone_on_J (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {i j : Fin D} (hij : i < j) : σ (row2 j) < σ (row2 i) := by
  rw [← col2_eq_sigma hσgraph hmem2 i, ← col2_eq_sigma hσgraph hmem2 j]
  exact hcol2 i j hij

/-- **Every row is a row of one of the two chains** (tight case). -/
theorem tight_row_cover (hcard : B.card = n)
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hLD : L + D = n + 1) (r : Fin n) :
    r ∈ chainRows row ∨ r ∈ chainRows row2 := by
  classical
  have hunion := Submission.Lib.FoolingStructure.tight_union_eq hrow hcol hrow2 hcol2
    hmem hmem2 hcard hLD
  simp only [Submission.Lib.FoolingStructure.chainSet] at hunion
  have hrowB' : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q :=
    fun p hp q hq h => hrowB p hp q hq (by rw [h])
  obtain ⟨c, hc⟩ := Submission.Lib.FoolingStructure.exists_black_row hcard hrowB' r
  have hcU : (r, c) ∈ Finset.univ.image (fun i : Fin L => (row i, col i)) ∪
      Finset.univ.image (fun i : Fin D => (row2 i, col2 i)) := by
    rw [hunion]; exact hc
  rcases Finset.mem_union.mp hcU with h | h
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact Or.inl (mem_chainRows.mpr ⟨i, by simpa using (congrArg Prod.fst hi)⟩)
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact Or.inr (mem_chainRows.mpr ⟨i, by simpa using (congrArg Prod.fst hi)⟩)

/-- **The two chains meet in exactly one cell.** -/
theorem exists_shared_cell (hcard : B.card = n)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hLD : L + D = n + 1) :
    ∃ x : Imo2025P6.Point n,
      x ∈ Finset.univ.image (fun i : Fin L => (row i, col i)) ∩
        Finset.univ.image (fun i : Fin D => (row2 i, col2 i)) ∧
      ∀ y ∈ Finset.univ.image (fun i : Fin L => (row i, col i)) ∩
        Finset.univ.image (fun i : Fin D => (row2 i, col2 i)), y = x := by
  classical
  have hunion := Submission.Lib.FoolingStructure.tight_union_eq hrow hcol hrow2 hcol2
    hmem hmem2 hcard hLD
  simp only [Submission.Lib.FoolingStructure.chainSet] at hunion
  have hIcard : (Finset.univ.image (fun i : Fin L => (row i, col i))).card = L := by
    rw [Finset.card_image_of_injective _ (incCells_inj hrow)]; simp
  have hJcard : (Finset.univ.image (fun i : Fin D => (row2 i, col2 i))).card = D := by
    rw [Finset.card_image_of_injective _ (decCells_inj hrow2)]; simp
  have hInt : ((Finset.univ.image (fun i : Fin L => (row i, col i))) ∩
      (Finset.univ.image (fun i : Fin D => (row2 i, col2 i)))).card = 1 := by
    have h := Finset.card_union_add_card_inter
      (Finset.univ.image (fun i : Fin L => (row i, col i)))
      (Finset.univ.image (fun i : Fin D => (row2 i, col2 i)))
    rw [hunion, hcard, hIcard, hJcard] at h
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hInt
  exact ⟨x, by rw [hx]; exact Finset.mem_singleton_self x,
    fun y hy => by rw [hx] at hy; exact Finset.mem_singleton.mp hy⟩

end Tight

/-! ### `σ` is monotone along the rows of each chain -/

/-- **Strict monotonicity of `σ` on the rows of the increasing chain.** -/
theorem sigma_lt_of_I_rows [NeZero n] {B : Finset (Imo2025P6.Point n)} {σ : Fin n → Fin n}
    {L : ℕ} {row col : Fin L → Fin n}
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {r r' : Fin n} (hr : r ∈ chainRows row) (hr' : r' ∈ chainRows row) (h : r < r') :
    σ r < σ r' := by
  obtain ⟨i, rfl⟩ := mem_chainRows.mp hr
  obtain ⟨j, rfl⟩ := mem_chainRows.mp hr'
  have hij : i < j := by
    rcases lt_trichotomy i j with h' | h' | h'
    · exact h'
    · subst h'; exact absurd h (lt_irrefl _)
    · have hlt := hrow j i h'
      exact absurd h (not_lt.mpr (le_of_lt hlt))
  exact sigma_mono_on_I hσgraph hmem hrow hcol hij

/-- **Antitonicity of `σ` on the rows of the decreasing chain.** -/
theorem sigma_lt_of_J_rows [NeZero n] {B : Finset (Imo2025P6.Point n)} {σ : Fin n → Fin n}
    {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {r r' : Fin n} (hr : r ∈ chainRows row2) (hr' : r' ∈ chainRows row2) (h : r < r') :
    σ r' < σ r := by
  obtain ⟨i, rfl⟩ := mem_chainRows.mp hr
  obtain ⟨j, rfl⟩ := mem_chainRows.mp hr'
  have hij : i < j := by
    rcases lt_trichotomy i j with h' | h' | h'
    · exact h'
    · subst h'; exact absurd h (lt_irrefl _)
    · have hlt := hrow2 j i h'
      exact absurd h (not_lt.mpr (le_of_lt hlt))
  exact sigma_antitone_on_J hσgraph hmem2 hcol2 hij

/-- **The shared row, sided.**  If `rst` is both an `I`-row and a `J`-row and `σ rst = cst`,
then above `rst` an `I`-row has `σ < cst` and a `J`-row `σ > cst`, and below `rst` the other
way round. -/
theorem sigma_side [NeZero n] {B : Finset (Imo2025P6.Point n)} {σ : Fin n → Fin n}
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {rst cst : Fin n} (hIA : rst ∈ chainRows row) (hJB : rst ∈ chainRows row2)
    (hσrst : σ rst = cst) :
    (∀ r ∈ chainRows row, r < rst → σ r < cst) ∧
    (∀ r ∈ chainRows row2, r < rst → cst < σ r) ∧
    (∀ r ∈ chainRows row, rst < r → cst < σ r) ∧
    (∀ r ∈ chainRows row2, rst < r → σ r < cst) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr hlt
    have := sigma_lt_of_I_rows hσgraph hmem hrow hcol hr hIA hlt
    rwa [hσrst] at this
  · intro r hr hlt
    have := sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2 hr hJB hlt
    rwa [hσrst] at this
  · intro r hr hlt
    have := sigma_lt_of_I_rows hσgraph hmem hrow hcol hIA hr hlt
    rwa [hσrst] at this
  · intro r hr hlt
    have := sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2 hJB hr hlt
    rwa [hσrst] at this

/-- Non-strict form of `sigma_side`, valid also at the shared row. -/
theorem sigma_side_le [NeZero n] {B : Finset (Imo2025P6.Point n)} {σ : Fin n → Fin n}
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {rst cst : Fin n} (hIA : rst ∈ chainRows row) (hJB : rst ∈ chainRows row2)
    (hσrst : σ rst = cst) :
    (∀ r ∈ chainRows row, r ≤ rst → σ r ≤ cst) ∧
    (∀ r ∈ chainRows row2, r ≤ rst → cst ≤ σ r) ∧
    (∀ r ∈ chainRows row, rst ≤ r → cst ≤ σ r) ∧
    (∀ r ∈ chainRows row2, rst ≤ r → σ r ≤ cst) := by
  obtain ⟨h1, h2, h3, h4⟩ := sigma_side hσgraph hmem hrow hcol hmem2 hrow2 hcol2 hIA hJB hσrst
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr hle
    rcases lt_or_eq_of_le hle with h | h
    · exact le_of_lt (h1 r hr h)
    · rw [h, hσrst]
  · intro r hr hle
    rcases lt_or_eq_of_le hle with h | h
    · exact le_of_lt (h2 r hr h)
    · rw [h, hσrst]
  · intro r hr hle
    rcases lt_or_eq_of_le hle with h | h
    · exact le_of_lt (h3 r hr h)
    · rw [← h, hσrst]
  · intro r hr hle
    rcases lt_or_eq_of_le hle with h | h
    · exact le_of_lt (h4 r hr h)
    · rw [← h, hσrst]

/-- **Row identification of the V-set, above the shared row.**  For `r < r*` with `r+1` in the
board: if `r` is a row of the increasing chain then the black column of row `r+1` is strictly
to the right of `σ r`; if `r` is a row of the decreasing chain then it is strictly to the
left.  (In the V-set of `o059` the cell `(r, σ (r+1))` is therefore the *right* cell of an
`I`-row above the cut and the *left* cell of a `J`-row, which is what the o065-o068 case
splits need.) -/
theorem sigma_succ_side [NeZero n] {B : Finset (Imo2025P6.Point n)} {σ : Fin n → Fin n}
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hcard : B.card = n)
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hLD : L + D = n + 1)
    {rst cst : Fin n} (hIA : rst ∈ chainRows row) (hJB : rst ∈ chainRows row2)
    (hσrst : σ rst = cst)
    {r : Fin n} (hrn : r.val + 1 < n) (hrlt : r < rst) :
    (r ∈ chainRows row → σ r < σ ⟨r.val + 1, hrn⟩) ∧
    (r ∈ chainRows row2 → σ ⟨r.val + 1, hrn⟩ < σ r) := by
  obtain ⟨hle1, hle2, hle3, hle4⟩ :=
    sigma_side_le hσgraph hmem hrow hcol hmem2 hrow2 hcol2 hIA hJB hσrst
  obtain ⟨hs1, hs2, hs3, hs4⟩ :=
    sigma_side hσgraph hmem hrow hcol hmem2 hrow2 hcol2 hIA hJB hσrst
  have hsucc' : (⟨r.val + 1, hrn⟩ : Fin n) ≤ rst := by
    rw [Fin.le_def]
    have hrl : r.val < rst.val := hrlt
    have : (⟨r.val + 1, hrn⟩ : Fin n).val = r.val + 1 := rfl
    omega
  refine ⟨?_, ?_⟩
  · intro hrA
    rcases tight_row_cover hcard hrowB hrow hcol hmem hrow2 hcol2 hmem2 hLD
      ⟨r.val + 1, hrn⟩ with h' | h'
    · -- both rows on the increasing chain
      have := sigma_lt_of_I_rows hσgraph hmem hrow hcol hrA h' (by exact Fin.lt_def.mpr (Nat.lt_succ_self r.val))
      exact this
    · -- next row on the decreasing chain: it is at or below the cut, this row is above it
      have hcut : cst ≤ σ ⟨r.val + 1, hrn⟩ := hle2 _ h' hsucc'
      have hlt : σ r < cst := hs1 r hrA hrlt
      omega
  · intro hrB
    rcases tight_row_cover hcard hrowB hrow hcol hmem hrow2 hcol2 hmem2 hLD
      ⟨r.val + 1, hrn⟩ with h' | h'
    · -- next row on the increasing chain
      have hcut : σ ⟨r.val + 1, hrn⟩ ≤ cst := hle1 _ h' hsucc'
      have hlt : cst < σ r := hs2 r hrB hrlt
      omega
    · have := sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2 hrB h' (by exact Fin.lt_def.mpr (Nat.lt_succ_self r.val))
      exact this

/-- **Row identification of the V-set, below the shared row.**  For `r > r*`: on an `I`-row
the black column of row `r-1` is strictly to the left of `σ r`, on a `J`-row strictly to the
right.  (In the V-set the cell `(r, σ (r-1))` is the *left* cell of an `I`-row below the cut
and the *right* cell of a `J`-row.) -/
theorem sigma_pred_side [NeZero n] {B : Finset (Imo2025P6.Point n)} {σ : Fin n → Fin n}
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hcard : B.card = n)
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hσgraph : ∀ r c, (r, c) ∈ B → c = σ r)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hLD : L + D = n + 1)
    {rst cst : Fin n} (hIA : rst ∈ chainRows row) (hJB : rst ∈ chainRows row2)
    (hσrst : σ rst = cst)
    {r : Fin n} (hrn : 0 < r.val) (hrgt : rst < r) :
    (r ∈ chainRows row → σ ⟨r.val - 1, by omega⟩ < σ r) ∧
    (r ∈ chainRows row2 → σ r < σ ⟨r.val - 1, by omega⟩) := by
  obtain ⟨hle1, hle2, hle3, hle4⟩ :=
    sigma_side_le hσgraph hmem hrow hcol hmem2 hrow2 hcol2 hIA hJB hσrst
  obtain ⟨hs1, hs2, hs3, hs4⟩ :=
    sigma_side hσgraph hmem hrow hcol hmem2 hrow2 hcol2 hIA hJB hσrst
  have hpred : rst ≤ (⟨r.val - 1, by omega⟩ : Fin n) := by
    rw [Fin.le_def]
    have : (⟨r.val - 1, by omega⟩ : Fin n).val = r.val - 1 := rfl
    omega
  have hpredlt : (⟨r.val - 1, by omega⟩ : Fin n) < r := by
    rw [Fin.lt_def]
    have : (⟨r.val - 1, by omega⟩ : Fin n).val = r.val - 1 := rfl
    omega
  refine ⟨?_, ?_⟩
  · intro hrA
    rcases tight_row_cover hcard hrowB hrow hcol hmem hrow2 hcol2 hmem2 hLD
      ⟨r.val - 1, by omega⟩ with h' | h'
    · exact sigma_lt_of_I_rows hσgraph hmem hrow hcol h' hrA hpredlt
    · have hcut : σ ⟨r.val - 1, by omega⟩ ≤ cst := hle4 _ h' hpred
      have hlt : cst < σ r := hs3 r hrA hrgt
      omega
  · intro hrB
    rcases tight_row_cover hcard hrowB hrow hcol hmem hrow2 hcol2 hmem2 hLD
      ⟨r.val - 1, by omega⟩ with h' | h'
    · have hcut : cst ≤ σ ⟨r.val - 1, by omega⟩ := hle3 _ h' hpred
      have hlt : σ r < cst := hs4 r hrB hrgt
      omega
    · exact sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2 h' hrB hpredlt

end Submission.Lib.TightStructure
