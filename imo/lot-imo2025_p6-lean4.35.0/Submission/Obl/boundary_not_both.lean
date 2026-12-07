import Mathlib
import ChallengeDeps
import Submission.Obl.monotone_chains
set_option linter.unusedVariables false

/-!
# `Submission.boundary_not_both`

No boundary black cell lies on every longest increasing chain *and* on every longest
decreasing chain.

Only the permutation-matrix part of `IsValidConfiguration` is used: the black cells have
`n` elements and no two share a row or a column, so each row and each column contains
exactly one black cell.  If a boundary cell `p` were essential in both kinds, then the
given witness chains of lengths `L` and `D` both contain `p`, and `p` is an end of both of
them (in the row or column where `p` sits on the border of the board).  Taking the neighbour
of `p` in each witness chain and gluing it to the rest of the *other* chain produces a chain
of length `L` (respectively `D`) which misses `p`, contradicting essentiality.
-/

namespace Submission.Obl.boundary_not_both

open Finset

variable {n : ℕ}

/-! ## Chains as finite sets of cells -/

/-- The set of cells of a chain given by the functions `row`, `col`. -/
def cells {k : ℕ} (row col : Fin k → Fin n) : Finset (Imo2025P6.Point n) :=
  univ.image fun i => (row i, col i)

lemma mem_cells {k : ℕ} {row col : Fin k → Fin n} {p : Imo2025P6.Point n} :
    p ∈ cells row col ↔ ∃ i : Fin k, (row i, col i) = p := by
  simp [cells]

lemma cells_card {k : ℕ} {row col : Fin k → Fin n}
    (hrow : ∀ i j : Fin k, i < j → row i < row j) : (cells row col).card = k := by
  rw [cells, Finset.card_image_of_injOn]
  · simp
  · intro i _ j _ hij
    have hre : row i = row j := by simpa using congrArg Prod.fst hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hrow i j h) (by rw [hre]; exact lt_irrefl _)
    · exact absurd (hrow j i h) (by rw [hre]; exact lt_irrefl _)

lemma cells_subset {k : ℕ} {row col : Fin k → Fin n} {S : Finset (Imo2025P6.Point n)}
    (hmem : ∀ i, (row i, col i) ∈ S) : cells row col ⊆ S := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_cells.mp hp
  rw [← hi]
  exact hmem i

/-- An increasing chain: a larger row implies a larger column. -/
def IsIncC (C : Finset (Imo2025P6.Point n)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a.1 < b.1 → a.2 < b.2

/-- A decreasing chain: a larger row implies a smaller column. -/
def IsDecC (C : Finset (Imo2025P6.Point n)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a.1 < b.1 → b.2 < a.2

/-! ## Monotonicity helpers -/

lemma mono_of_lt {k : ℕ} {f : Fin k → Fin n} (hf : ∀ i j : Fin k, i < j → f i < f j) :
    ∀ i j : Fin k, i ≤ j → f i ≤ f j := by
  intro i j hij
  rcases lt_or_eq_of_le hij with h | h
  · exact le_of_lt (hf i j h)
  · rw [h]

lemma mono_of_lt_dec {k : ℕ} {f : Fin k → Fin n} (hf : ∀ i j : Fin k, i < j → f j < f i) :
    ∀ i j : Fin k, i ≤ j → f j ≤ f i := by
  intro i j hij
  rcases lt_or_eq_of_le hij with h | h
  · exact le_of_lt (hf i j h)
  · rw [h]

lemma cells_isInc {k : ℕ} {row col : Fin k → Fin n}
    (hrow : ∀ i j : Fin k, i < j → row i < row j)
    (hcol : ∀ i j : Fin k, i < j → col i < col j) : IsIncC (cells row col) := by
  intro a ha b hb hab
  obtain ⟨i, hi⟩ := mem_cells.mp ha
  obtain ⟨j, hj⟩ := mem_cells.mp hb
  rw [← hi] at hab ⊢
  rw [← hj] at hab ⊢
  have hij : i < j := by
    by_contra h
    exact absurd hab (not_lt.mpr (mono_of_lt hrow j i (not_lt.mp h)))
  exact hcol i j hij

lemma cells_isDec {k : ℕ} {row col : Fin k → Fin n}
    (hrow : ∀ i j : Fin k, i < j → row i < row j)
    (hcol : ∀ i j : Fin k, i < j → col j < col i) : IsDecC (cells row col) := by
  intro a ha b hb hab
  obtain ⟨i, hi⟩ := mem_cells.mp ha
  obtain ⟨j, hj⟩ := mem_cells.mp hb
  rw [← hi] at hab ⊢
  rw [← hj] at hab ⊢
  have hij : i < j := by
    by_contra h
    exact absurd hab (not_lt.mpr (mono_of_lt hrow j i (not_lt.mp h)))
  exact hcol i j hij

/-! ## Locating a cell in a chain -/

/-- A cell with row value `0` sits at an index with value `0` in a strictly increasing
chain. -/
lemma idx_val_zero {k : ℕ} {f : Fin k → Fin n}
    (hf : ∀ i j : Fin k, i < j → f i < f j) {i : Fin k} (h : (f i).val = 0) : i.val = 0 := by
  by_contra hne
  have hik : 0 < k := by have := i.isLt; omega
  let j : Fin k := ⟨0, hik⟩
  have hji : j < i := by rw [Fin.lt_def]; simp only [j]; omega
  have hlt := hf j i hji
  rw [Fin.lt_def] at hlt
  omega

/-- Every index other than the one of a cell with row value `n - 1` lies strictly below it
in a strictly increasing chain. -/
lemma lt_of_ne_of_val_last {k : ℕ} {f : Fin k → Fin n}
    (hf : ∀ i j : Fin k, i < j → f i < f j) {i j : Fin k} (h : (f i).val = n - 1)
    (hne : j ≠ i) : j < i := by
  by_contra hcon
  have hle : i ≤ j := not_lt.mp hcon
  rcases lt_or_eq_of_le hle with hlt | heq
  · have h1 := hf i j hlt
    rw [Fin.lt_def] at h1
    have := j.isLt
    omega
  · exact absurd heq.symm hne

/-! ## Inserting a cell into a chain

Each lemma glues one extra cell `z` to a chain from which a single cell `(row j0, col j0)`
has been removed.  The result is a chain of the same cardinality as the original. -/

/-- Insert a cell at the front of a decreasing chain, dropping a given cell of the chain. -/
lemma dec_insert_prepend {k : ℕ} {S : Finset (Imo2025P6.Point n)} {row col : Fin k → Fin n}
    (hmem : ∀ i, (row i, col i) ∈ S)
    (hrow : ∀ i j : Fin k, i < j → row i < row j)
    (hcol : ∀ i j : Fin k, i < j → col j < col i)
    (j0 : Fin k) {z : Imo2025P6.Point n} (hzS : z ∈ S)
    (hzrow : ∀ i : Fin k, i ≠ j0 → z.1 < row i)
    (hzcol : ∀ i : Fin k, i ≠ j0 → col i < z.2)
    (hzne : z ≠ (row j0, col j0)) :
    ∃ C : Finset (Imo2025P6.Point n),
      C.card = k ∧ C ⊆ S ∧ IsDecC C ∧ (row j0, col j0) ∉ C := by
  classical
  have hpJ : (row j0, col j0) ∈ cells row col := mem_cells.mpr ⟨j0, rfl⟩
  have hzJ : z ∉ (cells row col).erase (row j0, col j0) := by
    intro h
    obtain ⟨hzp, hzc⟩ := Finset.mem_erase.mp h
    obtain ⟨i, hi⟩ := mem_cells.mp hzc
    have hiz : i ≠ j0 := by
      intro h'
      exact hzp (by rw [← hi, h'])
    have hci := hzcol i hiz
    rw [← hi] at hci
    exact absurd hci (lt_irrefl _)
  refine ⟨insert z ((cells row col).erase (row j0, col j0)), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzJ, Finset.card_erase_of_mem hpJ, cells_card hrow]
    have hk : 1 ≤ k := by have := j0.isLt; omega
    omega
  · intro a ha
    rcases Finset.mem_insert.mp ha with hza | ha
    · rw [hza]; exact hzS
    · obtain ⟨i, hi⟩ := mem_cells.mp (Finset.mem_of_mem_erase ha)
      rw [← hi]
      exact hmem i
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hza | ha
    · rcases Finset.mem_insert.mp hb with hzb | hb
      · rw [hza, hzb] at hab; exact absurd hab (lt_irrefl _)
      · obtain ⟨hbne, hbJ⟩ := Finset.mem_erase.mp hb
        obtain ⟨i, hi⟩ := mem_cells.mp hbJ
        have hiz : i ≠ j0 := by intro h'; exact hbne (by rw [← hi, h'])
        have hci := hzcol i hiz
        rw [hza, ← hi]
        exact hci
    · rcases Finset.mem_insert.mp hb with hzb | hb
      · obtain ⟨hane, haJ⟩ := Finset.mem_erase.mp ha
        obtain ⟨i, hi⟩ := mem_cells.mp haJ
        have hiz : i ≠ j0 := by intro h'; exact hane (by rw [← hi, h'])
        have h1 := hzrow i hiz
        rw [← hi, hzb] at hab
        exact absurd h1 (not_lt.mpr (le_of_lt hab))
      · exact cells_isDec hrow hcol a (Finset.mem_of_mem_erase ha) b
          (Finset.mem_of_mem_erase hb) hab
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hzne h.symm
    · exact (Finset.mem_erase.mp h).1 rfl

/-- Insert a cell at the back of a decreasing chain, dropping a given cell of the chain. -/
lemma dec_insert_append {k : ℕ} {S : Finset (Imo2025P6.Point n)} {row col : Fin k → Fin n}
    (hmem : ∀ i, (row i, col i) ∈ S)
    (hrow : ∀ i j : Fin k, i < j → row i < row j)
    (hcol : ∀ i j : Fin k, i < j → col j < col i)
    (j0 : Fin k) {z : Imo2025P6.Point n} (hzS : z ∈ S)
    (hzrow : ∀ i : Fin k, i ≠ j0 → row i < z.1)
    (hzcol : ∀ i : Fin k, i ≠ j0 → z.2 < col i)
    (hzne : z ≠ (row j0, col j0)) :
    ∃ C : Finset (Imo2025P6.Point n),
      C.card = k ∧ C ⊆ S ∧ IsDecC C ∧ (row j0, col j0) ∉ C := by
  classical
  have hpJ : (row j0, col j0) ∈ cells row col := mem_cells.mpr ⟨j0, rfl⟩
  have hzJ : z ∉ (cells row col).erase (row j0, col j0) := by
    intro h
    obtain ⟨hzp, hzc⟩ := Finset.mem_erase.mp h
    obtain ⟨i, hi⟩ := mem_cells.mp hzc
    have hiz : i ≠ j0 := by
      intro h'
      exact hzp (by rw [← hi, h'])
    have hci := hzcol i hiz
    rw [← hi] at hci
    exact absurd hci (lt_irrefl _)
  refine ⟨insert z ((cells row col).erase (row j0, col j0)), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzJ, Finset.card_erase_of_mem hpJ, cells_card hrow]
    have hk : 1 ≤ k := by have := j0.isLt; omega
    omega
  · intro a ha
    rcases Finset.mem_insert.mp ha with hza | ha
    · rw [hza]; exact hzS
    · obtain ⟨i, hi⟩ := mem_cells.mp (Finset.mem_of_mem_erase ha)
      rw [← hi]
      exact hmem i
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hza | ha
    · rcases Finset.mem_insert.mp hb with hzb | hb
      · rw [hza, hzb] at hab; exact absurd hab (lt_irrefl _)
      · obtain ⟨hbne, hbJ⟩ := Finset.mem_erase.mp hb
        obtain ⟨i, hi⟩ := mem_cells.mp hbJ
        have hiz : i ≠ j0 := by intro h'; exact hbne (by rw [← hi, h'])
        have h1 := hzrow i hiz
        rw [hza, ← hi] at hab
        exact absurd h1 (not_lt.mpr (le_of_lt hab))
    · rcases Finset.mem_insert.mp hb with hzb | hb
      · obtain ⟨hane, haJ⟩ := Finset.mem_erase.mp ha
        obtain ⟨i, hi⟩ := mem_cells.mp haJ
        have hiz : i ≠ j0 := by intro h'; exact hane (by rw [← hi, h'])
        have hci := hzcol i hiz
        rw [← hi, hzb]
        exact hci
      · exact cells_isDec hrow hcol a (Finset.mem_of_mem_erase ha) b
          (Finset.mem_of_mem_erase hb) hab
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hzne h.symm
    · exact (Finset.mem_erase.mp h).1 rfl

/-- Insert a cell at the front of an increasing chain, dropping a given cell of the chain. -/
lemma inc_insert_prepend {k : ℕ} {S : Finset (Imo2025P6.Point n)} {row col : Fin k → Fin n}
    (hmem : ∀ i, (row i, col i) ∈ S)
    (hrow : ∀ i j : Fin k, i < j → row i < row j)
    (hcol : ∀ i j : Fin k, i < j → col i < col j)
    (j0 : Fin k) {z : Imo2025P6.Point n} (hzS : z ∈ S)
    (hzrow : ∀ i : Fin k, i ≠ j0 → z.1 < row i)
    (hzcol : ∀ i : Fin k, i ≠ j0 → z.2 < col i)
    (hzne : z ≠ (row j0, col j0)) :
    ∃ C : Finset (Imo2025P6.Point n),
      C.card = k ∧ C ⊆ S ∧ IsIncC C ∧ (row j0, col j0) ∉ C := by
  classical
  have hpJ : (row j0, col j0) ∈ cells row col := mem_cells.mpr ⟨j0, rfl⟩
  have hzJ : z ∉ (cells row col).erase (row j0, col j0) := by
    intro h
    obtain ⟨hzp, hzc⟩ := Finset.mem_erase.mp h
    obtain ⟨i, hi⟩ := mem_cells.mp hzc
    have hiz : i ≠ j0 := by
      intro h'
      exact hzp (by rw [← hi, h'])
    have hci := hzcol i hiz
    rw [← hi] at hci
    exact absurd hci (lt_irrefl _)
  refine ⟨insert z ((cells row col).erase (row j0, col j0)), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzJ, Finset.card_erase_of_mem hpJ, cells_card hrow]
    have hk : 1 ≤ k := by have := j0.isLt; omega
    omega
  · intro a ha
    rcases Finset.mem_insert.mp ha with hza | ha
    · rw [hza]; exact hzS
    · obtain ⟨i, hi⟩ := mem_cells.mp (Finset.mem_of_mem_erase ha)
      rw [← hi]
      exact hmem i
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hza | ha
    · rcases Finset.mem_insert.mp hb with hzb | hb
      · rw [hza, hzb] at hab; exact absurd hab (lt_irrefl _)
      · obtain ⟨hbne, hbJ⟩ := Finset.mem_erase.mp hb
        obtain ⟨i, hi⟩ := mem_cells.mp hbJ
        have hiz : i ≠ j0 := by intro h'; exact hbne (by rw [← hi, h'])
        have hci := hzcol i hiz
        rw [hza, ← hi]
        exact hci
    · rcases Finset.mem_insert.mp hb with hzb | hb
      · obtain ⟨hane, haJ⟩ := Finset.mem_erase.mp ha
        obtain ⟨i, hi⟩ := mem_cells.mp haJ
        have hiz : i ≠ j0 := by intro h'; exact hane (by rw [← hi, h'])
        have h1 := hzrow i hiz
        rw [← hi, hzb] at hab
        exact absurd h1 (not_lt.mpr (le_of_lt hab))
      · exact cells_isInc hrow hcol a (Finset.mem_of_mem_erase ha) b
          (Finset.mem_of_mem_erase hb) hab
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hzne h.symm
    · exact (Finset.mem_erase.mp h).1 rfl

/-- Insert a cell at the back of an increasing chain, dropping a given cell of the chain. -/
lemma inc_insert_append {k : ℕ} {S : Finset (Imo2025P6.Point n)} {row col : Fin k → Fin n}
    (hmem : ∀ i, (row i, col i) ∈ S)
    (hrow : ∀ i j : Fin k, i < j → row i < row j)
    (hcol : ∀ i j : Fin k, i < j → col i < col j)
    (j0 : Fin k) {z : Imo2025P6.Point n} (hzS : z ∈ S)
    (hzrow : ∀ i : Fin k, i ≠ j0 → row i < z.1)
    (hzcol : ∀ i : Fin k, i ≠ j0 → col i < z.2)
    (hzne : z ≠ (row j0, col j0)) :
    ∃ C : Finset (Imo2025P6.Point n),
      C.card = k ∧ C ⊆ S ∧ IsIncC C ∧ (row j0, col j0) ∉ C := by
  classical
  have hpJ : (row j0, col j0) ∈ cells row col := mem_cells.mpr ⟨j0, rfl⟩
  have hzJ : z ∉ (cells row col).erase (row j0, col j0) := by
    intro h
    obtain ⟨hzp, hzc⟩ := Finset.mem_erase.mp h
    obtain ⟨i, hi⟩ := mem_cells.mp hzc
    have hiz : i ≠ j0 := by
      intro h'
      exact hzp (by rw [← hi, h'])
    have hci := hzcol i hiz
    rw [← hi] at hci
    exact absurd hci (lt_irrefl _)
  refine ⟨insert z ((cells row col).erase (row j0, col j0)), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzJ, Finset.card_erase_of_mem hpJ, cells_card hrow]
    have hk : 1 ≤ k := by have := j0.isLt; omega
    omega
  · intro a ha
    rcases Finset.mem_insert.mp ha with hza | ha
    · rw [hza]; exact hzS
    · obtain ⟨i, hi⟩ := mem_cells.mp (Finset.mem_of_mem_erase ha)
      rw [← hi]
      exact hmem i
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hza | ha
    · rcases Finset.mem_insert.mp hb with hzb | hb
      · rw [hza, hzb] at hab; exact absurd hab (lt_irrefl _)
      · obtain ⟨hbne, hbJ⟩ := Finset.mem_erase.mp hb
        obtain ⟨i, hi⟩ := mem_cells.mp hbJ
        have hiz : i ≠ j0 := by intro h'; exact hbne (by rw [← hi, h'])
        have h1 := hzrow i hiz
        rw [hza, ← hi] at hab
        exact absurd h1 (not_lt.mpr (le_of_lt hab))
    · rcases Finset.mem_insert.mp hb with hzb | hb
      · obtain ⟨hane, haJ⟩ := Finset.mem_erase.mp ha
        obtain ⟨i, hi⟩ := mem_cells.mp haJ
        have hiz : i ≠ j0 := by intro h'; exact hane (by rw [← hi, h'])
        have hci := hzcol i hiz
        rw [← hi, hzb]
        exact hci
      · exact cells_isInc hrow hcol a (Finset.mem_of_mem_erase ha) b
          (Finset.mem_of_mem_erase hb) hab
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hzne h.symm
    · exact (Finset.mem_erase.mp h).1 rfl


/-- A cell with column value `0` sits at the last index of a strictly decreasing
chain. -/
lemma lt_of_ne_of_val_zero_dec {k : ℕ} {g : Fin k → Fin n}
    (hg : ∀ i j : Fin k, i < j → g j < g i) {i j : Fin k} (h : (g i).val = 0)
    (hne : j ≠ i) : j < i := by
  by_contra hcon
  have hle : i ≤ j := not_lt.mp hcon
  rcases lt_or_eq_of_le hle with hlt | heq
  · have h1 := hg i j hlt
    rw [Fin.lt_def] at h1
    omega
  · exact absurd heq.symm hne

/-- A cell with column value `n - 1` sits at the first index of a strictly decreasing
chain. -/
lemma gt_of_ne_of_val_last_dec {k : ℕ} {g : Fin k → Fin n}
    (hg : ∀ i j : Fin k, i < j → g j < g i) {i j : Fin k} (h : (g i).val = n - 1)
    (hne : j ≠ i) : i < j := by
  by_contra hcon
  have hle : j ≤ i := not_lt.mp hcon
  rcases lt_or_eq_of_le hle with hlt | heq
  · have h1 := hg j i hlt
    rw [Fin.lt_def] at h1
    have := j.isLt
    omega
  · exact absurd heq hne

/-- A cell with value `n - 1` in a strictly increasing chain of length at least two is not
the first cell of the chain. -/
lemma pos_of_val_last {k : ℕ} {f : Fin k → Fin n}
    (hf : ∀ i j : Fin k, i < j → f i < f j) {i : Fin k} (h : (f i).val = n - 1)
    (hk : 2 ≤ k) : 1 ≤ i.val := by
  have hk1 : 1 < k := by omega
  by_contra hcon
  have h0 : i.val = 0 := by omega
  have hlt : i < (⟨1, hk1⟩ : Fin k) := by rw [Fin.lt_def]; simp only [h0]; omega
  have h1 := hf i ⟨1, hk1⟩ hlt
  rw [Fin.lt_def] at h1
  have h2 := (f ⟨1, hk1⟩).isLt
  omega

end Submission.Obl.boundary_not_both

/-! ## The theorem -/

theorem Submission.boundary_not_both : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)) (partition : Finset (Imo2025P6.Matilda n all_black)), Imo2025P6.IsValidConfiguration n all_black partition → ∀ (L : ℕ) (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → ∀ (D : ℕ) (row2 col2 : Fin D → Fin n), (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → ∀ (r c : Fin n), (r, c) ∈ all_black → (r.val = 0 ∨ r.val = n - 1 ∨ c.val = 0 ∨ c.val = n - 1) → ¬((∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r ∧ col' i = c) ∧ (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r ∧ col' i = c)) := by
  intro n _ hn all_black partition hvalid L row col hmem hrowmono hcolmono hLmax
    D row2 col2 hmem2 hrowmono2 hcolmono2 hDmax r c hrc hbound
  obtain ⟨hcard, hrowinj, hcolinj, _⟩ := hvalid
  rintro ⟨hLess, hDess⟩
  -- ## elementary cardinality facts
  have hcard2 : 2 ≤ all_black.card := by rw [hcard]; exact hn
  have hex : ∃ q ∈ all_black, q ≠ (r, c) := by
    by_contra h
    push_neg at h
    have hsub : all_black ⊆ {(r, c)} := by
      intro q hq
      exact Finset.mem_singleton.mpr (h q hq)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  have hLpos : 1 ≤ L := hLmax 1 (fun _ => r) (fun _ => c) (fun _ => hrc)
    (fun i j hij => absurd (Fin.lt_def.mp hij) (by have := i.isLt; omega))
    (fun i j hij => absurd (Fin.lt_def.mp hij) (by have := i.isLt; omega))
  have hL2 : 2 ≤ L := by
    by_contra h
    have hL1 : L = 1 := by omega
    obtain ⟨q, hqmem, hqne⟩ := hex
    rw [hL1] at hLess
    obtain ⟨i, hi1, hi2⟩ := hLess (fun _ : Fin 1 => q.1) (fun _ : Fin 1 => q.2)
      (fun _ => hqmem)
      (fun i j hij => absurd (Fin.lt_def.mp hij) (by have := i.isLt; omega))
      (fun i j hij => absurd (Fin.lt_def.mp hij) (by have := i.isLt; omega))
    exact hqne (Prod.ext hi1 hi2)
  have hDpos : 1 ≤ D := hDmax 1 (fun _ => r) (fun _ => c) (fun _ => hrc)
    (fun i j hij => absurd (Fin.lt_def.mp hij) (by have := i.isLt; omega))
    (fun i j hij => absurd (Fin.lt_def.mp hij) (by have := i.isLt; omega))
  have hD2 : 2 ≤ D := by
    by_contra h
    have hD1 : D = 1 := by omega
    obtain ⟨q, hqmem, hqne⟩ := hex
    rw [hD1] at hDess
    obtain ⟨i, hi1, hi2⟩ := hDess (fun _ : Fin 1 => q.1) (fun _ : Fin 1 => q.2)
      (fun _ => hqmem)
      (fun i j hij => absurd (Fin.lt_def.mp hij) (by have := i.isLt; omega))
      (fun i j hij => absurd (Fin.lt_def.mp hij) (by have := i.isLt; omega))
    exact hqne (Prod.ext hi1 hi2)
  -- ## a chain of length `D` (resp. `L`) missing `(r, c)` is impossible
  have contra_dec : ∀ C : Finset (Imo2025P6.Point n), C.card = D → C ⊆ all_black →
      Submission.Obl.boundary_not_both.IsDecC C → (r, c) ∉ C → False := by
    intro C hCc hCsub hCdec hCnot
    obtain ⟨pt, hptC, hptrow⟩ :=
      Submission.Obl.monotone_chains.chain_enum all_black hCc hCsub hrowinj
    have hres := hDess (fun i => (pt i).1) (fun i => (pt i).2)
      (fun i => hCsub (hptC i))
      (fun i j hij => hptrow i j hij)
      (fun i j hij => hCdec (pt i) (hptC i) (pt j) (hptC j) (hptrow i j hij))
    obtain ⟨i, hi1, hi2⟩ := hres
    have hpt : pt i = (r, c) := Prod.ext hi1 hi2
    exact hCnot (by rw [← hpt]; exact hptC i)
  have contra_inc : ∀ C : Finset (Imo2025P6.Point n), C.card = L → C ⊆ all_black →
      Submission.Obl.boundary_not_both.IsIncC C → (r, c) ∉ C → False := by
    intro C hCc hCsub hCinc hCnot
    obtain ⟨pt, hptC, hptrow⟩ :=
      Submission.Obl.monotone_chains.chain_enum all_black hCc hCsub hrowinj
    have hres := hLess (fun i => (pt i).1) (fun i => (pt i).2)
      (fun i => hCsub (hptC i))
      (fun i j hij => hptrow i j hij)
      (fun i j hij => hCinc (pt i) (hptC i) (pt j) (hptC j) (hptrow i j hij))
    obtain ⟨i, hi1, hi2⟩ := hres
    have hpt : pt i = (r, c) := Prod.ext hi1 hi2
    exact hCnot (by rw [← hpt]; exact hptC i)
  -- ## the four boundary cases
  rcases hbound with hr0 | hrlast | hc0 | hclast
  · -- ### Case `r = 0`: `p` is the first cell of both witness chains
    obtain ⟨i0, hi0r, hi0c⟩ := hLess row col hmem hrowmono hcolmono
    have hi0v : i0.val = 0 := Submission.Obl.boundary_not_both.idx_val_zero hrowmono (by rw [hi0r]; exact hr0)
    obtain ⟨j0, hj0r, hj0c⟩ := hDess row2 col2 hmem2 hrowmono2 hcolmono2
    have hj0v : j0.val = 0 := Submission.Obl.boundary_not_both.idx_val_zero hrowmono2 (by rw [hj0r]; exact hr0)
    let i1 : Fin L := ⟨1, by omega⟩
    let j1 : Fin D := ⟨1, by omega⟩
    have hi1v : i1.val = 1 := rfl
    have hj1v : j1.val = 1 := rfl
    have hi0i1 : i0 < i1 := by rw [Fin.lt_def, hi1v]; omega
    have hj0j1 : j0 < j1 := by rw [Fin.lt_def, hj1v]; omega
    have hlei1 : ∀ i : Fin L, i ≠ i0 → i1 ≤ i := by
      intro i hi
      rw [Fin.le_def, hi1v]
      have hv : i.val ≠ 0 := fun h => hi (Fin.ext (by rw [h, hi0v]))
      omega
    have hlej1 : ∀ i : Fin D, i ≠ j0 → j1 ≤ i := by
      intro i hi
      rw [Fin.le_def, hj1v]
      have hv : i.val ≠ 0 := fun h => hi (Fin.ext (by rw [h, hj0v]))
      omega
    have hcol01 : col i0 < col i1 := hcolmono i0 i1 hi0i1
    have hcol201 : col2 j1 < col2 j0 := hcolmono2 j0 j1 hj0j1
    have hxmem : (row i1, col i1) ∈ all_black := hmem i1
    have hymem : (row2 j1, col2 j1) ∈ all_black := hmem2 j1
    have hrowsne : row i1 ≠ row2 j1 := by
      intro heq
      have hq : (row i1, col i1) = (row2 j1, col2 j1) :=
        hrowinj _ hxmem _ hymem (by rw [heq])
      have h2 : col i1 = col2 j1 := by simpa using congrArg Prod.snd hq
      have hbad : col i1 < col i1 := by
        calc col i1 = col2 j1 := h2
          _ < col2 j0 := hcol201
          _ = col i0 := by rw [hj0c, hi0c]
          _ < col i1 := hcol01
      exact absurd hbad (lt_irrefl _)
    rcases lt_or_gt_of_ne hrowsne with hxy | hyx
    · -- `row x < row y`: a decreasing chain of length `D` missing `p`
      have hpre := Submission.Obl.boundary_not_both.dec_insert_prepend
        (S := all_black) (row := row2) (col := col2)
        hmem2 hrowmono2 hcolmono2 j0 (z := (row i1, col i1)) hxmem
        (fun i hi => lt_of_lt_of_le hxy (Submission.Obl.boundary_not_both.mono_of_lt hrowmono2 j1 i (hlej1 i hi)))
        (fun i hi =>
          calc col2 i ≤ col2 j1 := Submission.Obl.boundary_not_both.mono_of_lt_dec hcolmono2 j1 i (hlej1 i hi)
            _ < col2 j0 := hcol201
            _ = col i0 := by rw [hj0c, hi0c]
            _ < col i1 := hcol01)
        (fun hzz => by
          have h2 : col i1 = col2 j0 := by simpa using congrArg Prod.snd hzz
          have hbad : col i1 < col i1 := by
            calc col i1 = col2 j0 := h2
              _ = col i0 := by rw [hj0c, hi0c]
              _ < col i1 := hcol01
          exact absurd hbad (lt_irrefl _))
      obtain ⟨C, hCcard, hCsub, hCdec, hCnot⟩ := hpre
      exact contra_dec C hCcard hCsub hCdec
        (by rwa [show (row2 j0, col2 j0) = (r, c) from Prod.ext hj0r hj0c] at hCnot)
    · -- `row y < row x`: an increasing chain of length `L` missing `p`
      have hpre := Submission.Obl.boundary_not_both.inc_insert_prepend
        (S := all_black) (row := row) (col := col)
        hmem hrowmono hcolmono i0 (z := (row2 j1, col2 j1)) hymem
        (fun i hi => lt_of_lt_of_le hyx (Submission.Obl.boundary_not_both.mono_of_lt hrowmono i1 i (hlei1 i hi)))
        (fun i hi =>
          calc col2 j1 < col2 j0 := hcol201
            _ = col i0 := by rw [hj0c, hi0c]
            _ < col i1 := hcol01
            _ ≤ col i := Submission.Obl.boundary_not_both.mono_of_lt hcolmono i1 i (hlei1 i hi))
        (fun hzz => by
          have h2 : col2 j1 = col i0 := by simpa using congrArg Prod.snd hzz
          have hbad : col2 j1 < col2 j1 := by
            calc col2 j1 = col i0 := h2
              _ = col2 j0 := by rw [hi0c, hj0c]
              _ > col2 j1 := hcol201
          exact absurd hbad (lt_irrefl _))
      obtain ⟨C, hCcard, hCsub, hCinc, hCnot⟩ := hpre
      exact contra_inc C hCcard hCsub hCinc
        (by rwa [show (row i0, col i0) = (r, c) from Prod.ext hi0r hi0c] at hCnot)
  · -- ### Case `r = n - 1`: `p` is the last cell of both witness chains
    obtain ⟨i0, hi0r, hi0c⟩ := hLess row col hmem hrowmono hcolmono
    have hi0last : (row i0).val = n - 1 := by rw [hi0r]; exact hrlast
    obtain ⟨j0, hj0r, hj0c⟩ := hDess row2 col2 hmem2 hrowmono2 hcolmono2
    have hj0last : (row2 j0).val = n - 1 := by rw [hj0r]; exact hrlast
    have hi0v : 1 ≤ i0.val := Submission.Obl.boundary_not_both.pos_of_val_last hrowmono hi0last hL2
    have hj0v : 1 ≤ j0.val := Submission.Obl.boundary_not_both.pos_of_val_last hrowmono2 hj0last hD2
    let ip : Fin L := ⟨i0.val - 1, by have := i0.isLt; omega⟩
    let jp : Fin D := ⟨j0.val - 1, by have := j0.isLt; omega⟩
    have hipv : ip.val = i0.val - 1 := rfl
    have hjpv : jp.val = j0.val - 1 := rfl
    have hip_lt : ip < i0 := by rw [Fin.lt_def, hipv]; omega
    have hjp_lt : jp < j0 := by rw [Fin.lt_def, hjpv]; omega
    have hleip : ∀ i : Fin L, i ≠ i0 → i ≤ ip := by
      intro i hi
      rw [Fin.le_def, hipv]
      have := Submission.Obl.boundary_not_both.lt_of_ne_of_val_last hrowmono hi0last hi
      rw [Fin.lt_def] at this
      omega
    have hlejp : ∀ i : Fin D, i ≠ j0 → i ≤ jp := by
      intro i hi
      rw [Fin.le_def, hjpv]
      have := Submission.Obl.boundary_not_both.lt_of_ne_of_val_last hrowmono2 hj0last hi
      rw [Fin.lt_def] at this
      omega
    have hcoip : col ip < col i0 := hcolmono ip i0 hip_lt
    have hcojp : col2 j0 < col2 jp := hcolmono2 jp j0 hjp_lt
    have hxmem : (row ip, col ip) ∈ all_black := hmem ip
    have hymem : (row2 jp, col2 jp) ∈ all_black := hmem2 jp
    have hrowsne : row ip ≠ row2 jp := by
      intro heq
      have hq : (row ip, col ip) = (row2 jp, col2 jp) :=
        hrowinj _ hxmem _ hymem (by rw [heq])
      have h2 : col ip = col2 jp := by simpa using congrArg Prod.snd hq
      have hbad : col ip < col ip := by
        calc col ip = col2 jp := h2
          _ > col2 j0 := hcojp
          _ = col i0 := by rw [hj0c, hi0c]
          _ > col ip := hcoip
      exact absurd hbad (lt_irrefl _)
    rcases lt_or_gt_of_ne hrowsne with hxy | hyx
    · -- `row x < row y`: append `y` to the increasing chain
      have hpre := Submission.Obl.boundary_not_both.inc_insert_append
        (S := all_black) (row := row) (col := col)
        hmem hrowmono hcolmono i0 (z := (row2 jp, col2 jp)) hymem
        (fun i hi => lt_of_le_of_lt (Submission.Obl.boundary_not_both.mono_of_lt hrowmono i ip (hleip i hi)) hxy)
        (fun i hi =>
          calc col i ≤ col ip := Submission.Obl.boundary_not_both.mono_of_lt hcolmono i ip (hleip i hi)
            _ < col i0 := hcoip
            _ = c := hi0c
            _ = col2 j0 := hj0c.symm
            _ < col2 jp := hcojp)
        (fun hzz => by
          have h2 : col2 jp = col i0 := by simpa using congrArg Prod.snd hzz
          have hbad : col2 jp < col2 jp := by
            calc col2 jp = col i0 := h2
              _ = col2 j0 := by rw [hi0c, hj0c]
              _ < col2 jp := hcojp
          exact absurd hbad (lt_irrefl _))
      obtain ⟨C, hCcard, hCsub, hCinc, hCnot⟩ := hpre
      exact contra_inc C hCcard hCsub hCinc
        (by rwa [show (row i0, col i0) = (r, c) from Prod.ext hi0r hi0c] at hCnot)
    · -- `row y < row x`: append `x` to the decreasing chain
      have hpre := Submission.Obl.boundary_not_both.dec_insert_append
        (S := all_black) (row := row2) (col := col2)
        hmem2 hrowmono2 hcolmono2 j0 (z := (row ip, col ip)) hxmem
        (fun i hi => lt_of_le_of_lt (Submission.Obl.boundary_not_both.mono_of_lt hrowmono2 i jp (hlejp i hi)) hyx)
        (fun i hi =>
          calc col ip < col i0 := hcoip
            _ = c := hi0c
            _ = col2 j0 := hj0c.symm
            _ < col2 i := hcolmono2 i j0
                (Submission.Obl.boundary_not_both.lt_of_ne_of_val_last hrowmono2 hj0last hi))
        (fun hzz => by
          have h2 : col ip = col2 j0 := by simpa using congrArg Prod.snd hzz
          have hbad : col ip < col ip := by
            calc col ip = col2 j0 := h2
              _ = col i0 := by rw [hj0c, hi0c]
              _ > col ip := hcoip
          exact absurd hbad (lt_irrefl _))
      obtain ⟨C, hCcard, hCsub, hCdec, hCnot⟩ := hpre
      exact contra_dec C hCcard hCsub hCdec
        (by rwa [show (row2 j0, col2 j0) = (r, c) from Prod.ext hj0r hj0c] at hCnot)
  · -- ### Case `c = 0`: `p` first in the increasing, last in the decreasing chain
    obtain ⟨i0, hi0r, hi0c⟩ := hLess row col hmem hrowmono hcolmono
    have hi0v : i0.val = 0 := Submission.Obl.boundary_not_both.idx_val_zero hcolmono (by rw [hi0c]; exact hc0)
    obtain ⟨j0, hj0r, hj0c⟩ := hDess row2 col2 hmem2 hrowmono2 hcolmono2
    have hj0z : (col2 j0).val = 0 := by rw [hj0c]; exact hc0
    have hj0lt : ∀ i : Fin D, i ≠ j0 → i < j0 := fun i hi =>
      Submission.Obl.boundary_not_both.lt_of_ne_of_val_zero_dec hcolmono2 hj0z hi
    have hj0pos : 1 ≤ j0.val := by
      have hD1 : 1 < D := by omega
      by_contra hcon
      have h0 : j0.val = 0 := by omega
      have hlt : j0 < (⟨1, hD1⟩ : Fin D) := by rw [Fin.lt_def]; simp only [h0]; omega
      have h1 := hcolmono2 j0 ⟨1, hD1⟩ hlt
      rw [Fin.lt_def] at h1
      omega
    let i1 : Fin L := ⟨1, by omega⟩
    let jp : Fin D := ⟨j0.val - 1, by have := j0.isLt; omega⟩
    have hi1v : i1.val = 1 := rfl
    have hjpv : jp.val = j0.val - 1 := rfl
    have hi0i1 : i0 < i1 := by rw [Fin.lt_def, hi1v]; omega
    have hjp_lt : jp < j0 := by rw [Fin.lt_def, hjpv]; omega
    have hlei1 : ∀ i : Fin L, i ≠ i0 → i1 ≤ i := by
      intro i hi
      rw [Fin.le_def, hi1v]
      have hv : i.val ≠ 0 := fun h => hi (Fin.ext (by rw [h, hi0v]))
      omega
    have hlejp : ∀ i : Fin D, i ≠ j0 → i ≤ jp := by
      intro i hi
      rw [Fin.le_def, hjpv]
      have h := hj0lt i hi
      rw [Fin.lt_def] at h
      omega
    have hcol01 : col i0 < col i1 := hcolmono i0 i1 hi0i1
    have hcojp : col2 j0 < col2 jp := hcolmono2 jp j0 hjp_lt
    have hroip : row2 jp < row2 j0 := hrowmono2 jp j0 hjp_lt
    have hxmem : (row i1, col i1) ∈ all_black := hmem i1
    have hymem : (row2 jp, col2 jp) ∈ all_black := hmem2 jp
    have hcolsne : col i1 ≠ col2 jp := by
      intro heq
      have hq : (row i1, col i1) = (row2 jp, col2 jp) :=
        hcolinj _ hxmem _ hymem (by rw [heq])
      have h2 : row i1 = row2 jp := by simpa using congrArg Prod.fst hq
      have hbad : row i1 < row i1 := by
        calc row i1 = row2 jp := h2
          _ < row2 j0 := hroip
          _ = row i0 := by rw [hj0r, hi0r]
          _ < row i1 := hrowmono i0 i1 hi0i1
      exact absurd hbad (lt_irrefl _)
    rcases lt_or_gt_of_ne hcolsne with hlt | hlt
    · -- `col x < col y`: append `x` to the decreasing chain
      have hpre := Submission.Obl.boundary_not_both.dec_insert_append
        (S := all_black) (row := row2) (col := col2)
        hmem2 hrowmono2 hcolmono2 j0 (z := (row i1, col i1)) hxmem
        (fun i hi =>
          calc row2 i ≤ row2 jp := Submission.Obl.boundary_not_both.mono_of_lt hrowmono2 i jp (hlejp i hi)
            _ < row2 j0 := hroip
            _ = row i0 := by rw [hj0r, hi0r]
            _ < row i1 := hrowmono i0 i1 hi0i1)
        (fun i hi => lt_of_lt_of_le hlt (Submission.Obl.boundary_not_both.mono_of_lt_dec hcolmono2 i jp (hlejp i hi)))
        (fun hzz => by
          have h2 : col i1 = col2 j0 := by simpa using congrArg Prod.snd hzz
          have hbad : col i1 < col i1 := by
            calc col i1 = col2 j0 := h2
              _ = col i0 := by rw [hj0c, hi0c]
              _ < col i1 := hcol01
          exact absurd hbad (lt_irrefl _))
      obtain ⟨C, hCcard, hCsub, hCdec, hCnot⟩ := hpre
      exact contra_dec C hCcard hCsub hCdec
        (by rwa [show (row2 j0, col2 j0) = (r, c) from Prod.ext hj0r hj0c] at hCnot)
    · -- `col y < col x`: prepend `y` to the increasing chain
      have hpre := Submission.Obl.boundary_not_both.inc_insert_prepend
        (S := all_black) (row := row) (col := col)
        hmem hrowmono hcolmono i0 (z := (row2 jp, col2 jp)) hymem
        (fun i hi =>
          calc row2 jp < row2 j0 := hroip
            _ = row i0 := by rw [hj0r, hi0r]
            _ ≤ row i := Submission.Obl.boundary_not_both.mono_of_lt hrowmono i0 i
                (Fin.le_def.mpr (by have := hi0v; omega)))
        (fun i hi => lt_of_lt_of_le hlt (Submission.Obl.boundary_not_both.mono_of_lt hcolmono i1 i (hlei1 i hi)))
        (fun hzz => by
          have h2 : row2 jp = row i0 := by simpa using congrArg Prod.fst hzz
          have hbad : row2 jp < row2 jp := by
            calc row2 jp = row i0 := h2
              _ = row2 j0 := by rw [hi0r, hj0r]
              _ > row2 jp := hroip
          exact absurd hbad (lt_irrefl _))
      obtain ⟨C, hCcard, hCsub, hCinc, hCnot⟩ := hpre
      exact contra_inc C hCcard hCsub hCinc
        (by rwa [show (row i0, col i0) = (r, c) from Prod.ext hi0r hi0c] at hCnot)
  · -- ### Case `c = n - 1`: `p` last in the increasing, first in the decreasing chain
    obtain ⟨i0, hi0r, hi0c⟩ := hLess row col hmem hrowmono hcolmono
    have hi0last : (col i0).val = n - 1 := by rw [hi0c]; exact hclast
    obtain ⟨j0, hj0r, hj0c⟩ := hDess row2 col2 hmem2 hrowmono2 hcolmono2
    have hj0last : (col2 j0).val = n - 1 := by rw [hj0c]; exact hclast
    have hi0lt : ∀ i : Fin L, i ≠ i0 → i < i0 := fun i hi =>
      Submission.Obl.boundary_not_both.lt_of_ne_of_val_last hcolmono hi0last hi
    have hj0lt : ∀ i : Fin D, i ≠ j0 → j0 < i := fun i hi =>
      Submission.Obl.boundary_not_both.gt_of_ne_of_val_last_dec hcolmono2 hj0last hi
    have hi0pos : 1 ≤ i0.val := by
      have hL1 : 1 < L := by omega
      by_contra hcon
      have h0 : i0.val = 0 := by omega
      have hlt : i0 < (⟨1, hL1⟩ : Fin L) := by rw [Fin.lt_def]; simp only [h0]; omega
      have h1 := hcolmono i0 ⟨1, hL1⟩ hlt
      rw [Fin.lt_def] at h1
      omega
    have hj0val0 : j0.val = 0 := by
      have hD0 : 0 < D := by omega
      by_contra hne
      have hlt := hj0lt (⟨0, hD0⟩ : Fin D) (by
        intro h
        exact hne (by rw [← h]))
      rw [Fin.lt_def] at hlt
      simp only at hlt
      omega
    let ip : Fin L := ⟨i0.val - 1, by have := i0.isLt; omega⟩
    let j1 : Fin D := ⟨1, by omega⟩
    have hipv : ip.val = i0.val - 1 := rfl
    have hj1v : j1.val = 1 := rfl
    have hip_lt : ip < i0 := by rw [Fin.lt_def, hipv]; omega
    have hj0j1 : j0 < j1 := by rw [Fin.lt_def, hj1v, hj0val0]; omega
    have hleip : ∀ i : Fin L, i ≠ i0 → i ≤ ip := by
      intro i hi
      rw [Fin.le_def, hipv]
      have h := hi0lt i hi
      rw [Fin.lt_def] at h
      omega
    have hlej1 : ∀ i : Fin D, i ≠ j0 → j1 ≤ i := by
      intro i hi
      rw [Fin.le_def, hj1v]
      have h := hj0lt i hi
      rw [Fin.lt_def] at h
      omega
    have hcoip : col ip < col i0 := hcolmono ip i0 hip_lt
    have hroip : row ip < row i0 := hrowmono ip i0 hip_lt
    have hcoj1 : col2 j1 < col2 j0 := hcolmono2 j0 j1 hj0j1
    have hxmem : (row ip, col ip) ∈ all_black := hmem ip
    have hymem : (row2 j1, col2 j1) ∈ all_black := hmem2 j1
    have hcolsne : col ip ≠ col2 j1 := by
      intro heq
      have hq : (row ip, col ip) = (row2 j1, col2 j1) :=
        hcolinj _ hxmem _ hymem (by rw [heq])
      have h2 : row ip = row2 j1 := by simpa using congrArg Prod.fst hq
      have hbad : row2 j1 < row2 j1 := by
        calc row2 j1 = row ip := h2.symm
          _ < row i0 := hroip
          _ = row2 j0 := by rw [hi0r, hj0r]
          _ < row2 j1 := hrowmono2 j0 j1 hj0j1
      exact absurd hbad (lt_irrefl _)
    rcases lt_or_gt_of_ne hcolsne with hlt | hlt
    · -- `col x < col y`: append `y` to the increasing chain
      have hpre := Submission.Obl.boundary_not_both.inc_insert_append
        (S := all_black) (row := row) (col := col)
        hmem hrowmono hcolmono i0 (z := (row2 j1, col2 j1)) hymem
        (fun i hi =>
          calc row i ≤ row ip := Submission.Obl.boundary_not_both.mono_of_lt hrowmono i ip (hleip i hi)
            _ < row i0 := hroip
            _ = row2 j0 := by rw [hi0r, hj0r]
            _ < row2 j1 := hrowmono2 j0 j1 hj0j1)
        (fun i hi =>
          calc col i ≤ col ip := Submission.Obl.boundary_not_both.mono_of_lt hcolmono i ip (hleip i hi)
            _ < col2 j1 := hlt)
        (fun hzz => by
          have h2 : row2 j1 = row i0 := by simpa using congrArg Prod.fst hzz
          have hbad : row2 j1 < row2 j1 := by
            calc row2 j1 = row i0 := h2
              _ = row2 j0 := by rw [hi0r, hj0r]
              _ < row2 j1 := hrowmono2 j0 j1 hj0j1
          exact absurd hbad (lt_irrefl _))
      obtain ⟨C, hCcard, hCsub, hCinc, hCnot⟩ := hpre
      exact contra_inc C hCcard hCsub hCinc
        (by rwa [show (row i0, col i0) = (r, c) from Prod.ext hi0r hi0c] at hCnot)
    · -- `col y < col x`: prepend `x` to the decreasing chain
      have hpre := Submission.Obl.boundary_not_both.dec_insert_prepend
        (S := all_black) (row := row2) (col := col2)
        hmem2 hrowmono2 hcolmono2 j0 (z := (row ip, col ip)) hxmem
        (fun i hi =>
          calc row ip < row i0 := hroip
            _ = row2 j0 := by rw [hi0r, hj0r]
            _ ≤ row2 i := Submission.Obl.boundary_not_both.mono_of_lt hrowmono2 j0 i (le_of_lt (hj0lt i hi)))
        (fun i hi => lt_of_le_of_lt (Submission.Obl.boundary_not_both.mono_of_lt_dec hcolmono2 j1 i (hlej1 i hi)) hlt)
        (fun hzz => by
          have h2 : col ip = col2 j0 := by simpa using congrArg Prod.snd hzz
          have hbad : col ip < col ip := by
            calc col ip = col2 j0 := h2
              _ = col i0 := by rw [hj0c, hi0c]
              _ > col ip := hcoip
          exact absurd hbad (lt_irrefl _))
      obtain ⟨C, hCcard, hCsub, hCdec, hCnot⟩ := hpre
      exact contra_dec C hCcard hCsub hCdec
        (by rwa [show (row2 j0, col2 j0) = (r, c) from Prod.ext hj0r hj0c] at hCnot)
