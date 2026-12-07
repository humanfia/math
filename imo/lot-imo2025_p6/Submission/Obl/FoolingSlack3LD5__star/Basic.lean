import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_counts_dec
import Submission.Obl.FoolingSlackLD5__level_seg
import Submission.Obl.FoolingSlackLD5__quadrant
import Submission.Obl.FoolingSlackLD5__flags
set_option linter.unusedVariables false

/-!
# Helpers for `Submission.FoolingSlack3LD5.star`

Two ingredients:

* uniqueness of the black cell of a row and of a column, and the resulting whiteness of a
  flag: a cell that shares its row or its column with a black cell of the board, but not both
  coordinates, is white;
* insertion of one black cell into a maximum chain: if a black cell `(r, c)` is not on the
  increasing chain `I` and sits in the right place between its cells, then `I` together with
  `(r, c)` is an increasing chain of length one more (and dually for the decreasing chain
  `J`).  The maximality hypotheses of the statement then rule this out, and with them the
  corner cell `(u - 1, v - 1)` is shown to be white.
-/

namespace Submission.Obl.FoolingSlack3LD5__star

open Imo2025P6

variable {n : ℕ}

/-! ## The only black cell of a row and of a column -/

/-- Two black cells of one row are equal, so they have the same column. -/
lemma row_unique {B : Finset (Point n)}
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {r : Fin n} {c c' : Fin n} (h1 : (r, c) ∈ B) (h2 : (r, c') ∈ B) : c = c' := by
  have h := hinj (r, c) h1 (r, c') h2 rfl
  exact (Prod.ext_iff.mp h).2

/-- Two black cells of one column are equal, so they have the same row. -/
lemma col_unique {B : Finset (Point n)}
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    {c : Fin n} {r r' : Fin n} (h1 : (r, c) ∈ B) (h2 : (r', c) ∈ B) : r = r' := by
  have h := hinj (r, c) h1 (r', c) h2 rfl
  exact (Prod.ext_iff.mp h).1

/-- No black cell shares its row, but not its column, with a black cell of the board. -/
lemma not_mem_share_row {B : Finset (Point n)}
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {r : Fin n} {c₀ : Fin n} (hb : (r, c₀) ∈ B)
    {z : Point n} (hz : z ∈ B) (hzr : z.1 = r) (hne : z.2 ≠ c₀) : False := by
  have h1 : (z.1, c₀) ∈ B := by rw [hzr]; exact hb
  exact hne (row_unique hinj hz h1)

/-- No black cell shares its column, but not its row, with a black cell of the board. -/
lemma not_mem_share_col {B : Finset (Point n)}
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    {r₀ : Fin n} {c : Fin n} (hb : (r₀, c) ∈ B)
    {z : Point n} (hz : z ∈ B) (hzc : z.2 = c) (hne : z.1 ≠ r₀) : False := by
  have h1 : (r₀, z.2) ∈ B := by rw [hzc]; exact hb
  exact hne (col_unique hinj hz h1)

/-! ## Inserting a black cell into a chain -/

open Submission.Obl.FoolingSlackOne__rigid_counts_dec in
/-- **Inserting a cell into a strictly increasing chain.** If the black cell `(r, c)` is not
already on the chain (no cell of the chain has its row or its column) and sits at the prefix
position `a` (the cells of the chain above-left of it are exactly those of index `< a`), then
the chain extended by `(r, c)` at position `a` is an increasing chain of black cells of length
one more. -/
theorem insert_inc_chain {k : ℕ} {B : Finset (Point n)}
    {row col : Fin k → Fin n} {r c : Fin n} {a : ℕ}
    (hrow : ∀ i j : Fin k, i < j → row i < row j)
    (hcol : ∀ i j : Fin k, i < j → col i < col j)
    (ha : a ≤ k)
    (hrowr : ∀ i : Fin k, (row i).val < r.val ↔ i.val < a)
    (hcolc : ∀ i : Fin k, (col i).val < c.val ↔ i.val < a)
    (hrowne : ∀ i : Fin k, row i ≠ r) (hcolne : ∀ i : Fin k, col i ≠ c)
    (hmem : ∀ i : Fin k, (row i, col i) ∈ B) (hmemx : (r, c) ∈ B) :
    ∃ (row' col' : Fin (k + 1) → Fin n),
      (∀ i, (row' i, col' i) ∈ B) ∧
        (∀ i j : Fin (k + 1), i < j → row' i < row' j) ∧
        (∀ i j : Fin (k + 1), i < j → col' i < col' j) := by
  classical
  have hak : a < k + 1 := by omega
  have hmonoR : StrictMono (Fin.insertNth (α := fun _ => Fin n) (⟨a, hak⟩ : Fin (k + 1)) r row) := by
    apply strictMono_insertNth (f := row) hrow
    · intro t ht
      exact (hrowr t).mpr ht
    · intro t ht
      have h1 : r.val ≤ (row t).val :=
        Nat.not_lt.mp (fun hc => absurd ((hrowr t).mp hc) (Nat.not_lt.mpr ht))
      have h3 : row t ≠ r := hrowne t
      have h4 : r.val ≠ (row t).val := fun he => h3 (Fin.ext he.symm)
      show r.val < (row t).val
      omega
  have hmonoC : StrictMono (Fin.insertNth (α := fun _ => Fin n) (⟨a, hak⟩ : Fin (k + 1)) c col) := by
    apply strictMono_insertNth (f := col) hcol
    · intro t ht
      exact (hcolc t).mpr ht
    · intro t ht
      have h1 : c.val ≤ (col t).val :=
        Nat.not_lt.mp (fun hc => absurd ((hcolc t).mp hc) (Nat.not_lt.mpr ht))
      have h3 : col t ≠ c := hcolne t
      have h4 : c.val ≠ (col t).val := fun he => h3 (Fin.ext he.symm)
      show c.val < (col t).val
      omega
  refine ⟨Fin.insertNth (α := fun _ => Fin n) (⟨a, hak⟩ : Fin (k + 1)) r row,
          Fin.insertNth (α := fun _ => Fin n) (⟨a, hak⟩ : Fin (k + 1)) c col, ?_, ?_, ?_⟩
  · intro t
    rcases Fin.eq_self_or_eq_succAbove (⟨a, hak⟩ : Fin (k + 1)) t with h | ⟨i, h⟩
    · subst h
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      exact hmemx
    · subst h
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hmem i
  · exact hmonoR
  · exact hmonoC

open Submission.Obl.FoolingSlackOne__rigid_counts_dec in
/-- **Inserting a cell into a strictly decreasing chain.** The decreasing chain `J` (rows
increasing, columns decreasing) extended at the prefix position `a` by a black cell that is
not on it is a decreasing chain of black cells of length one more. -/
theorem insert_dec_chain {k : ℕ} {B : Finset (Point n)}
    {row2 col2 : Fin k → Fin n} {r c : Fin n} {a : ℕ}
    (hrow : ∀ i j : Fin k, i < j → row2 i < row2 j)
    (hcol : ∀ i j : Fin k, i < j → col2 j < col2 i)
    (ha : a ≤ k)
    (hrowr : ∀ i : Fin k, (row2 i).val < r.val ↔ i.val < a)
    (hcolc : ∀ i : Fin k, c.val < (col2 i).val ↔ i.val < a)
    (hrowne : ∀ i : Fin k, row2 i ≠ r) (hcolne : ∀ i : Fin k, col2 i ≠ c)
    (hmem : ∀ i : Fin k, (row2 i, col2 i) ∈ B) (hmemx : (r, c) ∈ B) :
    ∃ (row2' col2' : Fin (k + 1) → Fin n),
      (∀ i, (row2' i, col2' i) ∈ B) ∧
        (∀ i j : Fin (k + 1), i < j → row2' i < row2' j) ∧
        (∀ i j : Fin (k + 1), i < j → col2' j < col2' i) := by
  classical
  have hak : a < k + 1 := by omega
  have hmonoR : StrictMono (Fin.insertNth (α := fun _ => Fin n) (⟨a, hak⟩ : Fin (k + 1)) r row2) := by
    apply strictMono_insertNth (f := row2) hrow
    · intro t ht
      exact (hrowr t).mpr ht
    · intro t ht
      have h1 : r.val ≤ (row2 t).val :=
        Nat.not_lt.mp (fun hc => absurd ((hrowr t).mp hc) (Nat.not_lt.mpr ht))
      have h3 : row2 t ≠ r := hrowne t
      have h4 : r.val ≠ (row2 t).val := fun he => h3 (Fin.ext he.symm)
      show r.val < (row2 t).val
      omega
  have hmonoC : StrictAnti (Fin.insertNth (α := fun _ => Fin n) (⟨a, hak⟩ : Fin (k + 1)) c col2) := by
    apply strictAnti_insertNth (f := col2) hcol
    · intro t ht
      exact (hcolc t).mpr ht
    · intro t ht
      have h1 : (col2 t).val ≤ c.val :=
        Nat.not_lt.mp (fun hc => absurd ((hcolc t).mp hc) (Nat.not_lt.mpr ht))
      have h3 : col2 t ≠ c := hcolne t
      have h4 : (col2 t).val ≠ c.val := fun he => h3 (Fin.ext he)
      show (col2 t).val < c.val
      omega
  refine ⟨Fin.insertNth (α := fun _ => Fin n) (⟨a, hak⟩ : Fin (k + 1)) r row2,
          Fin.insertNth (α := fun _ => Fin n) (⟨a, hak⟩ : Fin (k + 1)) c col2, ?_, ?_, ?_⟩
  · intro t
    rcases Fin.eq_self_or_eq_succAbove (⟨a, hak⟩ : Fin (k + 1)) t with h | ⟨i, h⟩
    · subst h
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      exact hmemx
    · subst h
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hmem i
  · exact hmonoR
  · intro i j hij
    exact hmonoC hij

end Submission.Obl.FoolingSlack3LD5__star
