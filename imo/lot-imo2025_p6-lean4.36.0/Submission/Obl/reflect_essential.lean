import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.reflect_essential`

Chain transport under horizontal reflection.  If `B'` is the reflection of `B`, i.e.
`(r, c) ∈ B' ↔ (r, rev c) ∈ B` for all cells, then reflecting the column of a chain is a
bijection

* between the decreasing chains of `B` and the increasing chains of `B'`, and
* between the increasing chains of `B` and the decreasing chains of `B'`,

which preserves the row and the index order and reverses the column.  Consequently the cell
`(r, c)` lies on every decreasing (resp. increasing) chain of length `ℓ` in `B` exactly when
its reflection `(r, rev c)` lies on every increasing (resp. decreasing) chain of length `ℓ`
in `B'`.
-/

namespace Submission.Obl.reflect_essential

variable {n : ℕ} {ℓ : ℕ} {B B' : Finset (Imo2025P6.Point n)}

/-- Reflecting the columns of a decreasing chain of `B` yields an increasing chain of `B'`. -/
theorem dec_chain_reflect
    (h : ∀ (r c : Fin n), ((r, c) ∈ B' ↔ (r, Fin.rev c) ∈ B))
    {row col : Fin ℓ → Fin n}
    (hmem : ∀ i : Fin ℓ, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin ℓ, i < j → row i < row j)
    (hcol : ∀ i j : Fin ℓ, i < j → col j < col i) :
    (∀ i : Fin ℓ, (row i, Fin.rev (col i)) ∈ B') ∧
      (∀ i j : Fin ℓ, i < j → row i < row j) ∧
      (∀ i j : Fin ℓ, i < j → Fin.rev (col i) < Fin.rev (col j)) := by
  refine ⟨fun i => ?_, hrow, fun i j hij => Fin.rev_lt_rev.mpr (hcol i j hij)⟩
  exact (h (row i) (Fin.rev (col i))).mpr (by simpa using hmem i)

/-- Reflecting the columns of an increasing chain of `B'` yields a decreasing chain of `B`. -/
theorem inc_chain_reflect
    (h : ∀ (r c : Fin n), ((r, c) ∈ B' ↔ (r, Fin.rev c) ∈ B))
    {row col : Fin ℓ → Fin n}
    (hmem : ∀ i : Fin ℓ, (row i, col i) ∈ B')
    (hrow : ∀ i j : Fin ℓ, i < j → row i < row j)
    (hcol : ∀ i j : Fin ℓ, i < j → col i < col j) :
    (∀ i : Fin ℓ, (row i, Fin.rev (col i)) ∈ B) ∧
      (∀ i j : Fin ℓ, i < j → row i < row j) ∧
      (∀ i j : Fin ℓ, i < j → Fin.rev (col j) < Fin.rev (col i)) := by
  refine ⟨fun i => (h (row i) (col i)).mp (hmem i), hrow,
    fun i j hij => Fin.rev_lt_rev.mpr (hcol i j hij)⟩

end Submission.Obl.reflect_essential

theorem Submission.reflect_essential : ∀ (n : ℕ) [NeZero n] (B B' : Finset (Imo2025P6.Point n)), (∀ (r c : Fin n), ((r, c) ∈ B' ↔ (r, Fin.rev c) ∈ B)) → ∀ (ℓ : ℕ) (r c : Fin n), ((∀ (row col : Fin ℓ → Fin n), (∀ i : Fin ℓ, (row i, col i) ∈ B) → (∀ i j : Fin ℓ, i < j → row i < row j) → (∀ i j : Fin ℓ, i < j → col j < col i) → ∃ i : Fin ℓ, row i = r ∧ col i = c) ↔ (∀ (row col : Fin ℓ → Fin n), (∀ i : Fin ℓ, (row i, col i) ∈ B') → (∀ i j : Fin ℓ, i < j → row i < row j) → (∀ i j : Fin ℓ, i < j → col i < col j) → ∃ i : Fin ℓ, row i = r ∧ col i = Fin.rev c)) ∧ ((∀ (row col : Fin ℓ → Fin n), (∀ i : Fin ℓ, (row i, col i) ∈ B) → (∀ i j : Fin ℓ, i < j → row i < row j) → (∀ i j : Fin ℓ, i < j → col i < col j) → ∃ i : Fin ℓ, row i = r ∧ col i = c) ↔ (∀ (row col : Fin ℓ → Fin n), (∀ i : Fin ℓ, (row i, col i) ∈ B') → (∀ i j : Fin ℓ, i < j → row i < row j) → (∀ i j : Fin ℓ, i < j → col j < col i) → ∃ i : Fin ℓ, row i = r ∧ col i = Fin.rev c)) := by
  intro n _ B B' h ℓ r c
  -- the reflection relation read from `B` to `B'`
  have h' : ∀ (r c : Fin n), ((r, c) ∈ B ↔ (r, Fin.rev c) ∈ B') :=
    fun r c => by simpa using (h r (Fin.rev c)).symm
  constructor
  · -- decreasing chains of `B` are exactly the reflections of increasing chains of `B'`
    constructor
    · intro H row col hmem hrow hcol
      obtain ⟨hmem', hrow', hcol'⟩ :=
        Submission.Obl.reflect_essential.inc_chain_reflect h hmem hrow hcol
      obtain ⟨i, hi⟩ := H row (fun i => Fin.rev (col i)) hmem' hrow' hcol'
      exact ⟨i, hi.1, by simpa using congrArg Fin.rev hi.2⟩
    · intro H row col hmem hrow hcol
      obtain ⟨hmem', hrow', hcol'⟩ :=
        Submission.Obl.reflect_essential.dec_chain_reflect h hmem hrow hcol
      obtain ⟨i, hi⟩ := H row (fun i => Fin.rev (col i)) hmem' hrow' hcol'
      exact ⟨i, hi.1, Fin.rev_injective hi.2⟩
  · -- increasing chains of `B` are exactly the reflections of decreasing chains of `B'`
    constructor
    · intro H row col hmem hrow hcol
      obtain ⟨hmem', hrow', hcol'⟩ :=
        Submission.Obl.reflect_essential.dec_chain_reflect (B := B') (B' := B) h'
          hmem hrow hcol
      obtain ⟨i, hi⟩ := H row (fun i => Fin.rev (col i)) hmem' hrow' hcol'
      exact ⟨i, hi.1, by simpa using congrArg Fin.rev hi.2⟩
    · intro H row col hmem hrow hcol
      obtain ⟨hmem', hrow', hcol'⟩ :=
        Submission.Obl.reflect_essential.inc_chain_reflect (B := B') (B' := B) h'
          hmem hrow hcol
      obtain ⟨i, hi⟩ := H row (fun i => Fin.rev (col i)) hmem' hrow' hcol'
      exact ⟨i, hi.1, Fin.rev_injective hi.2⟩
