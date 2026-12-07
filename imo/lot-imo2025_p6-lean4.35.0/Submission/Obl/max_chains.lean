import Mathlib
import ChallengeDeps
import Submission.Obl.monotone_chains
set_option linter.unusedVariables false

/-!
# `Submission.max_chains`

Maximum chains exist: every configuration has an increasing chain whose length is at least
that of every increasing chain, and a decreasing chain whose length is at least that of
every decreasing chain.

The combinatorial content is supplied by the library module
`Submission.Obl.monotone_chains`, which defines the maximal lengths `incMax S` and `decMax S`
of increasing and decreasing chains of a finite set `S` of cells and produces chains of
those lengths (`exists_inc_chain`, `exists_dec_chain`, `chain_to_functions_inc`,
`chain_to_functions_dec`). Here we transfer those results to the function presentation of
the statement:

* a chain given by functions `row col : Fin L → Fin n` is turned into its finset of cells
  `chainFinset row col`; strict monotonicity of the rows makes this an injection, so the
  finset has `L` cells and is an increasing (resp. decreasing) chain of `S`, hence
  `L ≤ incMax S` (resp. `L ≤ decMax S`);
* conversely a chain of cardinality `incMax S` is enumerated by increasing row and gives
  functions `Fin (incMax S) → Fin n`.

Only the row/column injectivity of the configuration (`IsValidConfiguration`) is used; the
tiling data is irrelevant here.
-/

namespace Submission.Obl.max_chains

open Finset

variable {n : ℕ}

/-- The finset of cells of a chain given by functions `row, col : Fin L → Fin n`. -/
def chainFinset {L : ℕ} (row col : Fin L → Fin n) : Finset (Imo2025P6.Point n) :=
  univ.image fun i => (row i, col i)

lemma mem_chainFinset {L : ℕ} {row col : Fin L → Fin n} {p : Imo2025P6.Point n} :
    p ∈ chainFinset row col ↔ ∃ i : Fin L, (row i, col i) = p := by
  simp [chainFinset]

lemma chainFinset_card {L : ℕ} {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    (chainFinset row col).card = L := by
  rw [chainFinset, Finset.card_image_of_injOn]
  · simp
  · intro i _ j _ hij
    have hrij : row i = row j := congrArg Prod.fst hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hlt := hrow i j h
      rw [hrij] at hlt
      exact absurd hlt (lt_irrefl _)
    · have hlt := hrow j i h
      rw [hrij] at hlt
      exact absurd hlt (lt_irrefl _)

lemma chainFinset_subset (S : Finset (Imo2025P6.Point n)) {L : ℕ} {row col : Fin L → Fin n}
    (hmem : ∀ i, (row i, col i) ∈ S) : chainFinset row col ⊆ S := by
  intro p hp
  rw [mem_chainFinset] at hp
  obtain ⟨i, rfl⟩ := hp
  exact hmem i

lemma chainFinset_isIncChain {L : ℕ} {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j) :
    Submission.Obl.monotone_chains.IsIncChain (chainFinset row col) := by
  intro x hx y hy hxy
  rw [mem_chainFinset] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : i < j := by
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · subst j
      exact absurd hxy (lt_irrefl _)
    · have hlt := hrow j i h
      exact absurd hxy (not_lt.mpr (le_of_lt hlt))
  exact hcol i j hij

lemma chainFinset_isDecChain {L : ℕ} {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col j < col i) :
    Submission.Obl.monotone_chains.IsDecChain (chainFinset row col) := by
  intro x hx y hy hxy
  rw [mem_chainFinset] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : i < j := by
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · subst j
      exact absurd hxy (lt_irrefl _)
    · have hlt := hrow j i h
      exact absurd hxy (not_lt.mpr (le_of_lt hlt))
  exact hcol i j hij

/-- Any increasing chain of `S` given by functions has length at most `incMax S`. -/
lemma le_incMax (S : Finset (Imo2025P6.Point n)) {L : ℕ} {row col : Fin L → Fin n}
    (hmem : ∀ i, (row i, col i) ∈ S)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j) :
    L ≤ Submission.Obl.monotone_chains.incMax S := by
  classical
  have hmem' : chainFinset row col ∈
      S.powerset.filter (fun C => Submission.Obl.monotone_chains.IsIncChain C) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨chainFinset_subset S hmem, chainFinset_isIncChain hrow hcol⟩
  calc L = (chainFinset row col).card := (chainFinset_card hrow).symm
    _ ≤ (S.powerset.filter
          (fun C => Submission.Obl.monotone_chains.IsIncChain C)).sup Finset.card :=
        Finset.le_sup hmem'
    _ = Submission.Obl.monotone_chains.incMax S := rfl

/-- Any decreasing chain of `S` given by functions has length at most `decMax S`. -/
lemma le_decMax (S : Finset (Imo2025P6.Point n)) {L : ℕ} {row col : Fin L → Fin n}
    (hmem : ∀ i, (row i, col i) ∈ S)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col j < col i) :
    L ≤ Submission.Obl.monotone_chains.decMax S := by
  classical
  have hmem' : chainFinset row col ∈
      S.powerset.filter (fun C => Submission.Obl.monotone_chains.IsDecChain C) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨chainFinset_subset S hmem, chainFinset_isDecChain hrow hcol⟩
  calc L = (chainFinset row col).card := (chainFinset_card hrow).symm
    _ ≤ (S.powerset.filter
          (fun C => Submission.Obl.monotone_chains.IsDecChain C)).sup Finset.card :=
        Finset.le_sup hmem'
    _ = Submission.Obl.monotone_chains.decMax S := rfl

/-- There is an increasing chain of `S` of the maximal length `incMax S`, presented by
functions. -/
lemma exists_inc_chain_functions (S : Finset (Imo2025P6.Point n))
    (hrow : ∀ p ∈ S, ∀ q ∈ S, p.1.val = q.1.val → p = q) :
    ∃ row col : Fin (Submission.Obl.monotone_chains.incMax S) → Fin n,
      (∀ i, (row i, col i) ∈ S) ∧
      (∀ i j : Fin (Submission.Obl.monotone_chains.incMax S), i < j → row i < row j) ∧
      (∀ i j : Fin (Submission.Obl.monotone_chains.incMax S), i < j → col i < col j) := by
  obtain ⟨C, hCsub, hCchain, hCcard⟩ := Submission.Obl.monotone_chains.exists_inc_chain S
  obtain ⟨row, col, hmem, hrowmono, hcolmono⟩ :=
    Submission.Obl.monotone_chains.chain_to_functions_inc S hCcard hCsub hCchain hrow
  exact ⟨row, col, hmem, hrowmono, hcolmono⟩

/-- There is a decreasing chain of `S` of the maximal length `decMax S`, presented by
functions. -/
lemma exists_dec_chain_functions (S : Finset (Imo2025P6.Point n))
    (hrow : ∀ p ∈ S, ∀ q ∈ S, p.1.val = q.1.val → p = q) :
    ∃ row col : Fin (Submission.Obl.monotone_chains.decMax S) → Fin n,
      (∀ i, (row i, col i) ∈ S) ∧
      (∀ i j : Fin (Submission.Obl.monotone_chains.decMax S), i < j → row i < row j) ∧
      (∀ i j : Fin (Submission.Obl.monotone_chains.decMax S), i < j → col j < col i) := by
  obtain ⟨C, hCsub, hCchain, hCcard⟩ := Submission.Obl.monotone_chains.exists_dec_chain S
  obtain ⟨row, col, hmem, hrowmono, hcolmono⟩ :=
    Submission.Obl.monotone_chains.chain_to_functions_dec S hCcard hCsub hCchain hrow
  exact ⟨row, col, hmem, hrowmono, hcolmono⟩

end Submission.Obl.max_chains

theorem Submission.max_chains : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)) (partition : Finset (Imo2025P6.Matilda n all_black)), Imo2025P6.IsValidConfiguration n all_black partition → ∃ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row i < row j) ∧ (∀ i j : Fin L, i < j → col i < col j) ∧ (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row2 i < row2 j) ∧ (∀ i j : Fin D, i < j → col2 j < col2 i) ∧ (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) ∧ (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) := by
  intro n _ _ all_black partition hvalid
  obtain ⟨_, hrow, hcol, _⟩ := hvalid
  obtain ⟨row, col, hmem, hrowmono, hcolmono⟩ :=
    Submission.Obl.max_chains.exists_inc_chain_functions all_black hrow
  obtain ⟨row2, col2, hmem2, hrow2mono, hcol2mono⟩ :=
    Submission.Obl.max_chains.exists_dec_chain_functions all_black hrow
  refine ⟨Submission.Obl.monotone_chains.incMax all_black,
    Submission.Obl.monotone_chains.decMax all_black,
    row, col, row2, col2, hmem, hrowmono, hcolmono, hmem2, hrow2mono, hcol2mono, ?_, ?_⟩
  · intro L' row' col' hmem' hrow' hcol'
    exact Submission.Obl.max_chains.le_incMax all_black hmem' hrow' hcol'
  · intro D' row' col' hmem' hrow' hcol'
    exact Submission.Obl.max_chains.le_decMax all_black hmem' hrow' hcol'
