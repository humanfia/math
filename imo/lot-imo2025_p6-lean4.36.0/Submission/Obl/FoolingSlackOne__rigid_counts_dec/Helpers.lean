import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_structure
set_option linter.unusedVariables false

/-!
# Helpers for `Submission.FoolingSlackOne.rigid_counts_dec`

Basic bookkeeping about the two chains: their cells are pairwise distinct, and (given that
every black cell lies on one of the two chains, which is `Submission.FoolingSlackOne.rigid_structure`,
o080) the two chains are disjoint.

The counting conclusions themselves are not here yet; see `.lot/notes/x0264.md` for the plan.
-/

namespace Submission.Obl.FoolingSlackOne__rigid_counts_dec

open Finset

variable {n : ℕ}

/-- A strictly increasing chain has pairwise distinct cells (its rows strictly increase). -/
lemma inc_chain_injective {L : ℕ} {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    Function.Injective (fun i : Fin L => (row i, col i)) := by
  intro i j h
  have hr : row i = row j := by simpa using congrArg Prod.fst h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hr (ne_of_lt (hrow i j hlt))
  · exact heq
  · exact absurd hr (ne_of_gt (hrow j i hgt))

/-- A strictly decreasing chain has pairwise distinct cells (its rows strictly increase). -/
lemma dec_chain_injective {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j) :
    Function.Injective (fun j : Fin D => (row2 j, col2 j)) := by
  intro i j h
  have hr : row2 i = row2 j := by simpa using congrArg Prod.fst h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hr (ne_of_lt (hrow2 i j hlt))
  · exact heq
  · exact absurd hr (ne_of_gt (hrow2 j i hgt))

/-- An increasing chain of length `L` has `L` distinct cells. -/
lemma inc_cells_card {L : ℕ} {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    (univ.image (fun i : Fin L => (row i, col i))).card = L := by
  rw [Finset.card_image_of_injective _ (inc_chain_injective hrow)]
  simp

/-- A decreasing chain of length `D` has `D` distinct cells. -/
lemma dec_cells_card {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j) :
    (univ.image (fun j : Fin D => (row2 j, col2 j))).card = D := by
  rw [Finset.card_image_of_injective _ (dec_chain_injective hrow2)]
  simp

/-- If the two chains cover all of `all_black` (which holds by
`Submission.FoolingSlackOne.rigid_structure`) and `L + D = n = all_black.card`, then they are
disjoint: no cell of the increasing chain is a cell of the decreasing chain. -/
lemma chains_disjoint {L D : ℕ} {all_black : Finset (Imo2025P6.Point n)}
    {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hcard : all_black.card = n) (hLD : L + D = n)
    (hI : ∀ i : Fin L, (row i, col i) ∈ all_black)
    (hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ all_black)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcover : ∀ x : Imo2025P6.Point n, x ∈ all_black →
      (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) :
    ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j) := by
  let I : Finset (Imo2025P6.Point n) := univ.image (fun i : Fin L => (row i, col i))
  let J : Finset (Imo2025P6.Point n) := univ.image (fun j : Fin D => (row2 j, col2 j))
  have hIcard : I.card = L := by
    dsimp only [I]
    exact inc_cells_card hrow
  have hJcard : J.card = D := by
    dsimp only [J]
    exact dec_cells_card hrow2
  have hunion : I ∪ J = all_black := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · dsimp only [I] at hx
        rcases mem_image.mp hx with ⟨i, -, hi⟩
        rw [← hi]; exact hI i
      · dsimp only [J] at hx
        rcases mem_image.mp hx with ⟨j, -, hj⟩
        rw [← hj]; exact hJ j
    · intro hx
      rcases hcover x hx with ⟨i, hi⟩ | ⟨j, hj⟩
      · refine mem_union_left _ ?_
        dsimp only [I]
        rw [← hi]
        exact mem_image_of_mem _ (mem_univ i)
      · refine mem_union_right _ ?_
        dsimp only [J]
        rw [← hj]
        exact mem_image_of_mem _ (mem_univ j)
  have hinter : (I ∩ J).card = 0 := by
    have h1 : (I ∪ J).card = n := by rw [hunion, hcard]
    have h2 := card_union_add_card_inter I J
    rw [h1, hIcard, hJcard, hLD] at h2
    omega
  intro i j heq
  have hmem : (row i, col i) ∈ I ∩ J := by
    refine mem_inter.mpr ⟨?_, ?_⟩
    · dsimp only [I]; exact mem_image_of_mem _ (mem_univ i)
    · dsimp only [J]; rw [heq]; exact mem_image_of_mem _ (mem_univ j)
  have hpos : 0 < (I ∩ J).card := card_pos.mpr ⟨_, hmem⟩
  omega

/-- If `y` is a black cell above-right of `e 0`, then `y, e 0, e 1, …, e (D-1)` is a
**decreasing** chain of length `D + 1`. -/
lemma exists_dec_chain_prepend_zero {n D : ℕ} (hD : 0 < D) {all_black : Finset (Imo2025P6.Point n)}
    {row2 col2 : Fin D → Fin n}
    (hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ all_black)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {y : Imo2025P6.Point n} (hy : y ∈ all_black)
    (hr : y.1 < row2 ⟨0, hD⟩) (hc : col2 ⟨0, hD⟩ < y.2) :
    ∃ (row' : Fin (D+1) → Fin n) (col' : Fin (D+1) → Fin n),
      (∀ i : Fin (D+1), (row' i, col' i) ∈ all_black) ∧
      (∀ i j : Fin (D+1), i < j → row' i < row' j) ∧
      (∀ i j : Fin (D+1), i < j → col' j < col' i) := by
  haveI : NeZero D := ⟨by omega⟩
  refine ⟨Fin.cons y.1 row2, Fin.cons y.2 col2, ?_, ?_, ?_⟩
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨k, hk⟩
    · subst h; simpa using hy
    · subst hk; simpa using hJ k
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨a, ha⟩
    · subst hi
      rcases Fin.eq_zero_or_eq_succ j with hj | ⟨b, hb⟩
      · subst hj; exact absurd hij (lt_irrefl _)
      · subst hb
        have hmono : Monotone row2 := StrictMono.monotone (fun x y hxy => hrow2 x y hxy)
        have hle : row2 ⟨0, hD⟩ ≤ row2 b := hmono (Fin.zero_le b)
        simpa using lt_of_lt_of_le hr hle
    · subst ha
      rcases Fin.eq_zero_or_eq_succ j with hj | ⟨b, hb⟩
      · subst hj; exact absurd hij (by simp)
      · subst hb; simpa using hrow2 a b (by simpa using hij)
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨a, ha⟩
    · subst hi
      rcases Fin.eq_zero_or_eq_succ j with hj | ⟨b, hb⟩
      · subst hj; exact absurd hij (lt_irrefl _)
      · subst hb
        have hanti : Antitone col2 := StrictAnti.antitone (fun x y hxy => hcol2 x y hxy)
        have hle : col2 b ≤ col2 ⟨0, hD⟩ := hanti (Fin.zero_le b)
        simpa using lt_of_le_of_lt hle hc
    · subst ha
      rcases Fin.eq_zero_or_eq_succ j with hj | ⟨b, hb⟩
      · subst hj; exact absurd hij (by simp)
      · subst hb; simpa using hcol2 a b (by simpa using hij)

end Submission.Obl.FoolingSlackOne__rigid_counts_dec
