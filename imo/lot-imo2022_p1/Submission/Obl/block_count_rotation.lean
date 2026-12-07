import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.block_count_rotation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.block_count_rotation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/block_count_rotation/`
belong to this obligation.

The proof counts *cyclic* chain starts.  For a row `d` and a position `i`, say that `i` is a
cyclic start when `d (i - 1) ≠ d i`, the predecessor being taken cyclically (in `Fin (2 * n)`,
`i - 1`).  The linear chain starts of `d` are `{0} ∪ {i ≠ 0 | d (i-1) ≠ d i}`; when the two
end coins of `d` differ, `0` is itself a cyclic start, so the number of chain starts equals
the number of cyclic starts.  A cyclic rotation by `a` merely permutes the positions
(`i ↦ i + a`) and turns the chain starts of the rotated row into the cyclic starts of the
original row, which have the same cardinality.
-/

namespace Submission.Obl.block_count_rotation

open Imo2022P1
open scoped Finset

variable {n : ℕ}

/-- The cyclic rotation of a row by `a`: position `i` receives the coin of position `i + a`. -/
def rotRow (c : Row n) (a : Fin (2 * n)) : Row n := fun j => c (j + a)

/-- For a nonzero position `i`, the natural-number predecessor `i.val - 1` is `i - 1`. -/
lemma fin_sub_one_eq (hn : 0 < n) [NeZero (2 * n)] (i : Fin (2 * n)) (hi : i.val ≠ 0) :
    (⟨i.val - 1, by omega⟩ : Fin (2 * n)) = i - 1 := by
  have hi' : i ≠ 0 := fun h => hi (by rw [h]; rfl)
  apply Fin.ext
  rw [Fin.val_sub_one_of_ne_zero hi']

/-- The predecessor of `0` is the last position. -/
lemma fin_zero_sub_one_val (hn : 0 < n) [NeZero (2 * n)] :
    ((0 : Fin (2 * n)) - 1).val = 2 * n - 1 := by
  rw [Fin.val_sub]
  rw [Fin.val_one', Fin.val_zero, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (show 1 < 2 * n by omega)]
  exact Nat.mod_eq_of_lt (show 2 * n - 1 < 2 * n by omega)

/-- The chain starts of a row with different end coins are exactly its cyclic starts. -/
lemma filter_chainStart_eq (hn : 0 < n) [NeZero (2 * n)] (d : Row n)
    (hends : d ⟨0, by omega⟩ ≠ d ⟨2 * n - 1, by omega⟩) :
    (Finset.univ.filter (fun i : Fin (2 * n) =>
        i.val = 0 ∨ d ⟨i.val - 1, by omega⟩ ≠ d i))
      = Finset.univ.filter (fun i : Fin (2 * n) => d (i - 1) ≠ d i) := by
  apply Finset.filter_congr
  intro i _
  by_cases h0 : i.val = 0
  · have hi0 : i = (0 : Fin (2 * n)) := Fin.ext (by simpa using h0)
    rw [hi0]
    have h01 : ((0 : Fin (2 * n)) - 1) = (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) := by
      apply Fin.ext
      simpa using fin_zero_sub_one_val hn
    rw [h01]
    have hR : d (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) ≠ d (0 : Fin (2 * n)) :=
      fun h => hends h.symm
    simpa only [Fin.val_zero, eq_self_iff_true, true_or, true_iff] using hR
  · have hsub : (⟨i.val - 1, by omega⟩ : Fin (2 * n)) = i - 1 := fin_sub_one_eq hn i h0
    rw [hsub]
    simp only [h0, false_or]

/-- The chain starts of a cyclic rotation are the cyclic starts of the original row,
shifted by `a`. -/
lemma filter_rotStart_eq (hn : 0 < n) [NeZero (2 * n)] (c : Row n) (a : Fin (2 * n))
    (hne : (a : ℕ) ≠ 0) (hstart : c ⟨(a : ℕ) - 1, by omega⟩ ≠ c a) :
    ((Finset.univ : Finset (Fin (2 * n))).filter (fun i : Fin (2 * n) =>
        i.val = 0 ∨
          (fun j : Fin (2 * n) =>
              c ⟨((j : ℕ) + (a : ℕ)) % (2 * n), Nat.mod_lt _ (by omega)⟩)
            ⟨i.val - 1, by omega⟩
          ≠ (fun j : Fin (2 * n) =>
              c ⟨((j : ℕ) + (a : ℕ)) % (2 * n), Nat.mod_lt _ (by omega)⟩) i))
      = Finset.univ.filter (fun i : Fin (2 * n) => c ((i + a) - 1) ≠ c (i + a)) := by
  have hlam :
      (fun j : Fin (2 * n) =>
          c ⟨((j : ℕ) + (a : ℕ)) % (2 * n), Nat.mod_lt _ (by omega)⟩) = rotRow c a := by
    funext j
    simp only [rotRow, Fin.add_def]
  rw [hlam]
  apply Finset.filter_congr
  intro i _
  by_cases h0 : i.val = 0
  · have hi0 : i = (0 : Fin (2 * n)) := Fin.ext (by simpa using h0)
    rw [hi0]
    have hz : (0 : Fin (2 * n)) + a = a := zero_add a
    have ha0 : a ≠ 0 := fun h => hne (by rw [h]; rfl)
    have ha1 : a - 1 = (⟨(a : ℕ) - 1, by omega⟩ : Fin (2 * n)) := by
      apply Fin.ext
      rw [Fin.val_sub_one_of_ne_zero ha0]
    have hR : c ((0 : Fin (2 * n)) + a - 1) ≠ c ((0 : Fin (2 * n)) + a) := by
      rw [hz, ha1]
      exact hstart
    simpa only [Fin.val_zero, eq_self_iff_true, true_or, true_iff] using hR
  · have hsub : (⟨i.val - 1, by omega⟩ : Fin (2 * n)) = i - 1 := fin_sub_one_eq hn i h0
    have hidx : (i - 1) + a = (i + a) - 1 := by
      letI := Fin.instCommRing (2 * n)
      ring
    simp only [rotRow, hsub]
    rw [hidx]
    simp only [h0, false_or]

/-- Filtering a shifted predicate over all positions counts the same as filtering
the original predicate. -/
lemma card_filter_shift [NeZero (2 * n)] (a : Fin (2 * n)) (S : Fin (2 * n) → Prop)
    [DecidablePred S] :
    (Finset.univ.filter (fun i : Fin (2 * n) => S (i + a))).card
      = (Finset.univ.filter S).card := by
  letI := Fin.instCommRing (2 * n)
  have h1 : Finset.map (Equiv.addRight a).toEmbedding
      (Finset.univ : Finset (Fin (2 * n))) = Finset.univ :=
    Finset.map_univ_equiv (Equiv.addRight a)
  conv_rhs => rw [← h1]
  rw [Finset.filter_map, Finset.card_map]
  rfl

end Submission.Obl.block_count_rotation

open Submission.Obl.block_count_rotation in
theorem Submission.block_count_rotation : ∀ (n : ℕ) (c : Imo2022P1.Row n) (a : Fin (2 * n)) (hn : 0 < n) (hne : (a : ℕ) ≠ 0) (hstart : c ⟨(a : ℕ) - 1, by omega⟩ ≠ c a) (hends : c ⟨0, by omega⟩ ≠ c ⟨2 * n - 1, by omega⟩), ((Finset.univ : Finset (Fin (2 * n))).filter (fun i : Fin (2 * n) => i.val = 0 ∨ (fun j : Fin (2 * n) => c ⟨((j : ℕ) + (a : ℕ)) % (2 * n), Nat.mod_lt _ (by omega)⟩) ⟨i.val - 1, by omega⟩ ≠ (fun j : Fin (2 * n) => c ⟨((j : ℕ) + (a : ℕ)) % (2 * n), Nat.mod_lt _ (by omega)⟩) i)).card = ((Finset.univ : Finset (Fin (2 * n))).filter (fun i : Fin (2 * n) => i.val = 0 ∨ c ⟨i.val - 1, by omega⟩ ≠ c i)).card := by
  intro n c a hn hne hstart hends
  haveI : NeZero (2 * n) := ⟨by omega⟩
  rw [filter_rotStart_eq hn c a hne hstart]
  rw [filter_chainStart_eq hn c hends]
  exact card_filter_shift a (fun j : Fin (2 * n) => c (j - 1) ≠ c j)
