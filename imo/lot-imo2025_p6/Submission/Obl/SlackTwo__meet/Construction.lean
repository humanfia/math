import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingSlots
import Submission.Obl.SlackTwo__meet.Basic
import Submission.Obl.SlackTwo__meet.Slots
import Submission.Obl.SlackTwo__meet.Chains
import Submission.Obl.SlackTwo__meet.Insert

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# The centre of a free row

For a free row `u` (a row whose black cell is on neither chain) let `v = σ u`.

* If `u` is on the same side of `r*` as `v` is of `c*` (both "before" or both "after"), the
  *arm* is the chain `I`; otherwise it is the chain `J`.
* `a` is the number of arm cells in rows `< u`; `p` is the number of arm cells with
  `col < v` (arm `I`) or `v < col` (arm `J`).  Both are prefixes of the arm, and `a ≠ p`.
* The *centre* of `u` is `A_u`, the own flag of `u`, if the A-condition holds
  (`u` above `r*` and `p > a`, or `u` below and `a > p`), and `B_u`, the cross flag whose
  source row is `u`, otherwise.

The A-condition is exactly the non-emptiness of the "A-star": the set of cross flags that
conflict with `A_u`.
-/

namespace Submission.Obl.SlackTwo__meet

open Imo2025P6
open Submission.Lib.FoolingSlots

variable {n : ℕ} [NeZero n]

/-- The free cell uses the chain `I` (`true`) or `J` (`false`). -/
def useI (σ : Fin n → Fin n) (rstar cstar : Fin n) (u : Fin n) : Bool :=
  (decide (u.val < rstar.val)) == (decide ((σ u).val < cstar.val))

/-- `a` for the `I`-arm: chain cells in rows `< u`. -/
def aI {L : ℕ} (row : Fin L → Fin n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => (row i).val < u.val)).card

/-- `a` for the `J`-arm. -/
def aJ {D : ℕ} (row2 : Fin D → Fin n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin D => (row2 j).val < u.val)).card

/-- `p` for the `I`-arm. -/
def pI {L : ℕ} (col : Fin L → Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => (col i).val < v.val)).card

/-- `p` for the `J`-arm. -/
def pJ {D : ℕ} (col2 : Fin D → Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin D => v.val < (col2 j).val)).card

section Prefix

variable {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}

/-- The `I`-rows below `u` form a prefix of `I`. -/
theorem aI_prefix (hrow : ∀ i j : Fin L, i < j → row i < row j) (u : Fin n) :
    ∀ i : Fin L, row i < u ↔ i.val < aI row u := by
  intro i
  set s : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => (row i).val < u.val) with hs
  have hinit : ∀ i ∈ s, ∀ j : Fin L, j < i → j ∈ s := by
    intro i hi j hji
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_trans (hrow j i hji) hi
  have heq : s = Finset.univ.filter (fun i : Fin L => i.val < s.card) :=
    downward_closed_eq_prefix hinit
  have hcard : s.card = aI row u := rfl
  have : i ∈ s ↔ i.val < (aI row u) := by rw [heq, hcard]; simp
  simpa [hs] using this

/-- The `I`-columns below `v` form a prefix of `I`. -/
theorem pI_prefix (hcol : ∀ i j : Fin L, i < j → col i < col j) (v : Fin n) :
    ∀ i : Fin L, col i < v ↔ i.val < pI col v := by
  intro i
  set s : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => (col i).val < v.val) with hs
  have hinit : ∀ i ∈ s, ∀ j : Fin L, j < i → j ∈ s := by
    intro i hi j hji
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_trans (hcol j i hji) hi
  have heq : s = Finset.univ.filter (fun i : Fin L => i.val < s.card) :=
    downward_closed_eq_prefix hinit
  have hcard : s.card = pI col v := rfl
  have : i ∈ s ↔ i.val < (pI col v) := by rw [heq, hcard]; simp
  simpa [hs] using this

/-- The `J`-rows below `u` form a prefix of `J`. -/
theorem aJ_prefix (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j) (u : Fin n) :
    ∀ j : Fin D, row2 j < u ↔ j.val < aJ row2 u := by
  intro j
  set s : Finset (Fin D) := Finset.univ.filter (fun j : Fin D => (row2 j).val < u.val) with hs
  have hinit : ∀ i ∈ s, ∀ j : Fin D, j < i → j ∈ s := by
    intro i hi j hji
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_trans (hrow2 j i hji) hi
  have heq : s = Finset.univ.filter (fun i : Fin D => i.val < s.card) :=
    downward_closed_eq_prefix hinit
  have hcard : s.card = aJ row2 u := rfl
  have : j ∈ s ↔ j.val < (aJ row2 u) := by rw [heq, hcard]; simp
  simpa [hs] using this

/-- The `J`-columns above `v` form a prefix of `J` (the columns of `J` decrease). -/
theorem pJ_prefix (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i) (v : Fin n) :
    ∀ j : Fin D, v < col2 j ↔ j.val < pJ col2 v := by
  intro j
  set s : Finset (Fin D) := Finset.univ.filter (fun j : Fin D => v.val < (col2 j).val) with hs
  have hinit : ∀ i ∈ s, ∀ j : Fin D, j < i → j ∈ s := by
    intro i hi j hji
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_trans hi (hcol2 j i hji)
  have heq : s = Finset.univ.filter (fun i : Fin D => i.val < s.card) :=
    downward_closed_eq_prefix hinit
  have hcard : s.card = pJ col2 v := rfl
  have : j ∈ s ↔ j.val < (pJ col2 v) := by rw [heq, hcard]; simp
  simpa [hs] using this

end Prefix

end Submission.Obl.SlackTwo__meet
