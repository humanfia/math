import Mathlib
import ChallengeDeps
import Submission.Obl.lower_bound
set_option linter.unusedVariables false

/-!
# `Submission.valley_unique`

Under the first Good condition (every valley carries `1`), a Nordic square has
exactly one valley.

The proof is short and uses the machinery of `Submission.Obl.lower_bound`:
the cell `oneCell` carrying `1` is a valley (`valley_oneCell`), and conversely
every valley `c` carries `1` by hypothesis, so `ns c = ns oneCell` and
injectivity of `ns` gives `c = oneCell`.  Hence the type of valleys is a
singleton, and `Nat.card_eq_one_iff_unique` finishes.
-/

open Imo2022P6

namespace Submission.Obl.valley_unique

variable {n : ℕ}

/-- Under (G1), the unique candidate for a valley is the cell carrying `1`:
every valley equals `oneCell`. -/
lemma eq_oneCell_of_valley (hn : 1 ≤ n) (ns : NordicSquare n)
    (h : ∀ c : Cell n, ns.Valley c → (ns c : ℕ) = 1) {c : Cell n}
    (hv : ns.Valley c) : c = Submission.Obl.lower_bound.oneCell hn ns := by
  apply ns.injective
  apply Subtype.ext
  rw [h c hv, Submission.Obl.lower_bound.oneCell_val (hn := hn) (ns := ns)]

/-- Under (G1) the type of valleys is a singleton. -/
theorem valley_unique_nat (hn : 1 ≤ n) (ns : NordicSquare n)
    (h : ∀ c : Cell n, ns.Valley c → (ns c : ℕ) = 1) :
    Nat.card {c : Cell n // ns.Valley c} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · constructor
    intro a b
    apply Subtype.ext
    exact (eq_oneCell_of_valley hn ns h a.2).trans
      (eq_oneCell_of_valley hn ns h b.2).symm
  · exact ⟨⟨Submission.Obl.lower_bound.oneCell hn ns,
      Submission.Obl.lower_bound.valley_oneCell (hn := hn) (ns := ns)⟩⟩

end Submission.Obl.valley_unique

theorem Submission.valley_unique : ∀ (n : ℕ+) (ns : Imo2022P6.NordicSquare ↑n), (∀ c : Imo2022P6.Cell ↑n, Imo2022P6.NordicSquare.Valley ns c → (ns c : ℕ) = 1) → Nat.card {c : Imo2022P6.Cell ↑n // Imo2022P6.NordicSquare.Valley ns c} = 1 := by
  intro n ns h
  exact Submission.Obl.valley_unique.valley_unique_nat n.2 ns h
