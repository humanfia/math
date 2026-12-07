import Mathlib
import ChallengeDeps
import Submission.Obl.paths_decomp
import Submission.Obl.g_recursion
import Submission.Obl.g_one
import Submission.Obl.valley_unique
import Submission.Obl.edge_count
import Submission.Obl.paths_finite
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# `Submission.good_card`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.good_card`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/good_card/`
belong to this obligation.

The proof below is the glue of the split.  It uses the six children:

* `paths_decomp`: last-step decomposition;
* `g_recursion`: the recursion for the number of paths ending at a non-valley cell;
* `g_one`: under the second Good hypothesis, cells with a larger neighbour are the end
  of exactly one path (given the recursion);
* `valley_unique`: under the first Good hypothesis there is exactly one valley;
* `edge_count`: the number of increasing ordered adjacent pairs, plus one, is `answer n`;
* `paths_finite`: the type of uphill paths is finite.
-/

theorem Submission.good_card : ∀ (n : ℕ+) (ns : Imo2022P6.NordicSquare ↑n), (∀ c : Imo2022P6.Cell ↑n, Imo2022P6.NordicSquare.Valley ns c → (ns c : ℕ) = 1) ∧ (∀ c : Imo2022P6.Cell ↑n, (∃ c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c : ℕ) < (ns c' : ℕ)) → (∃ c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)) → ∃! c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)) → Cardinal.mk ns.UphillPath = (Imo2022P6.answer n : Cardinal) := by
  intro n ns hgood
  obtain ⟨h1, h2⟩ := hgood
  -- The type of uphill paths is finite, so `Nat.card` and `Cardinal.mk` agree on it.
  haveI hfin : Finite (Imo2022P6.NordicSquare.UphillPath ns) := paths_finite n ns
  -- The two Good hypotheses evaluate the two terms of the decomposition.
  have hval : Nat.card {c : Imo2022P6.Cell ↑n // Imo2022P6.NordicSquare.Valley ns c} = 1 :=
    valley_unique n ns h1
  have hone : ∀ c : Imo2022P6.Cell ↑n,
      (∃ c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c : ℕ) < (ns c' : ℕ)) →
      Nat.card {q : Imo2022P6.NordicSquare.UphillPath ns // q.cells.getLast? = some c} = 1 :=
    g_one n ns (g_recursion n ns) h2
  have hdec := paths_decomp n ns
  have hedge :
      Nat.card {p : Imo2022P6.Cell ↑n × Imo2022P6.Cell ↑n //
        Imo2022P6.Adjacent p.1 p.2 ∧ (ns p.1 : ℕ) < (ns p.2 : ℕ)} + 1 =
        Imo2022P6.answer n :=
    edge_count n ns
  -- The sigma of paths ending at the lower endpoint of an increasing edge has one
  -- element over each edge, by `hone`.
  have hsigma :
      Nat.card (Sigma fun e : {p : Imo2022P6.Cell ↑n × Imo2022P6.Cell ↑n //
          Imo2022P6.Adjacent p.1 p.2 ∧ (ns p.1 : ℕ) < (ns p.2 : ℕ)} =>
          {q : Imo2022P6.NordicSquare.UphillPath ns // q.cells.getLast? = some e.1.1}) =
        Nat.card {p : Imo2022P6.Cell ↑n × Imo2022P6.Cell ↑n //
          Imo2022P6.Adjacent p.1 p.2 ∧ (ns p.1 : ℕ) < (ns p.2 : ℕ)} := by
    classical
    rw [Nat.card_sigma]
    · rw [Finset.sum_congr rfl (fun e _ => hone e.1.1 ⟨e.1.2, e.2.1, e.2.2⟩)]
      simp [Finset.sum_const, Nat.card_eq_fintype_card]
  -- The natural-number count.
  have hP : Nat.card (Imo2022P6.NordicSquare.UphillPath ns) = Imo2022P6.answer n := by
    rw [hdec, hval, hsigma]
    omega
  -- Pass from `Nat.card` to `Cardinal.mk` (the type is finite).
  rw [← Nat.cast_card]
  rw [hP]
