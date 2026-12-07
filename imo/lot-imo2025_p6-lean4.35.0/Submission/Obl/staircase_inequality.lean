import Mathlib
import ChallengeDeps
import Submission.Obl.staircase_chains
import Submission.Obl.monotone_chains
set_option linter.unusedVariables false

/-!
# `Submission.staircase_inequality`

This is the glue of the split of obligation `o010`.  It combines the two children:

* `Submission.staircase_chains`: for every valid configuration, every increasing chain
  of black cells of length `L` and every decreasing chain of black cells of length `D`
  satisfy `L + D ≤ q + 2`, where `q` is the number of tiles whose left side is not
  adjacent to an uncovered cell;
* `Submission.monotone_chains`: every valid configuration has such chains with
  `90 ≤ L + D`.

Together they give `88 ≤ q`, which is the statement below.  No other unproved input is
used: the proof imports only the two children (plus `Mathlib` and `ChallengeDeps`).
-/

theorem Submission.staircase_inequality : ∀ (all_black : Finset (Imo2025P6.Point 2025)) (partition : Finset (Imo2025P6.Matilda 2025 all_black)), Imo2025P6.IsValidConfiguration 2025 all_black partition → 88 ≤ (@Finset.filter (Imo2025P6.Matilda 2025 all_black) (fun M => ¬ ∃ (r c : Fin 2025), (r, c) ∈ all_black ∧ c.val + 1 = M.y_min ∧ M.x_min ≤ r.val ∧ r.val ≤ M.x_max) (Classical.decPred _) partition).card := by
  intro all_black partition hvalid
  unfold Imo2025P6.IsValidConfiguration at hvalid
  obtain ⟨hcard, hrow, hcol, hcov⟩ := hvalid
  obtain ⟨L, D, row, col, row2, col2, hmem1, hmono1r, hmono1c, hmem2, hmono2r, hmono2c, hsum⟩ :=
    Submission.monotone_chains all_black hcard hrow hcol
  have hle := Submission.staircase_chains all_black partition L D row col row2 col2
    ⟨hcard, hrow, hcol, hcov⟩ hmem1 hmono1r hmono1c hmem2 hmono2r hmono2c
  omega
