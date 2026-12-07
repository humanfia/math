import Mathlib
import ChallengeDeps
import Submission.Obl.deficiency_identity
import Submission.Obl.staircase_inequality

/-!
# `Submission.lower_bound`

Glue for the split of `o001`: the deficiency identity rewrites the number of
tiles as `2024 + q`, where `q` is the number of tiles whose left side is not
adjacent to a black cell, and the staircase inequality bounds `q` below by
`88`. Hence `partition.card >= 2024 + 88 = 2112`.
-/

theorem Submission.lower_bound : ∀ (all_black : Finset (Imo2025P6.Point 2025)) (partition : Finset (Imo2025P6.Matilda 2025 all_black)), Imo2025P6.IsValidConfiguration 2025 all_black partition → 2112 ≤ partition.card := by
  intro all_black partition h
  have h1 := Submission.deficiency_identity all_black partition h
  have h2 := Submission.staircase_inequality all_black partition h
  omega
