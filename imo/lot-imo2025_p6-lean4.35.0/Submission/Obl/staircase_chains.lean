import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Obl.deficiency_identity
import Submission.Obl.max_chains
import Submission.Obl.fooling_cells
set_option linter.unusedVariables false

/-!
# `Submission.staircase_chains`

Glue of the split:

* `Submission.fooling_cells` (new child) supplies, for maximum chains of lengths `L`, `D` of
  the black cells of a valid configuration, a set `S` of `n - 1 + L + D - 2` white cells any
  two of which have a black cell in their closed bounding box;
* `Submission.deficiency_identity` (o009, reused) gives `partition.card = 2024 + q`;
* `Submission.Lib.Fooling.card_le_of_separated` (lib) gives `S.card <= partition.card`;
* `Submission.max_chains` (o019, accepted) supplies the maximum chains and their maximality.

Chaining them: `L + D <= Lm + Dm <= S.card - 2022 <= partition.card - 2022 = q + 2`.
-/

theorem Submission.staircase_chains : ∀ (all_black : Finset (Imo2025P6.Point 2025)) (partition : Finset (Imo2025P6.Matilda 2025 all_black)) (L D : ℕ) (row col : Fin L → Fin 2025) (row2 col2 : Fin D → Fin 2025), Imo2025P6.IsValidConfiguration 2025 all_black partition → (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → L + D ≤ (@Finset.filter (Imo2025P6.Matilda 2025 all_black) (fun M => ¬ ∃ (r c : Fin 2025), (r, c) ∈ all_black ∧ c.val + 1 = M.y_min ∧ M.x_min ≤ r.val ∧ r.val ≤ M.x_max) (Classical.decPred _) partition).card + 2 := by
  intro all_black partition L D row col row2 col2 hv h1 h2 h3 h4 h5 h6
  have hv' := hv
  obtain ⟨hcard, hrowun, hcolun, -⟩ := hv'
  -- maximum chains of the configuration, and their maximality
  obtain ⟨Lm, Dm, rowm, colm, row2m, col2m, hm1, hm2, hm3, hm4, hm5, hm6, hmaxL, hmaxD⟩ :=
    Submission.max_chains (n := 2025) (by norm_num) all_black partition hv
  -- the separated set of the child
  obtain ⟨S, hSB, hSep, hScard⟩ :=
    Submission.fooling_cells (n := 2025) (by norm_num) all_black hcard hrowun hcolun
      Lm Dm rowm colm row2m col2m hm1 hm2 hm3 hm4 hm5 hm6 hmaxL hmaxD
  -- every tile is a black-free rectangle, so it holds at most one cell of `S`
  have hK : S.card ≤ partition.card :=
    Submission.Lib.Fooling.card_le_of_separated hv hSB (by
      intro z hz z' hz' hne
      exact hSep z hz z' hz' hne)
  -- the deficiency identity
  have hdef := Submission.deficiency_identity all_black partition hv
  -- the given chains are not longer than the maximum ones
  have hLle : L ≤ Lm := hmaxL L row col h1 h2 h3
  have hDle : D ≤ Dm := hmaxD D row2 col2 h4 h5 h6
  -- arithmetic
  omega
