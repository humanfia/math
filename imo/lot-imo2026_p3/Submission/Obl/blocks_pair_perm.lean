import Mathlib
import ChallengeDeps
import Submission.Obl.zero_blocks
set_option linter.unusedVariables false

/-!
# `Submission.blocks_pair_perm`

If `A` and `B` are permutations of one another and `L` is a permutation of
`r :: (A ++ B ++ H.flatMap pairs)`, then `L` is a permutation of
`p.flatMap pairs ++ [r]` for `p = A ++ H`: two equal lists `A`, `B` contribute
the multiset of `A.flatMap pairs`, and the single `r` is moved to the end.
-/

theorem Submission.blocks_pair_perm : ∀ (r : ℝ) (A B H L : List ℝ), List.Perm A B → List.Perm L (r :: (A ++ B ++ H.flatMap (fun x => [x, x]))) → ∃ p : List ℝ, List.Perm L (p.flatMap (fun x => [x, x]) ++ [r]) := by
  intro r A B H L hAB hL
  refine ⟨A ++ H, ?_⟩
  rw [List.flatMap_append]
  refine hL.trans ?_
  have h₁ : List.Perm (A ++ B ++ H.flatMap (fun x => [x, x]))
      (A ++ A ++ H.flatMap (fun x => [x, x])) :=
    (hAB.symm.append_left A).append_right (H.flatMap (fun x => [x, x]))
  have h₂ : List.Perm (A ++ A ++ H.flatMap (fun x => [x, x]))
      (A.flatMap (fun x => [x, x]) ++ H.flatMap (fun x => [x, x])) :=
    (Submission.Obl.zero_blocks.flatMap_pairs_perm A).symm.append_right
      (H.flatMap (fun x => [x, x]))
  refine ((h₁.cons r).trans ?_).trans (h₂.append_right [r])
  exact (List.perm_append_singleton r (A ++ A ++ H.flatMap (fun x => [x, x]))).symm
