/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.BackBlocks
import Submission.Lib.RankWordMatching.CycleLists

/-! Relating the port-permutation and block-list encodings. -/

namespace Submission.Lib.RankWordMatching

variable {V D : Type*}

theorem lastGap_eq_getLast (B : List (Block V)) (hB : B ≠ []) :
    lastGap B = (B.getLast hB).2 := by
  simp only [lastGap, List.getLast?_eq_some_getLast hB, Option.map_some, Option.getD_some]

theorem reverseBlocksWithGap_gaps (gap : Word V) (B : List (Block V)) (hB : B ≠ []) :
    (reverseBlocksWithGap gap B).map Prod.snd =
      (B.dropLast.map Prod.snd).reverse.map inverseWord ++ [inverseWord gap] := by
  induction B generalizing gap with
  | nil => contradiction
  | cons e B ih =>
    cases B with
    | nil => simp [reverseBlocksWithGap]
    | cons f B =>
      rw [reverseBlocksWithGap, List.map_append, ih e.2 (by simp)]
      simp only [List.dropLast_cons_cons, List.map_cons, List.reverse_cons,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc]

theorem reverseBlocks_gaps (B : List (Block V)) :
    (reverseBlocks B).map Prod.snd = ((B.map Prod.snd).reverse.map inverseWord).rotate 1 := by
  by_cases hB : B = []
  · simp [hB, reverseBlocks, reverseBlocksWithGap]
  · rw [reverseBlocks, reverseBlocksWithGap_gaps _ B hB, lastGap_eq_getLast B hB]
    conv_rhs => rw [← List.dropLast_append_getLast hB]
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.rotate_cons_succ, List.rotate_zero]

theorem list_prod_ext {A B : Type*} {R S : List (A × B)}
    (hf : R.map Prod.fst = S.map Prod.fst) (hg : R.map Prod.snd = S.map Prod.snd) : R = S := by
  calc
    R = (R.map Prod.fst).zip (R.map Prod.snd) := List.zip_of_prod rfl rfl
    _ = (S.map Prod.fst).zip (S.map Prod.snd) := by rw [hf, hg]
    _ = S := (List.zip_of_prod rfl rfl).symm

theorem reverseBlocks_ports (R : List D) (letter : D → V × Bool) (gap : D → Word V)
    (ρ : Equiv.Perm D) (hρ : R.rotate 1 = R.map ρ) :
    reverseBlocks (R.map (fun i => (letter i, gap i))) =
      R.reverse.map (fun i => (inverseLetter (letter i), inverseWord (gap (ρ.symm i)))) := by
  apply list_prod_ext
  · simp only [reverseBlocks_letters, List.map_map, List.map_reverse, Function.comp_def]
  · rw [reverseBlocks_gaps]
    simp only [List.map_map, List.map_reverse, Function.comp_def]
    rw [← List.map_reverse, ← List.map_reverse, ← List.map_rotate,
      reverse_port_order R ρ hρ, List.map_map]
    rfl

end Submission.Lib.RankWordMatching
