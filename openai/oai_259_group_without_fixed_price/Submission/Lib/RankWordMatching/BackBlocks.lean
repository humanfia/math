/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.Blocks

/-! Reading a block necklace in the opposite direction. -/

namespace Submission.Lib.RankWordMatching

variable {V : Type*}

def lastGap (B : List (Block V)) : Word V :=
  (B.getLast?.map Prod.snd).getD []

def reverseBlocksWithGap (gap : Word V) : List (Block V) → List (Block V)
  | [] => []
  | e :: B => reverseBlocksWithGap e.2 B ++ [(inverseLetter e.1, inverseWord gap)]

def reverseBlocks (B : List (Block V)) : List (Block V) :=
  reverseBlocksWithGap (lastGap B) B

@[simp] theorem lastGap_nil : lastGap ([] : List (Block V)) = [] := rfl

@[simp] theorem lastGap_singleton (e : Block V) : lastGap [e] = e.2 := rfl

@[simp] theorem lastGap_cons_cons (e f : Block V) (B : List (Block V)) :
    lastGap (e :: f :: B) = lastGap (f :: B) := rfl

theorem blockWord_eq_interval_append_lastGap (B : List (Block V)) :
    blockWord B = blockInterval B ++ lastGap B := by
  induction B with
  | nil => rfl
  | cons e B ih =>
    cases B with
    | nil => simp [blockWord, blockInterval]
    | cons f B =>
      simp only [blockWord_cons, ih, blockInterval, lastGap_cons_cons,
        List.cons_append, List.append_assoc]

@[simp] theorem length_reverseBlocksWithGap (gap : Word V) (B : List (Block V)) :
    (reverseBlocksWithGap gap B).length = B.length := by
  induction B generalizing gap with
  | nil => rfl
  | cons e B ih => simp [reverseBlocksWithGap, ih]

@[simp] theorem length_reverseBlocks (B : List (Block V)) :
    (reverseBlocks B).length = B.length := length_reverseBlocksWithGap _ _

theorem blockWord_reverseBlocksWithGap (gap : Word V) (B : List (Block V)) (hB : B ≠ []) :
    blockWord (reverseBlocksWithGap gap B) =
      inverseWord (blockInterval B) ++ inverseWord gap := by
  induction B generalizing gap with
  | nil => contradiction
  | cons e B ih =>
    cases B with
    | nil => simp [reverseBlocksWithGap, blockWord, blockInterval, inverseWord]
    | cons f B =>
      rw [reverseBlocksWithGap, blockWord_append, ih e.2 (by simp)]
      simp only [blockWord_cons, blockWord_nil, List.append_nil, blockInterval,
        inverseWord, List.reverse_cons, List.reverse_append, List.map_append,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.append_assoc]

/-- Reversing the necklace is a cyclic rotation of the inverse original
word. In particular it still spells a null row of exactly 100 letters. -/
theorem blockWord_reverseBlocks (B : List (Block V)) (hB : B ≠ []) :
    blockWord (reverseBlocks B) =
      (inverseWord (blockWord B)).rotate (lastGap B).length := by
  unfold reverseBlocks
  rw [blockWord_reverseBlocksWithGap _ B hB]
  conv_rhs => rw [blockWord_eq_interval_append_lastGap B, inverseWord_append]
  rw [← length_inverseWord (lastGap B), List.rotate_append_length_eq]

theorem reverseBlocksWithGap_letters (gap : Word V) (B : List (Block V)) :
    (reverseBlocksWithGap gap B).map Prod.fst =
      (B.map Prod.fst).reverse.map inverseLetter := by
  induction B generalizing gap with
  | nil => rfl
  | cons e B ih => simp [reverseBlocksWithGap, ih]

theorem reverseBlocks_letters (B : List (Block V)) :
    (reverseBlocks B).map Prod.fst = (B.map Prod.fst).reverse.map inverseLetter :=
  reverseBlocksWithGap_letters _ _

theorem ProperBlocks.reverseBlocksWithGap {A : Finset V} {B : List (Block V)}
    (hB : ProperBlocks A B) (gap : Word V) (hgap : ∀ d ∈ gap, d.1 ∈ A) :
    ProperBlocks A (reverseBlocksWithGap gap B) := by
  induction B generalizing gap with
  | nil =>
    intro f hf
    exact False.elim (List.not_mem_nil hf)
  | cons e B ih =>
    intro f hf
    simp only [Submission.Lib.RankWordMatching.reverseBlocksWithGap,
      List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact ih (fun g hg => hB g (by simp [hg])) e.2 (hB e (by simp)).2 f hf
    · refine ⟨(hB e (by simp)).1, ?_⟩
      intro d hd
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      exact hgap d' (List.mem_reverse.mp hd')

theorem ProperBlocks.reverseBlocks {A : Finset V} {B : List (Block V)}
    (hB : ProperBlocks A B) : ProperBlocks A (reverseBlocks B) := by
  apply hB.reverseBlocksWithGap
  by_cases hne : B = []
  · simp [hne]
  · have hg : lastGap B = (B.getLast hne).2 := by
      simp only [lastGap, List.getLast?_eq_some_getLast hne, Option.map_some,
        Option.getD_some]
    rw [hg]
    exact (hB _ (List.getLast_mem hne)).2

end Submission.Lib.RankWordMatching
