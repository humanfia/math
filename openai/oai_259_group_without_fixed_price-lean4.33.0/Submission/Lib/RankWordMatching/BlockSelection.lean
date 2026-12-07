/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.Linearize
import Submission.Lib.RankWordMatching.CutWords

/-! Keeping a block interval on the original side of the marked cut. -/

namespace Submission.Lib.RankWordMatching

variable {V : Type*}

theorem blockInterval_append_of_ne_nil (B C : List (Block V)) (hC : C ≠ []) :
    blockInterval (B ++ C) = blockWord B ++ blockInterval C := by
  induction B with
  | nil => rfl
  | cons e B ih =>
    rw [List.cons_append, blockInterval_cons_of_ne_nil e (B ++ C)
      (List.append_ne_nil_of_right_ne_nil B hC), ih]
    simp only [blockWord_cons, List.cons_append, List.append_assoc]

theorem blockInterval_head_exterior {A : Finset V} {B : List (Block V)}
    (hp : ProperBlocks A B) : ∀ d, (blockInterval B).head? = some d → d.1 ∉ A := by
  cases B with
  | nil => simp [blockInterval]
  | cons e B =>
    have he := (hp e (by simp)).1
    cases B <;> simpa [blockInterval] using he

theorem blockInterval_last_exterior {A : Finset V} {B : List (Block V)}
    (hp : ProperBlocks A B) : ∀ d, (blockInterval B).getLast? = some d → d.1 ∉ A := by
  rcases List.eq_nil_or_concat' B with rfl | ⟨C, e, rfl⟩
  · simp [blockInterval]
  · have he := (hp e (by simp)).1
    simpa [blockInterval_append_singleton] using he

theorem blockInterval_window (B : List (Block V)) (start count : ℕ)
    (hfit : start + count < B.length) :
    ∃ post : Word V,
      blockInterval B = blockWord (B.take start) ++
        blockInterval ((B.drop start).take count) ++ post := by
  let U := B.take start
  let Q := (B.drop start).take count
  let Z := (B.drop start).drop count
  have hparts : B = U ++ Q ++ Z := by
    dsimp [U, Q, Z]
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hZ : Z ≠ [] := by
    apply List.length_pos_iff.mp
    simp only [Z, List.length_drop]
    omega
  refine ⟨lastGap Q ++ blockInterval Z, ?_⟩
  calc
    blockInterval B = blockInterval (U ++ (Q ++ Z)) := by
      rw [← List.append_assoc, ← hparts]
    _ = blockWord U ++ blockInterval (Q ++ Z) :=
      blockInterval_append_of_ne_nil U _ (List.append_ne_nil_of_right_ne_nil Q hZ)
    _ = blockWord U ++ (blockWord Q ++ blockInterval Z) := by
      rw [blockInterval_append_of_ne_nil Q Z hZ]
    _ = blockWord U ++ blockInterval Q ++ (lastGap Q ++ blockInterval Z) := by
      rw [blockWord_eq_interval_append_lastGap Q]
      simp only [List.append_assoc]

/-- After linearizing `P ++ tail`, any block interval that avoids the
last block lies in `P` itself, even if the cut bisects a long coefficient gap. -/
theorem block_window_before_cut [DecidableEq V] (A : Finset V)
    (P tail : Word V) (B : List (Block V)) (lead trail : Word V)
    (hword : P ++ tail = lead ++ blockInterval B ++ trail)
    (hp : ProperBlocks A B)
    (hlead : ∀ d ∈ lead, d.1 ∈ A) (htrail : ∀ d ∈ trail, d.1 ∈ A)
    (htail : (exterior A tail).length ≤ 1)
    (start count : ℕ) (hcount : 0 < count) (hfit : start + count < B.length) :
    ∃ pre post : Word V,
      P = pre ++ blockInterval ((B.drop start).take count) ++ post ∧
      (exterior A (blockInterval ((B.drop start).take count))).length = count ∧
      (∀ d, (blockInterval ((B.drop start).take count)).head? = some d → d.1 ∉ A) ∧
      (∀ d, (blockInterval ((B.drop start).take count)).getLast? = some d → d.1 ∉ A) := by
  let Q := (B.drop start).take count
  have hpQ : ProperBlocks A Q := (hp.sublist (List.drop_sublist start B)).sublist
    (List.take_sublist count (B.drop start))
  have hpU : ProperBlocks A (B.take start) := hp.sublist (List.take_sublist start B)
  have hQlen : (exterior A (blockInterval Q)).length = count := by
    rw [exterior_blockInterval A Q hpQ, List.length_map]
    simp only [Q, List.length_take, List.length_drop]
    omega
  have hUlen : (exterior A (lead ++ blockWord (B.take start))).length = start := by
    rw [exterior_append, exterior_eq_nil_of_coefficient A lead hlead, List.nil_append,
      exterior_blockWord A _ hpU, List.length_map, List.length_take]
    omega
  have hext : exterior A (P ++ tail) = B.map Prod.fst := by
    rw [hword]
    simp only [exterior_append, exterior_eq_nil_of_coefficient A lead hlead,
      exterior_eq_nil_of_coefficient A trail htrail, exterior_blockInterval A B hp,
      List.nil_append, List.append_nil]
  have htotal : (exterior A P).length + (exterior A tail).length = B.length := by
    simpa only [exterior_append, List.length_append, List.length_map] using
      congrArg List.length hext
  obtain ⟨rest, hrest⟩ := blockInterval_window B start count hfit
  have hdecomp : P ++ tail = (lead ++ blockWord (B.take start)) ++
      blockInterval Q ++ (rest ++ trail) := by
    simpa only [Q, hrest, List.append_assoc] using hword
  obtain ⟨post, hpost⟩ := interval_before_cut A P tail
    (lead ++ blockWord (B.take start)) (blockInterval Q) (rest ++ trail) hdecomp
    (by omega) (blockInterval_last_exterior hpQ) (by rw [hUlen, hQlen]; omega)
  exact ⟨lead ++ blockWord (B.take start), post, hpost, hQlen,
    blockInterval_head_exterior hpQ, blockInterval_last_exterior hpQ⟩

end Submission.Lib.RankWordMatching
