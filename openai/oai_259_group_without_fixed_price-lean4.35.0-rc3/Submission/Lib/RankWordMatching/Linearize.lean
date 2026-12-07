/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.Blocks
import Submission.Lib.RankWordMatching.BackBlocks

/-! Cutting a necklace at an arbitrary original-alphabet position. -/

namespace Submission.Lib.RankWordMatching

variable {V : Type*}

theorem blockInterval_append_singleton (B : List (Block V)) (e : Block V) :
    blockInterval (B ++ [e]) = blockWord B ++ [e.1] := by
  induction B with
  | nil => rfl
  | cons f B ih =>
    rw [List.cons_append, blockInterval_cons_of_ne_nil f (B ++ [e]) (by simp), ih]
    simp only [blockWord_cons, List.cons_append, List.append_assoc]

theorem lastGap_append_singleton (B : List (Block V)) (e : Block V) :
    lastGap (B ++ [e]) = e.2 := by
  unfold lastGap
  rw [List.getLast?_append_of_ne_nil B (show [e] ≠ [] by simp)]
  rfl

/-- A cut after at least one original letter lies in the coefficient gap
following one of the exterior occurrences. The two gap pieces may be empty. -/
theorem blockWord_cut (B : List (Block V)) (before after : Word V)
    (h : blockWord B = before ++ after) :
    before = [] ∨ ∃ (B₁ B₂ : List (Block V)) (e : Block V) (l r : Word V),
      B = B₁ ++ e :: B₂ ∧ e.2 = l ++ r ∧
      before = blockWord B₁ ++ e.1 :: l ∧ after = r ++ blockWord B₂ := by
  induction B generalizing before with
  | nil =>
    left
    have hn : before ++ after = [] := h.symm
    exact (List.append_eq_nil_iff.mp hn).1
  | cons e B ih =>
    cases before with
    | nil => exact Or.inl rfl
    | cons d before =>
      have hd : d = e.1 := (List.cons.inj h.symm).1
      subst d
      have ht : e.2 ++ blockWord B = before ++ after := (List.cons.inj h).2
      rcases List.append_eq_append_iff.mp ht with ⟨s, hs, hafter⟩ | ⟨s, hgap, hafter⟩
      · rcases ih s hafter with hs0 | ⟨B₁, B₂, f, l, r, hB, hf, hs', ha⟩
        · right
          refine ⟨[], B, e, e.2, [], rfl, by simp, ?_, ?_⟩
          · simp [hs, hs0]
          · simpa [hs0] using hafter.symm
        · right
          refine ⟨e :: B₁, B₂, f, l, r, ?_, hf, ?_, ha⟩
          · simp [hB]
          · simp [hs, hs', List.append_assoc]
      · right
        exact ⟨[], B, e, before, s, rfl, hgap, rfl, hafter⟩

/-- The cyclic spelling can be linearized at any cut. The only changed
gap is the closing gap, split into the final and initial coefficient words. -/
theorem linearize_blocks [DecidableEq V] (A : Finset V) (B : List (Block V))
    (hB : B ≠ []) (hp : ProperBlocks A B) (W : Word V)
    (hW : (blockWord B).IsRotated W) :
    ∃ (start : ℕ) (lead trail : Word V),
      W = lead ++ blockInterval (B.rotate start) ++ trail ∧
      (∀ d ∈ lead, d.1 ∈ A) ∧ (∀ d ∈ trail, d.1 ∈ A) ∧
      lastGap (B.rotate start) = trail ++ lead := by
  obtain ⟨cut, hcut⟩ := hW
  let before := (blockWord B).take (cut % (blockWord B).length)
  let after := (blockWord B).drop (cut % (blockWord B).length)
  have hsplit : blockWord B = before ++ after := (List.take_append_drop _ _).symm
  have hW' : W = after ++ before := by
    rw [← hcut, List.rotate_eq_drop_append_take_mod]
  rcases blockWord_cut B before after hsplit with hb0 | ⟨B₁, B₂, e, l, r, hpart, hgap, hb, ha⟩
  · refine ⟨0, [], lastGap B, ?_, by simp, ?_, ?_⟩
    · simp only [List.rotate_zero, List.nil_append]
      rw [← blockWord_eq_interval_append_lastGap B, hsplit, hb0, List.nil_append]
      simpa [hb0] using hW'
    · have hg : lastGap B = (B.getLast hB).2 := by
        simp only [lastGap, List.getLast?_eq_some_getLast hB,
          Option.map_some, Option.getD_some]
      rw [hg]
      exact (hp _ (List.getLast_mem hB)).2
    · simp
  · have he := hp e (by rw [hpart]; simp)
    have hrot : B.rotate (B₁ ++ [e]).length = (B₂ ++ B₁) ++ [e] := by
      have hp' : B = (B₁ ++ [e]) ++ B₂ := by simpa [List.append_assoc] using hpart
      rw [hp', List.rotate_append_length_eq]
      simp only [List.append_assoc]
    refine ⟨(B₁ ++ [e]).length, r, l, ?_, ?_, ?_, ?_⟩
    · rw [hrot, blockInterval_append_singleton, blockWord_append, hW', hb, ha]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · exact fun d hd => he.2 d (by rw [hgap]; simp [hd])
    · exact fun d hd => he.2 d (by rw [hgap]; simp [hd])
    · rw [hrot, lastGap_append_singleton, hgap]

end Submission.Lib.RankWordMatching
