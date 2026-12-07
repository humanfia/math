/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.Matches

/-! Spelling a necklace by exterior letters followed by coefficient gaps. -/

namespace Submission.Lib.RankWordMatching

abbrev Block (V : Type*) := (V × Bool) × Word V

variable {V G : Type*}

def blockWord (B : List (Block V)) : Word V :=
  (B.map (fun e => e.1 :: e.2)).flatten

def blockInterval : List (Block V) → Word V
  | [] => []
  | [e] => [e.1]
  | e :: f :: B => e.1 :: (e.2 ++ blockInterval (f :: B))

@[simp] theorem blockWord_nil : blockWord ([] : List (Block V)) = [] := rfl

@[simp] theorem blockWord_cons (e : Block V) (B : List (Block V)) :
    blockWord (e :: B) = e.1 :: (e.2 ++ blockWord B) := rfl

@[simp] theorem blockWord_append (B C : List (Block V)) :
    blockWord (B ++ C) = blockWord B ++ blockWord C := by simp [blockWord]

theorem blockInterval_cons_of_ne_nil (e : Block V) (B : List (Block V)) (hB : B ≠ []) :
    blockInterval (e :: B) = e.1 :: (e.2 ++ blockInterval B) := by
  cases B with
  | nil => contradiction
  | cons => rfl

theorem blockInterval_prefix (B : List (Block V)) :
    ∃ gap : Word V, blockWord B = blockInterval B ++ gap := by
  induction B with
  | nil => exact ⟨[], rfl⟩
  | cons e B ih =>
    cases B with
    | nil => exact ⟨e.2, by simp [blockWord, blockInterval]⟩
    | cons f B =>
      obtain ⟨gap, hgap⟩ := ih
      refine ⟨gap, ?_⟩
      simp only [blockWord_cons, hgap, blockInterval, List.cons_append,
        List.append_assoc]

theorem blockWord_rotate (B : List (Block V)) (start : ℕ) :
    blockWord (B.rotate start) =
      (blockWord B).rotate (blockWord (B.take (start % B.length))).length := by
  rw [List.rotate_eq_drop_append_take_mod, blockWord_append]
  have hb : blockWord B = blockWord (B.take (start % B.length)) ++
      blockWord (B.drop (start % B.length)) := by
    rw [← blockWord_append, List.take_append_drop]
  conv_rhs => rw [hb]
  exact (List.rotate_append_length_eq _ _).symm

section Proper

variable [DecidableEq V]

def ProperBlocks (A : Finset V) (B : List (Block V)) : Prop :=
  ∀ e ∈ B, e.1.1 ∉ A ∧ ∀ d ∈ e.2, d.1 ∈ A

theorem exterior_blockWord (A : Finset V) (B : List (Block V))
    (hB : ProperBlocks A B) : exterior A (blockWord B) = B.map Prod.fst := by
  induction B with
  | nil => rfl
  | cons e B ih =>
    obtain ⟨he, hgap⟩ := hB e (by simp)
    rw [blockWord_cons, exterior_cons_of_not_mem A e.1 _ he, exterior_append,
      exterior_eq_nil_of_coefficient A e.2 hgap, List.nil_append,
      ih (fun f hf => hB f (by simp [hf]))]
    rfl

theorem exterior_blockInterval (A : Finset V) (B : List (Block V))
    (hB : ProperBlocks A B) : exterior A (blockInterval B) = B.map Prod.fst := by
  induction B with
  | nil => rfl
  | cons e B ih =>
    obtain ⟨he, hgap⟩ := hB e (by simp)
    cases B with
    | nil => simp only [blockInterval, exterior_cons_of_not_mem A e.1 _ he,
        exterior_nil, List.map_cons, List.map_nil]
    | cons f B =>
      rw [blockInterval, exterior_cons_of_not_mem A e.1 _ he, exterior_append,
        exterior_eq_nil_of_coefficient A e.2 hgap, List.nil_append,
        ih (fun f hf => hB f (by simp [hf]))]
      rfl

omit [DecidableEq V] in
theorem ProperBlocks.sublist {A : Finset V} {B C : List (Block V)}
    (hB : ProperBlocks A B) (hC : C.Sublist B) : ProperBlocks A C :=
  fun e he => hB e (hC.subset he)

end Proper

section Match

variable [Group G]

/-- The coefficient comparisons supplied by bigon face equations give
an interval match. The last coefficient gap is deliberately excluded. -/
theorem gapMatch_blockInterval (A : Finset V) (x : V → G)
    (B C : List (Block V)) (hB : B ≠ []) (hlen : B.length = C.length)
    (hpB : ProperBlocks A B) (hpC : ProperBlocks A C)
    (hletters : B.map Prod.fst = C.map Prod.fst)
    (hgaps : ∀ (i : ℕ) (hi : i + 1 < B.length),
      value x B[i].2 = value x C[i].2) :
    GapMatch A x (blockInterval B) (blockInterval C) := by
  induction B generalizing C with
  | nil => contradiction
  | cons e B ih =>
    cases C with
    | nil => simp at hlen
    | cons f C =>
      have hlen' : B.length = C.length := by simpa using hlen
      have hhead : e.1 = f.1 := by simpa using (List.cons.inj hletters).1
      have htail : B.map Prod.fst = C.map Prod.fst := (List.cons.inj hletters).2
      obtain ⟨he, hegap⟩ := hpB e (by simp)
      obtain ⟨hf, hfgap⟩ := hpC f (by simp)
      by_cases hnil : B = []
      · subst B
        have hC : C = [] := List.length_eq_zero_iff.mp hlen'.symm
        subst C
        simpa only [blockInterval, hhead] using (GapMatch.single (x := x) f.1 hf)
      · have hC : C ≠ [] := by intro h; apply hnil; simpa [h] using hlen'
        have hrest : GapMatch A x (blockInterval B) (blockInterval C) := by
          apply ih C hnil hlen'
          · exact fun b hb => hpB b (by simp [hb])
          · exact fun c hc => hpC c (by simp [hc])
          · exact htail
          · intro i hi
            simpa using hgaps (i + 1) (by simpa using hi)
        rw [blockInterval_cons_of_ne_nil e B hnil, blockInterval_cons_of_ne_nil f C hC]
        rw [← hhead]
        exact .extend e.1 he e.2 f.2 _ _ hegap hfgap (hgaps 0 (by
          have := List.length_pos_iff.mpr hnil
          simp only [List.length_cons]
          omega)) hrest

end Match

end Submission.Lib.RankWordMatching
