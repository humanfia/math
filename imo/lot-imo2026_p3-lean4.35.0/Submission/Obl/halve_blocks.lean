import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.halve_blocks`

Leftover halving at the level of blocks: if a block decomposition of the pieces of `S`
has flattened block list a permutation of equal pairs plus one entry `r > 0`, then the
entry `r` of its block can be replaced by the two entries `r/2, r/2`, so that the
modified blocks still sum to the same pieces and are positive, the new flattened list is
a permutation of equal pairs only, and its length grows by exactly one.

The proof is purely combinatorial: `r` occurs in the flattened list, hence in some block
`blocks i`; that block is `pre ++ r :: post`, and we replace it by
`pre ++ r/2 :: r/2 :: post`.  Sums are preserved since `r/2 + r/2 = r`; positivity holds
since `r > 0`; and on multisets one copy of `r` becomes two copies of `r/2`, so the
paired-plus-`r` multiset becomes the paired multiset of `p ++ [r/2]`.
-/

namespace Submission.Obl.halve_blocks

/-- If `P ++ a :: S` is a permutation of `M ++ [a]`, then `P ++ S` is a permutation
of `M`.  (Only the multiset matters: both sides lose one copy of `a`.) -/
lemma perm_append_of_perm_append_singleton {α : Type*} [BEq α] [LawfulBEq α]
    {P S M : List α} {a : α}
    (h : List.Perm (P ++ a :: S) (M ++ [a])) : List.Perm (P ++ S) M := by
  rw [List.perm_iff_count] at h ⊢
  intro x
  have hx := h x
  simp [List.count_append, List.count_cons] at hx ⊢
  omega

/-- Replacing one occurrence of `a` (the one displayed in `P ++ a :: S`) by two
copies of `b` turns a permutation of `M ++ [a]` into a permutation of `M ++ [b, b]`. -/
lemma perm_replace_occurrence {α : Type*} [BEq α] [LawfulBEq α]
    {P S M : List α} {a b : α}
    (h : List.Perm (P ++ a :: S) (M ++ [a])) :
    List.Perm (P ++ b :: b :: S) (M ++ [b, b]) := by
  have h1 : List.Perm (P ++ S) M := perm_append_of_perm_append_singleton h
  have h2 : List.Perm (P ++ b :: b :: S) ((P ++ S) ++ [b, b]) := by
    have hb : List.Perm ([b, b] ++ S) (S ++ [b, b]) := List.perm_append_comm
    have := List.Perm.append_left P hb
    simpa using this
  have h3 : List.Perm ((P ++ S) ++ [b, b]) (M ++ [b, b]) := List.Perm.append_right [b, b] h1
  exact h2.trans h3

end Submission.Obl.halve_blocks

theorem Submission.halve_blocks : ∀ (S : Finset ℝ) (r : ℝ) (blocks : Fin (LiuBangXiangYu.pieceLengths S).length → List ℝ), (∀ i, (blocks i).sum = (LiuBangXiangYu.pieceLengths S).get i) → (∀ i, ∀ x ∈ blocks i, 0 < x) → 0 < r → (∃ p : List ℝ, List.Perm (List.ofFn blocks).flatten (p.flatMap (fun x => [x, x]) ++ [r])) → ∃ blocks' : Fin (LiuBangXiangYu.pieceLengths S).length → List ℝ, (∀ i, (blocks' i).sum = (LiuBangXiangYu.pieceLengths S).get i) ∧ (∀ i, ∀ x ∈ blocks' i, 0 < x) ∧ (∃ p' : List ℝ, List.Perm (List.ofFn blocks').flatten (p'.flatMap (fun x => [x, x]))) ∧ (List.ofFn blocks').flatten.length ≤ (List.ofFn blocks).flatten.length + 1 := by
  intro S r blocks hsum hpos hr hp
  classical
  obtain ⟨p, hp⟩ := hp
  -- `r` occurs in the flattened block list, hence in some block.
  have hr_mem : r ∈ (List.ofFn blocks).flatten := by
    refine hp.symm.subset ?_
    simp
  obtain ⟨blk, hblk_mem, hr_blk⟩ := List.mem_flatten.mp hr_mem
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hblk_mem
  have hri : r ∈ blocks i := hi ▸ hr_blk
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hri
  -- The block `blocks i = pre ++ r :: post` becomes `pre ++ r/2 :: r/2 :: post`.
  let A : List (List ℝ) := List.ofFn blocks
  let new : List ℝ := pre ++ r / 2 :: r / 2 :: post
  let A' : List (List ℝ) := A.set i.val new
  let blocks' : Fin (LiuBangXiangYu.pieceLengths S).length → List ℝ :=
    fun j => A'[j.val]'(by simp [A', A])
  have hAi : A[i.val]'(by simp [A]) = pre ++ r :: post := by
    simpa [A] using hsplit
  -- Decompose `A` at position `i.val`.
  have hA_take : A = A.take i.val ++ (pre ++ r :: post) :: A.drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val A]
    rw [← List.getElem_cons_drop (as := A) (i := i.val) (by simp [A]), hAi]
  have hAflat : A.flatten = (A.take i.val).flatten ++ (pre ++ r :: post) ++ (A.drop (i.val + 1)).flatten := by
    conv_lhs => rw [hA_take]
    rw [List.flatten_append, List.flatten_cons]
    simp only [List.append_assoc, List.cons_append]
  have hA'flat : A'.flatten = (A.take i.val).flatten ++ new ++ (A.drop (i.val + 1)).flatten := by
    simp only [A']
    rw [List.set_eq_take_append_cons_drop, if_pos (by simp [A])]
    rw [List.flatten_append, List.flatten_cons]
    simp only [List.append_assoc]
  -- The modified block list is the list `A'` of blocks.
  have hofn : List.ofFn blocks' = A' := by
    apply List.ext_getElem
    · simp [A', A]
    · intro k h1 h2
      simp only [List.getElem_ofFn]
      simp only [blocks']
  have hblocks'_i : blocks' i = new := by
    simp [blocks', A', List.getElem_set_self]
  have hblocks'_ne : ∀ j : Fin (LiuBangXiangYu.pieceLengths S).length, j ≠ i → blocks' j = blocks j := by
    intro j hj
    have hjne : i.val ≠ j.val := by
      intro h
      exact hj (Fin.ext h.symm)
    have hjlen : j.val < A.length := by simpa [A] using j.isLt
    simp only [blocks']
    rw [List.getElem_set_ne (i := i.val) (j := j.val) hjne (by simpa [A'] using hjlen)]
    simp [A, List.getElem_ofFn]
  -- The permutation statement for the new flattened list.
  have hP : ((A.take i.val).flatten ++ pre) ++ r :: (post ++ (A.drop (i.val + 1)).flatten) = A.flatten := by
    rw [hAflat]
    simp only [List.append_assoc, List.cons_append]
  have hkey : List.Perm (((A.take i.val).flatten ++ pre) ++ r :: (post ++ (A.drop (i.val + 1)).flatten))
      (p.flatMap (fun x => [x, x]) ++ [r]) := by
    rw [hP]
    exact hp
  have hkey' := Submission.Obl.halve_blocks.perm_replace_occurrence
    (P := (A.take i.val).flatten ++ pre)
    (S := post ++ (A.drop (i.val + 1)).flatten)
    (M := p.flatMap (fun x => [x, x])) (a := r) (b := r / 2) hkey
  have hA'flat2 : A'.flatten =
      ((A.take i.val).flatten ++ pre) ++ r / 2 :: r / 2 :: (post ++ (A.drop (i.val + 1)).flatten) := by
    rw [hA'flat]
    simp [new, List.append_assoc]
  have hpermA' : List.Perm A'.flatten (p.flatMap (fun x => [x, x]) ++ [r / 2, r / 2]) := by
    rw [hA'flat2]
    exact hkey'
  have hp' : (p ++ [r / 2]).flatMap (fun x => [x, x]) =
      p.flatMap (fun x => [x, x]) ++ [r / 2, r / 2] := by
    simp [List.flatMap_append]
  have hnew_sum : new.sum = (blocks i).sum := by
    rw [hsplit]
    simp only [new, List.sum_append, List.sum_cons, List.sum_nil]
    ring
  refine ⟨blocks', ?_, ?_, ?_, ?_⟩
  · -- the block sums are unchanged
    intro j
    by_cases hji : j = i
    · rw [hji, hblocks'_i, hnew_sum]
      exact hsum i
    · rw [hblocks'_ne j hji]
      exact hsum j
  · -- positivity
    intro j x hx
    have hr2 : 0 < r / 2 := by linarith
    by_cases hji : j = i
    · rw [hji, hblocks'_i] at hx
      simp only [new, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | hx | hx | hx
      · exact hpos i x (by rw [hsplit]; exact List.mem_append_left _ hx)
      · rw [hx]; exact hr2
      · rw [hx]; exact hr2
      · exact hpos i x (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    · rw [hblocks'_ne j hji] at hx
      exact hpos j x hx
  · -- the new flattened list is a list of equal pairs
    refine ⟨p ++ [r / 2], ?_⟩
    rw [hp', hofn]
    exact hpermA'
  · -- the length grows by at most one (exactly one)
    rw [hofn]
    have hlen : A'.flatten.length = A.flatten.length + 1 := by
      rw [hA'flat, hAflat]
      simp only [new, List.length_append, List.length_cons, List.length_nil]
      omega
    exact le_of_eq hlen
