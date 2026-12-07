import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.refine_union_card`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.refine_union_card`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/refine_union_card/`
belong to this obligation.

The proof establishes the telescoping identity between the partial sums of
`pieceLengths S` and the sorted cut list `0 :: S.sort (· ≤ ·) ++ [1]`, then reads
off the three conjuncts: position, disjointness and the count.
-/

open scoped BigOperators

namespace Submission.Obl.refine_union_card

/-! ## The cut list -/

/-- The length of the cut list `0 :: S.sort (· ≤ ·) ++ [1]`. -/
lemma cut_length (S : Finset ℝ) :
    (0 :: (S.sort (· ≤ ·) ++ [1])).length = S.card + 2 := by
  simp [Finset.length_sort]

/-- The length of `S.sort (· ≤ ·)` is `S.card`. -/
lemma sort_length (S : Finset ℝ) :
    (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (· ≤ ·)

/-- `pieceLengths` is the consecutive-difference list of the cut list. -/
lemma pieceLengths_eq_zipWith (S : Finset ℝ) :
    LiuBangXiangYu.pieceLengths S
      = List.zipWith (fun a b => b - a) (0 :: (S.sort (· ≤ ·) ++ [1]))
          (0 :: (S.sort (· ≤ ·) ++ [1])).tail := rfl

/-- The number of pieces is `|S| + 1`. -/
lemma pieceLengths_length (S : Finset ℝ) :
    (LiuBangXiangYu.pieceLengths S).length = S.card + 1 := by
  rw [pieceLengths_eq_zipWith, List.length_zipWith, List.length_tail, cut_length]
  rw [show S.card + 2 - 1 = S.card + 1 by omega]
  exact Nat.min_eq_right (by omega)

/-! ## Telescoping

For a list `l`, the partial sums of the consecutive differences are the entries
of `l` minus its first entry. -/

lemma sum_take_zipWith_sub (l : List ℝ) (h0 : 0 < l.length) (n : ℕ) (hn : n < l.length) :
    ((List.zipWith (fun a b => b - a) l l.tail).take n).sum = l[n] - l[0] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n < l.length := by omega
    have hq : n < (List.zipWith (fun a b => b - a) l l.tail).length := by
      rw [List.length_zipWith, List.length_tail]
      exact Nat.lt_min.mpr ⟨by omega, by omega⟩
    rw [← List.take_append_getElem hq]
    simp only [List.sum_append, List.sum_singleton]
    rw [ih hn']
    have htail : n < l.tail.length := by
      rw [List.length_tail]; omega
    rw [List.getElem_zipWith, List.getElem_tail]
    ring

/-! ## Bounds on the cut list -/

/-- Every entry of the cut list is nonnegative. -/
lemma cut_mem_nonneg (S : Finset ℝ) (hS : ↑S ⊆ Set.Ioo (0 : ℝ) 1) :
    ∀ x ∈ (0 :: (S.sort (· ≤ ·) ++ [1])), 0 ≤ x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · norm_num
  rcases List.mem_append.mp hx with hx | hx
  · exact le_of_lt ((hS ((Finset.mem_sort (· ≤ ·)).mp hx)).1)
  · simp only [List.mem_singleton] at hx
    subst hx
    norm_num

/-- Every entry of the cut list is at most `1`. -/
lemma cut_mem_le_one (S : Finset ℝ) (hS : ↑S ⊆ Set.Ioo (0 : ℝ) 1) :
    ∀ x ∈ (0 :: (S.sort (· ≤ ·) ++ [1])), x ≤ 1 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · norm_num
  rcases List.mem_append.mp hx with hx | hx
  · exact le_of_lt ((hS ((Finset.mem_sort (· ≤ ·)).mp hx)).2)
  · simp only [List.mem_singleton] at hx
    subst hx
    norm_num

/-- The cut list is strictly increasing. -/
lemma cut_pairwise_lt (S : Finset ℝ) (hS : ↑S ⊆ Set.Ioo (0 : ℝ) 1) :
    (0 :: (S.sort (· ≤ ·) ++ [1])).Pairwise (· < ·) := by
  have hmem : ∀ x ∈ S.sort (· ≤ ·), x ∈ S := fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx
  have hpos : ∀ x ∈ S.sort (· ≤ ·), (0 : ℝ) < x := fun x hx => (hS (hmem x hx)).1
  have hlt1 : ∀ x ∈ S.sort (· ≤ ·), x < 1 := fun x hx => (hS (hmem x hx)).2
  have hsort : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
    have hle : (S.sort (· ≤ ·)).SortedLE :=
      List.sortedLE_iff_pairwise.mpr (Finset.pairwise_sort S (· ≤ ·))
    have hlt : (S.sort (· ≤ ·)).SortedLT :=
      hle.sortedLT_of_nodup (Finset.sort_nodup S (· ≤ ·))
    exact List.sortedLT_iff_pairwise.mp hlt
  rw [List.pairwise_cons, List.pairwise_append]
  refine ⟨?_, hsort, List.pairwise_singleton _ _, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hpos a ha
    · simp only [List.mem_singleton] at ha
      subst ha
      norm_num
  · intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact hlt1 a ha

/-- The `(j+1)`-th entry of the cut list is the `j`-th entry of `S.sort`. -/
lemma cut_getElem_succ (S : Finset ℝ) (j : ℕ) (hj : j < (S.sort (· ≤ ·)).length)
    (hj' : j + 1 < (0 :: (S.sort (· ≤ ·) ++ [1])).length) :
    (0 :: (S.sort (· ≤ ·) ++ [1]))[j + 1] = (S.sort (· ≤ ·))[j] := by
  rw [List.getElem_cons_succ, List.getElem_append_left hj]

/-! ## The cut points of the pieces

The partial sums of `pieceLengths S` are exactly the entries of the cut list.-/

/-- The partial sums of the consecutive differences of the cut list are its
entries. -/
lemma sum_take_zipWith_piece (S : Finset ℝ) (i : ℕ)
    (hi : i < (List.zipWith (fun a b => b - a) (0 :: (S.sort (· ≤ ·) ++ [1]))
      (0 :: (S.sort (· ≤ ·) ++ [1])).tail).length)
    (hli : i < (0 :: (S.sort (· ≤ ·) ++ [1])).length) :
    ((List.zipWith (fun a b => b - a) (0 :: (S.sort (· ≤ ·) ++ [1]))
      (0 :: (S.sort (· ≤ ·) ++ [1])).tail).take i).sum
      = (0 :: (S.sort (· ≤ ·) ++ [1]))[i] := by
  have h0 : 0 < (0 :: (S.sort (· ≤ ·) ++ [1])).length := by simp
  rw [sum_take_zipWith_sub _ h0 i hli]
  have hl0 : (0 :: (S.sort (· ≤ ·) ++ [1]))[0] = (0 : ℝ) := by simp
  rw [hl0, sub_zero]

/-- A piece length is the difference of two consecutive cut points. -/
lemma zipWith_piece_get (S : Finset ℝ) (i : ℕ)
    (hi : i < (List.zipWith (fun a b => b - a) (0 :: (S.sort (· ≤ ·) ++ [1]))
      (0 :: (S.sort (· ≤ ·) ++ [1])).tail).length)
    (hli : i + 1 < (0 :: (S.sort (· ≤ ·) ++ [1])).length) :
    (List.zipWith (fun a b => b - a) (0 :: (S.sort (· ≤ ·) ++ [1]))
      (0 :: (S.sort (· ≤ ·) ++ [1])).tail)[i]
      = (0 :: (S.sort (· ≤ ·) ++ [1]))[i + 1] - (0 :: (S.sort (· ≤ ·) ++ [1]))[i] := by
  have htail : i < (0 :: (S.sort (· ≤ ·) ++ [1])).tail.length := by
    rw [List.length_tail]
    omega
  rw [List.getElem_zipWith, List.getElem_tail]

end Submission.Obl.refine_union_card

theorem Submission.refine_union_card : ∀ (S : Finset ℝ), (↑S ⊆ Set.Ioo (0 : ℝ) 1) → ∀ (blocks : Fin (LiuBangXiangYu.pieceLengths S).length → List ℝ), (∀ i, (blocks i).sum = (LiuBangXiangYu.pieceLengths S).get i) → (∀ i, ∀ x ∈ blocks i, 0 < x) → (∀ i, 0 < (LiuBangXiangYu.pieceLengths S).get i) → ∀ (P : Fin (LiuBangXiangYu.pieceLengths S).length → Finset ℝ), (∀ i, ↑(P i) ⊆ Set.Ioo (((LiuBangXiangYu.pieceLengths S).take i.val).sum) (((LiuBangXiangYu.pieceLengths S).take i.val).sum + (LiuBangXiangYu.pieceLengths S).get i)) → (∀ i, (P i).card = (blocks i).length - 1) → (↑(Finset.univ.biUnion P) ⊆ Set.Ioo (0 : ℝ) 1) ∧ Disjoint S (Finset.univ.biUnion P) ∧ (Finset.univ.biUnion P).card = (List.ofFn blocks).flatten.length - (LiuBangXiangYu.pieceLengths S).length := by
  intro S hS blocks hsum hpos hqpos P hPsub hPcard
  classical
  -- basic length facts
  have hqlen : (LiuBangXiangYu.pieceLengths S).length = S.card + 1 :=
    Submission.Obl.refine_union_card.pieceLengths_length S
  have hlslen : (S.sort (· ≤ ·)).length = S.card :=
    Submission.Obl.refine_union_card.sort_length S
  have hlen : (0 :: (S.sort (· ≤ ·) ++ [1])).length = S.card + 2 :=
    Submission.Obl.refine_union_card.cut_length S
  -- bounds and monotonicity of the cut list
  have hmem0 : ∀ x ∈ (0 :: (S.sort (· ≤ ·) ++ [1])), 0 ≤ x :=
    Submission.Obl.refine_union_card.cut_mem_nonneg S hS
  have hmem1 : ∀ x ∈ (0 :: (S.sort (· ≤ ·) ++ [1])), x ≤ 1 :=
    Submission.Obl.refine_union_card.cut_mem_le_one S hS
  have hpw : (0 :: (S.sort (· ≤ ·) ++ [1])).Pairwise (· < ·) :=
    Submission.Obl.refine_union_card.cut_pairwise_lt S hS
  have hslt : (0 :: (S.sort (· ≤ ·) ++ [1])).SortedLT :=
    List.sortedLT_iff_pairwise.mpr hpw
  have hsle : (0 :: (S.sort (· ≤ ·) ++ [1])).SortedLE := hslt.sortedLE
  -- the cut points
  have hx : ∀ i : Fin (LiuBangXiangYu.pieceLengths S).length,
      ((LiuBangXiangYu.pieceLengths S).take i.val).sum =
        (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val] := by
    intro i
    exact Submission.Obl.refine_union_card.sum_take_zipWith_piece S i.val i.isLt (by omega)
  have hxb : ∀ i : Fin (LiuBangXiangYu.pieceLengths S).length,
      ((LiuBangXiangYu.pieceLengths S).take i.val).sum + (LiuBangXiangYu.pieceLengths S).get i =
        (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val + 1] := by
    intro i
    have h1 : ((LiuBangXiangYu.pieceLengths S).take i.val).sum =
        (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val] := hx i
    have h2 : (LiuBangXiangYu.pieceLengths S).get i =
        (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val + 1] -
          (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val] :=
      Submission.Obl.refine_union_card.zipWith_piece_get S i.val i.isLt (by omega)
    rw [h1, h2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- the union lies in `(0,1)`
    intro y hy
    have hy' : y ∈ Finset.univ.biUnion P := by simpa using hy
    rw [Finset.mem_biUnion] at hy'
    obtain ⟨i, -, hyi⟩ := hy'
    obtain ⟨h1, h2⟩ := hPsub i hyi
    rw [hx i] at h1
    rw [hxb i] at h2
    constructor
    · have hge : (0 : ℝ) ≤ (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val] :=
        hmem0 _ (List.get_mem (0 :: (S.sort (· ≤ ·) ++ [1])) ⟨i.val, by omega⟩)
      linarith
    · have hle : (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val + 1] ≤ 1 :=
        hmem1 _ (List.get_mem (0 :: (S.sort (· ≤ ·) ++ [1])) ⟨i.val + 1, by omega⟩)
      linarith
  · -- the union is disjoint from `S`
    rw [Finset.disjoint_iff_ne]
    intro s hs y hy
    have hy' : y ∈ Finset.univ.biUnion P := by simpa using hy
    rw [Finset.mem_biUnion] at hy'
    obtain ⟨i, -, hyi⟩ := hy'
    obtain ⟨h1, h2⟩ := hPsub i hyi
    rw [hx i] at h1
    rw [hxb i] at h2
    have hsmem : s ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hs
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hsmem
    have hsj : (0 :: (S.sort (· ≤ ·) ++ [1]))[j + 1] = s := by
      rw [Submission.Obl.refine_union_card.cut_getElem_succ S j hj (by omega), hjeq]
    intro hsame
    have hyj : y = (0 :: (S.sort (· ≤ ·) ++ [1]))[j + 1] := (hsj.trans hsame).symm
    have h1' : (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val] <
        (0 :: (S.sort (· ≤ ·) ++ [1]))[j + 1] := h1.trans_eq hyj
    have h2' : (0 :: (S.sort (· ≤ ·) ++ [1]))[j + 1] <
        (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val + 1] := hyj.symm.trans_lt h2
    have hlt1 : i.val < j + 1 :=
      (List.SortedLT.getElem_lt_getElem_iff hslt).mp h1'
    have hlt2 : j + 1 < i.val + 1 :=
      (List.SortedLT.getElem_lt_getElem_iff hslt).mp h2'
    omega
  · -- the cardinality
    have hpd : ((↑(Finset.univ : Finset (Fin (LiuBangXiangYu.pieceLengths S).length)) :
        Set (Fin (LiuBangXiangYu.pieceLengths S).length))).PairwiseDisjoint P := by
      intro i _ j _ hij
      show Disjoint (P i) (P j)
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      obtain ⟨hai1, hai2⟩ := hPsub i ha
      obtain ⟨hbj1, hbj2⟩ := hPsub j hb
      rw [hx i] at hai1
      rw [hxb i] at hai2
      rw [hx j] at hbj1
      rw [hxb j] at hbj2
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have hle : (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val + 1] ≤
            (0 :: (S.sort (· ≤ ·) ++ [1]))[j.val] :=
          hsle.getElem_le_getElem_of_le (by omega)
        rw [hab] at hai1 hai2
        linarith
      · have hle : (0 :: (S.sort (· ≤ ·) ++ [1]))[j.val + 1] ≤
            (0 :: (S.sort (· ≤ ·) ++ [1]))[i.val] :=
          hsle.getElem_le_getElem_of_le (by omega)
        rw [hab] at hai1
        linarith
    have hblen : ∀ i : Fin (LiuBangXiangYu.pieceLengths S).length, 1 ≤ (blocks i).length := by
      intro i
      have hne : blocks i ≠ [] := by
        intro hnil
        have h0 : (blocks i).sum = 0 := by simp [hnil]
        have hq0 : (LiuBangXiangYu.pieceLengths S).get i = 0 := by rw [← hsum i, h0]
        have hp := hqpos i
        linarith
      have hpos' : 0 < (blocks i).length := List.length_pos_iff.mpr hne
      omega
    have hcard : (Finset.univ.biUnion P).card =
        ∑ i : Fin (LiuBangXiangYu.pieceLengths S).length, (P i).card :=
      Finset.card_biUnion hpd
    have hstep1 : ∑ i : Fin (LiuBangXiangYu.pieceLengths S).length, (P i).card =
        ∑ i : Fin (LiuBangXiangYu.pieceLengths S).length, ((blocks i).length - 1) :=
      Finset.sum_congr rfl (fun i _ => hPcard i)
    have hstep2 : ∑ i : Fin (LiuBangXiangYu.pieceLengths S).length, ((blocks i).length - 1) =
        (∑ i : Fin (LiuBangXiangYu.pieceLengths S).length, (blocks i).length) -
          (LiuBangXiangYu.pieceLengths S).length := by
      rw [Finset.sum_tsub_distrib (s := Finset.univ) (f := fun i : Fin (LiuBangXiangYu.pieceLengths S).length => (blocks i).length) (g := fun _ => 1) (fun i _ => hblen i)]
      simp
    have hflat : (List.ofFn blocks).flatten.length =
        ∑ i : Fin (LiuBangXiangYu.pieceLengths S).length, (blocks i).length := by
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [hcard, hstep1, hstep2, hflat]
