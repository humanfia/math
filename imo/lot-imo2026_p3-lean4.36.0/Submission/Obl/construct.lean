import Mathlib
import ChallengeDeps
import Submission.Obl.two_row_matching
import Submission.Obl.refine_blocks
set_option linter.unusedVariables false

/-!
# `Submission.construct`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.construct`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/construct/`
belong to this obligation.
-/

namespace Submission.Obl.construct

open LiuBangXiangYu

/-! ## Elementary facts about `pieceLengths` -/

lemma pieceLengths_length (S : Finset ℝ) : (pieceLengths S).length = S.card + 1 := by
  unfold pieceLengths
  have hlen : (0 :: (S.sort (· ≤ ·)) ++ [1] : List ℝ).length = S.card + 2 := by
    simp [Finset.length_sort]
  have htail : ((0 :: (S.sort (· ≤ ·)) ++ [1] : List ℝ).tail).length = S.card + 1 := by
    rw [List.length_tail, hlen]
    omega
  rw [List.length_zipWith, hlen, htail, Nat.min_eq_right]
  omega

/-! ## Sums over sorted lists -/

lemma sum_map_sort {m : ℕ} (s : Finset (Fin m)) (f : Fin m → ℝ) :
    ((s.sort (· ≤ ·)).map f).sum = s.sum f := by
  rw [← List.sum_toFinset f (Finset.sort_nodup s (· ≤ ·)), Finset.sort_toFinset]

/-- Sum over a finset where one point is replaced by `f i₀ - r`. -/
lemma sum_ite_sub {m : ℕ} (G : Finset (Fin m)) (i₀ : Fin m) (h₀ : i₀ ∈ G)
    (f : Fin m → ℝ) (r : ℝ) :
    G.sum (fun i => if i = i₀ then f i - r else f i) = G.sum f - r := by
  have h₁ : G.sum (fun i => if i = i₀ then f i - r else f i)
      = (G.erase i₀).sum (fun i => if i = i₀ then f i - r else f i) + (f i₀ - r) := by
    simpa using (Finset.sum_erase_add G (fun i => if i = i₀ then f i - r else f i) h₀).symm
  have h₂ : (G.erase i₀).sum (fun i => if i = i₀ then f i - r else f i)
      = (G.erase i₀).sum f := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [hne]
  have h₃ : G.sum f = (G.erase i₀).sum f + f i₀ :=
    (Finset.sum_erase_add G f h₀).symm
  linarith

/-! ## A version of `two_row_matching` allowing zeros in the first row -/

lemma sum_filter_ne_zero (a : List ℝ) : (a.filter (fun x => x ≠ 0)).sum = a.sum := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · have h1 : (x :: xs).filter (fun y => decide (y ≠ 0))
          = xs.filter (fun y => decide (y ≠ 0)) :=
        List.filter_cons_of_neg (by simp [hx])
      rw [h1, ih]
      simp [hx]
    · have h1 : (x :: xs).filter (fun y => decide (y ≠ 0))
          = x :: xs.filter (fun y => decide (y ≠ 0)) :=
        List.filter_cons_of_pos (by simp [hx])
      rw [h1, List.sum_cons, ih]
      simp

/-- Removing the zeros of a list, mapping a list of blocks whose sums are the
filtered list, and reinserting zero blocks gives a list of blocks whose sums are
the original list, with the same flattening. -/
lemma exists_map_sum_of_filter (a : List ℝ) (A' : List (List ℝ))
    (h : A'.map List.sum = a.filter (fun x => x ≠ 0))
    (hpos : ∀ bl ∈ A', ∀ x ∈ bl, 0 < x) :
    ∃ A : List (List ℝ), A.map List.sum = a ∧ A.flatten = A'.flatten ∧
      (∀ bl ∈ A, ∀ x ∈ bl, 0 < x) := by
  induction a generalizing A' with
  | nil =>
    have hA' : A' = [] := by
      simpa using (List.map_eq_nil_iff.mp h)
    subst hA'
    exact ⟨[], rfl, rfl, by simp⟩
  | cons x xs ih =>
    by_cases hx : x = 0
    · have hf : (x :: xs).filter (fun y => decide (y ≠ 0))
          = xs.filter (fun y => decide (y ≠ 0)) := by
        subst hx
        rw [List.filter_cons_of_neg]
        simp
      rw [hf] at h
      obtain ⟨A, hA, hfl, hposA⟩ := ih A' h hpos
      refine ⟨[] :: A, ?_, ?_, ?_⟩
      · simp [hA, hx]
      · simp [hfl]
      · intro bl hbl x hx'
        rcases List.mem_cons.mp hbl with rfl | hbl
        · simp at hx'
        · exact hposA bl hbl x hx'
    · have hpx : (fun y : ℝ => decide (y ≠ 0)) x = true := by simp [hx]
      have hf : (x :: xs).filter (fun y => decide (y ≠ 0))
          = x :: xs.filter (fun y => decide (y ≠ 0)) :=
        List.filter_cons_of_pos hpx
      rw [hf, List.map_eq_cons_iff] at h
      obtain ⟨A₀, A₁, hA'eq, hs, hA₁⟩ := h
      have hA'pos : ∀ bl ∈ A₀ :: A₁, ∀ x ∈ bl, 0 < x := by rw [← hA'eq]; exact hpos
      have hpos₀ : ∀ x ∈ A₀, 0 < x := fun x hx' => hA'pos A₀ (List.mem_cons_self ..) x hx'
      have hpos₁ : ∀ bl ∈ A₁, ∀ x ∈ bl, 0 < x := fun bl hbl =>
        hA'pos bl (List.mem_cons_of_mem _ hbl)
      obtain ⟨A, hA, hfl, hposA⟩ := ih A₁ hA₁ hpos₁
      refine ⟨A₀ :: A, ?_, ?_, ?_⟩
      · rw [List.map_cons, hs, hA]
      · simp [hA'eq, hfl]
      · intro bl hbl x hx'
        rcases List.mem_cons.mp hbl with rfl | hbl
        · exact hpos₀ x hx'
        · exact hposA bl hbl x hx'

lemma two_row_matching_nonneg (a b : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x)
    (hb : ∀ x ∈ b, 0 < x) (hsum : a.sum = b.sum) :
    ∃ A B : List (List ℝ), A.map List.sum = a ∧ B.map List.sum = b ∧
      A.flatten.length ≤ a.length + b.length - 1 ∧ List.Perm A.flatten B.flatten ∧
      (∀ bl ∈ A, ∀ x ∈ bl, 0 < x) ∧ (∀ bl ∈ B, ∀ x ∈ bl, 0 < x) := by
  have ha'pos : ∀ x ∈ a.filter (fun y => decide (y ≠ 0)), 0 < x := by
    intro x hx
    obtain ⟨hmem, hpred⟩ := List.mem_filter.mp hx
    have hne : x ≠ 0 := by simpa using hpred
    exact lt_of_le_of_ne (ha x hmem) hne.symm
  have hsum' : (a.filter (fun y => decide (y ≠ 0))).sum = b.sum :=
    (sum_filter_ne_zero a).trans hsum
  obtain ⟨A', B, hA', hB, hlen, hperm, hposA', hposB⟩ :=
    two_row_matching (a.filter (fun y => decide (y ≠ 0))) b ha'pos hb hsum'
  obtain ⟨A, hA, hflat, hposA⟩ := exists_map_sum_of_filter a A' hA' hposA'
  refine ⟨A, B, hA, hB, ?_, ?_, hposA, hposB⟩
  · have h1 : A.flatten.length = A'.flatten.length := by rw [hflat]
    have h2 : (a.filter (fun y => decide (y ≠ 0))).length ≤ a.length := List.length_filter_le _ _
    omega
  · rwa [hflat]

end Submission.Obl.construct

namespace Submission.Obl.construct

/-! ## The per-piece block assignment -/

/-- For each piece `i` of `l`, the list of sub-blocks into which it is cut:
pieces in `G₁` receive the `X`-blocks at their rank in `G₁.sort`, pieces in `G₂`
the `B`-blocks at their rank in `G₂.sort`, and the remaining pieces are halved. -/
noncomputable def mkBlocks (l : List ℝ) (G₁ G₂ : Finset (Fin l.length))
    (X B : List (List ℝ)) (hX : X.length = G₁.card) (hB : B.length = G₂.card) :
    Fin l.length → List ℝ := by
  classical
  exact fun i =>
    if hi : i ∈ G₁ then
      X.get ⟨(G₁.sort (· ≤ ·)).idxOf i, by
        have h1 : (G₁.sort (· ≤ ·)).idxOf i < (G₁.sort (· ≤ ·)).length :=
          List.idxOf_lt_length_iff.mpr (by rwa [Finset.mem_sort])
        have h2 : (G₁.sort (· ≤ ·)).length = G₁.card := Finset.length_sort _
        omega⟩
    else if hj : i ∈ G₂ then
      B.get ⟨(G₂.sort (· ≤ ·)).idxOf i, by
        have h1 : (G₂.sort (· ≤ ·)).idxOf i < (G₂.sort (· ≤ ·)).length :=
          List.idxOf_lt_length_iff.mpr (by rwa [Finset.mem_sort])
        have h2 : (G₂.sort (· ≤ ·)).length = G₂.card := Finset.length_sort _
        omega⟩
    else [l.get i / 2, l.get i / 2]

lemma mkBlocks_apply_left (l : List ℝ) (G₁ G₂ : Finset (Fin l.length))
    (X B : List (List ℝ)) (hX : X.length = G₁.card) (hB : B.length = G₂.card)
    (k : Fin (G₁.sort (· ≤ ·)).length) :
    mkBlocks l G₁ G₂ X B hX hB ((G₁.sort (· ≤ ·)).get k) =
      X.get (Fin.cast (by rw [Finset.length_sort]; rw [← hX]) k) := by
  classical
  have hmem : (G₁.sort (· ≤ ·)).get k ∈ G₁ := by
    rw [← Finset.mem_sort (s := G₁) (r := (· ≤ ·))]
    exact List.get_mem _ k
  simp only [mkBlocks]
  rw [dif_pos hmem]
  congr 1
  apply Fin.ext
  simp only [Fin.val_cast]
  exact List.get_idxOf (Finset.sort_nodup (s := G₁) (r := (· ≤ ·))) k

lemma mkBlocks_apply_right (l : List ℝ) (G₁ G₂ : Finset (Fin l.length))
    (X B : List (List ℝ)) (hX : X.length = G₁.card) (hB : B.length = G₂.card)
    (hdisj : Disjoint G₁ G₂) (k : Fin (G₂.sort (· ≤ ·)).length) :
    mkBlocks l G₁ G₂ X B hX hB ((G₂.sort (· ≤ ·)).get k) =
      B.get (Fin.cast (by rw [Finset.length_sort]; rw [← hB]) k) := by
  classical
  have hmem : (G₂.sort (· ≤ ·)).get k ∈ G₂ := by
    rw [← Finset.mem_sort (s := G₂) (r := (· ≤ ·))]
    exact List.get_mem _ k
  have hnot : (G₂.sort (· ≤ ·)).get k ∉ G₁ := by
    intro h
    exact (Finset.disjoint_left.mp hdisj h) hmem
  simp only [mkBlocks]
  rw [dif_neg hnot, dif_pos hmem]
  congr 1
  apply Fin.ext
  simp only [Fin.val_cast]
  exact List.get_idxOf (Finset.sort_nodup (s := G₂) (r := (· ≤ ·))) k

lemma map_mkBlocks_left (l : List ℝ) (G₁ G₂ : Finset (Fin l.length))
    (X B : List (List ℝ)) (hX : X.length = G₁.card) (hB : B.length = G₂.card) :
    (G₁.sort (· ≤ ·)).map (mkBlocks l G₁ G₂ X B hX hB) = X := by
  apply List.ext_getElem
  · rw [List.length_map, Finset.length_sort, hX]
  · intro i hi1 hi2
    rw [List.getElem_map]
    have hk : i < (G₁.sort (· ≤ ·)).length := by rwa [List.length_map] at hi1
    rw [← List.get_eq_getElem (l := G₁.sort (· ≤ ·)) (i := ⟨i, hk⟩)]
    rw [mkBlocks_apply_left]
    have hfin : (Fin.cast (by rw [Finset.length_sort]; rw [← hX]) ⟨i, hk⟩ : Fin X.length) = ⟨i, hi2⟩ := by
      apply Fin.ext
      simp
    rw [hfin, List.get_eq_getElem]

lemma map_mkBlocks_right (l : List ℝ) (G₁ G₂ : Finset (Fin l.length))
    (X B : List (List ℝ)) (hX : X.length = G₁.card) (hB : B.length = G₂.card)
    (hdisj : Disjoint G₁ G₂) :
    (G₂.sort (· ≤ ·)).map (mkBlocks l G₁ G₂ X B hX hB) = B := by
  apply List.ext_getElem
  · rw [List.length_map, Finset.length_sort, hB]
  · intro i hi1 hi2
    rw [List.getElem_map]
    have hk : i < (G₂.sort (· ≤ ·)).length := by rwa [List.length_map] at hi1
    rw [← List.get_eq_getElem (l := G₂.sort (· ≤ ·)) (i := ⟨i, hk⟩)]
    rw [mkBlocks_apply_right (hdisj := hdisj)]
    have hfin : (Fin.cast (by rw [Finset.length_sort]; rw [← hB]) ⟨i, hk⟩ : Fin B.length) = ⟨i, hi2⟩ := by
      apply Fin.ext
      simp
    rw [hfin, List.get_eq_getElem]

/-! ## Helper: `l.flatMap pairs ~ l ++ l` -/

lemma flatMap_pairs_perm (l : List ℝ) :
    List.Perm (List.flatMap (fun x => [x, x]) l) (l ++ l) := by
  rw [← Multiset.coe_eq_coe]
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hc : ∀ (y : ℝ) (ys : List ℝ), (↑(y :: ys) : Multiset ℝ) = {y} + ↑ys := by
      intro y ys; simp
    have hd : ∀ y : ℝ, (↑[y, y] : Multiset ℝ) = {y} + {y} := by
      intro y
      rw [show ([y, y] : List ℝ) = y :: [y] from rfl, hc y [y], Multiset.coe_singleton]
    have h1 : (↑(List.flatMap (fun y => [y, y]) (x :: xs)) : Multiset ℝ)
        = {x} + {x} + ↑(List.flatMap (fun y => [y, y]) xs) := by
      rw [show List.flatMap (fun y => [y, y]) (x :: xs)
          = [x, x] ++ List.flatMap (fun y => [y, y]) xs from rfl]
      rw [← Multiset.coe_add, hd]
    have h2 : (↑((x :: xs) ++ (x :: xs)) : Multiset ℝ) = {x} + ↑xs + {x} + ↑xs := by
      change (↑(x :: (xs ++ x :: xs)) : Multiset ℝ) = {x} + ↑xs + {x} + ↑xs
      rw [hc, ← Multiset.coe_add, hc]
      ac_rfl
    rw [h1, h2, ih, ← Multiset.coe_add]
    ac_rfl

/-! ## The main theorem -/

/-- If `B.map List.sum = b`, the `j`-th block of `B` sums to `b[j]`. -/
lemma getElem_eq_of_map_sum {α : Type*} [AddCommMonoid α] (B : List (List α)) (b : List α)
    (hB : B.map List.sum = b) (j : ℕ) (hj : j < B.length) (hjb : j < b.length) :
    (B[j]'hj).sum = b[j]'hjb := by
  have hmap : (B.map List.sum)[j]'(by rw [List.length_map]; exact hj) = (B[j]'hj).sum :=
    List.getElem_map ..
  have hopt : (B.map List.sum)[j]? = b[j]? := congrArg (fun L => L[j]?) hB
  rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hj)] at hopt
  rw [List.getElem?_eq_getElem hjb] at hopt
  have h2 : (B.map List.sum)[j]'(by rw [List.length_map]; exact hj) = b[j]'hjb :=
    Option.some.inj hopt
  rw [hmap] at h2
  exact h2

end Submission.Obl.construct

open LiuBangXiangYu
open Submission.Obl.construct

theorem Submission.construct : ∀ (S : Finset ℝ), (↑S ⊆ Set.Ioo (0 : ℝ) 1) → ∀ (G₁ G₂ : Finset (Fin (LiuBangXiangYu.pieceLengths S).length)) (r : ℝ), (∀ i, 0 < (LiuBangXiangYu.pieceLengths S).get i) → Disjoint G₁ G₂ → 0 ≤ r → (G₁.sum (fun i => (LiuBangXiangYu.pieceLengths S).get i) - G₂.sum (fun i => (LiuBangXiangYu.pieceLengths S).get i) = r) → (∀ i ∈ G₁ ∪ G₂, r ≤ (LiuBangXiangYu.pieceLengths S).get i) → (r = 0 → G₁.Nonempty ∧ G₂.Nonempty) → ∃ B : Finset ℝ, (↑B ⊆ Set.Ioo (0 : ℝ) 1) ∧ Disjoint S B ∧ B.card ≤ S.card ∧ (∃ p : List ℝ, List.Perm (LiuBangXiangYu.pieceLengths (S ∪ B)) (p.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r]))) ∧ (r ≠ 0 → ∃ B' : Finset ℝ, (↑B' ⊆ Set.Ioo (0 : ℝ) 1) ∧ Disjoint S B' ∧ B'.card ≤ S.card + 1 ∧ ∃ p' : List ℝ, List.Perm (LiuBangXiangYu.pieceLengths (S ∪ B')) (p'.flatMap (fun x => [x, x]))) := by
  intro S hS G₁ G₂ r hqpos hdisj hr hsum hge hnz
  let l : List ℝ := pieceLengths S
  have hl_len : l.length = S.card + 1 := pieceLengths_length S
  have hq : ∀ i : Fin l.length, 0 < l.get i := hqpos
  have hsumq : G₁.sum (fun i : Fin l.length => l.get i) - G₂.sum (fun i : Fin l.length => l.get i) = r := hsum
  have hgeq : ∀ i ∈ G₁ ∪ G₂, r ≤ l.get i := hge
  -- G₁ is nonempty
  have hG₁ne : G₁.Nonempty := by
    rcases lt_or_eq_of_le hr with hlt | heq
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hG₂nonneg : 0 ≤ G₂.sum (fun i => l.get i) :=
        Finset.sum_nonneg (fun i _ => le_of_lt (hq i))
      have h0 : G₁.sum (fun i => l.get i) = 0 := by rw [hne, Finset.sum_empty]
      rw [h0] at hsumq
      linarith
    · exact (hnz heq.symm).1
  have hG₁card_pos : 0 < G₁.card := Finset.card_pos.mpr hG₁ne
  -- sorted lists of indices
  set l1 : List (Fin l.length) := G₁.sort (· ≤ ·) with hl1
  set l2 : List (Fin l.length) := G₂.sort (· ≤ ·) with hl2
  have hl1card : l1.length = G₁.card := by rw [hl1]; exact Finset.length_sort (s := G₁) (r := (· ≤ ·))
  have hl2card : l2.length = G₂.card := by rw [hl2]; exact Finset.length_sort (s := G₂) (r := (· ≤ ·))
  have hl1nodup : l1.Nodup := by rw [hl1]; exact Finset.sort_nodup (s := G₁) (r := (· ≤ ·))
  have hl2nodup : l2.Nodup := by rw [hl2]; exact Finset.sort_nodup (s := G₂) (r := (· ≤ ·))
  have hl1len : 0 < l1.length := by rw [hl1card]; exact hG₁card_pos
  set i₀ : Fin l.length := l1.get ⟨0, hl1len⟩ with hi₀
  have hi₀mem : i₀ ∈ G₁ := by
    rw [hi₀]
    exact (Finset.mem_sort (s := G₁) (r := (· ≤ ·))).mp
      (by rw [← hl1]; exact List.get_mem l1 ⟨0, hl1len⟩)
  have hge₀ : r ≤ l.get i₀ := hgeq i₀ (Finset.mem_union_left _ hi₀mem)
  set rest : ℝ := l.get i₀ - r with hrest
  have hrest_nonneg : 0 ≤ rest := by rw [hrest]; linarith
  -- the leftover piece list
  set leftover : List ℝ := if r = 0 then [] else [r] with hleftover
  have hleftover_sum : leftover.sum = r := by
    rw [hleftover]
    split_ifs with h
    · simp [h]
    · simp
  have hleftover_pos : ∀ x ∈ leftover, 0 < x := by
    rw [hleftover]
    split_ifs with h
    · simp
    · intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]
      exact lt_of_le_of_ne hr (Ne.symm h)
  have hleftover_len : leftover.length ≤ 1 := by
    rw [hleftover]; split_ifs <;> simp
  set hpair : List ℝ := [r / 2, r / 2] with hhpair
  have hpair_sum : hpair.sum = r := by
    rw [hhpair]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    ring
  have hpair_len : hpair.length = 2 := by rw [hhpair]; simp
  -- the two rows
  set f₁ : Fin l.length → ℝ := fun i => if i = i₀ then rest else l.get i with hf₁
  set a : List ℝ := l1.map f₁ with ha
  set b : List ℝ := l2.map l.get with hb
  have ha_len : a.length = G₁.card := by rw [ha, List.length_map, hl1card]
  have hb_len : b.length = G₂.card := by rw [hb, List.length_map, hl2card]
  have ha_pos_len : 0 < a.length := by rw [ha_len]; exact hG₁card_pos
  have ha_sum : a.sum = G₁.sum (fun i => l.get i) - r := by
    rw [ha]
    have hcongr : l1.map f₁
        = l1.map (fun i => if i = i₀ then l.get i - r else l.get i) := by
      apply List.map_congr_left
      intro i hi
      rw [hf₁]
      by_cases h : i = i₀
      · simp [h, hrest]
      · simp [h]
    rw [hcongr, hl1, sum_map_sort G₁ (fun i => if i = i₀ then l.get i - r else l.get i)]
    rw [sum_ite_sub G₁ i₀ hi₀mem (fun i => l.get i) r]
  have hb_sum : b.sum = G₂.sum (fun i => l.get i) := by
    rw [hb, hl2, sum_map_sort G₂ (fun i => l.get i)]
  have hab : a.sum = b.sum := by
    rw [ha_sum, hb_sum]
    linarith
  have ha_nonneg : ∀ x ∈ a, 0 ≤ x := by
    intro x hx
    rw [ha] at hx
    obtain ⟨i, hi, hfi⟩ := List.mem_map.mp hx
    rw [← hfi, hf₁]
    by_cases h : i = i₀
    · show 0 ≤ (if i = i₀ then rest else l.get i)
      rw [if_pos h, hrest]; linarith
    · show 0 ≤ (if i = i₀ then rest else l.get i)
      rw [if_neg h]; exact le_of_lt (hq i)
  have hb_pos : ∀ x ∈ b, 0 < x := by
    intro x hx
    rw [hb] at hx
    obtain ⟨i, hi, hfi⟩ := List.mem_map.mp hx
    rw [← hfi]
    exact hq i
  -- two-row matching
  obtain ⟨A, B, hA, hB, hAbound, hABperm, hApos, hBpos⟩ :=
    two_row_matching_nonneg a b ha_nonneg hb_pos hab
  have hA_len : A.length = G₁.card := by
    have h := congrArg List.length hA
    rw [List.length_map, ha_len] at h
    exact h
  have hB_len : B.length = G₂.card := by
    have h := congrArg List.length hB
    rw [List.length_map, hb_len] at h
    exact h
  have hA0pos : 0 < A.length := by rw [hA_len]; exact hG₁card_pos
  have hA_ne : A ≠ [] := by
    intro h; rw [h] at hA0pos; simp at hA0pos
  set a₀ : List ℝ := A[0]'(by rw [hA_len]; exact hG₁card_pos) with ha₀
  have hA_split : A = a₀ :: A.tail := by
    rw [ha₀, List.getElem_zero]
    exact (List.cons_head_tail hA_ne).symm
  have hA_flatten : A.flatten = a₀ ++ A.tail.flatten := by
    conv_lhs => rw [hA_split]
    rw [List.flatten_cons]
  let Xof : List ℝ → List (List ℝ) := fun E => (E ++ a₀) :: A.tail
  have hXof_len : ∀ E, (Xof E).length = G₁.card := by
    intro E
    change ((E ++ a₀) :: A.tail).length = G₁.card
    rw [List.length_cons, List.length_tail, hA_len]
    omega
  have hXof_flatten : ∀ E, (Xof E).flatten = E ++ A.flatten := by
    intro E
    change ((E ++ a₀) :: A.tail).flatten = E ++ A.flatten
    rw [List.flatten_cons, hA_flatten, List.append_assoc]
  have ha₀_sum : a₀.sum = rest := by
    have ha0q : a[0]? = some rest := by
      rw [ha, List.getElem?_map]
      have h0 : l1[0]? = some i₀ := by
        rw [List.getElem?_eq_getElem (by rw [hl1card]; exact hG₁card_pos)]
        congr 1
      rw [h0]
      simp [hf₁]
    have hA0q : (A.map List.sum)[0]? = some a₀.sum := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hA_len]; exact hG₁card_pos)]
      simp [ha₀]
    have hopt : (A.map List.sum)[0]? = a[0]? := congrArg (fun L => L[0]?) hA
    rw [hA0q, ha0q] at hopt
    exact Option.some.inj hopt
  have hXof_get_sum : ∀ (E : List ℝ), E.sum = r → ∀ k : Fin G₁.card,
      ((Xof E).get (Fin.cast (hXof_len E).symm k)).sum
        = l.get (l1.get ⟨k.val, by rw [hl1card]; exact k.isLt⟩) := by
    intro E hE k
    rcases k with ⟨n, hn⟩
    cases n with
    | zero =>
      have hget : (Xof E).get (Fin.cast (hXof_len E).symm ⟨0, hn⟩) = E ++ a₀ := by
        rw [List.get_eq_getElem]
        change ((E ++ a₀) :: A.tail)[0] = E ++ a₀
        simp
      rw [hget, List.sum_append, hE, ha₀_sum]
      have h0 : l1.get ⟨0, by rw [hl1card]; exact hn⟩ = i₀ := hi₀.symm
      rw [h0]
      linarith
    | succ m =>
      have hget : (Xof E).get (Fin.cast (hXof_len E).symm ⟨m+1, hn⟩)
          = A.get ⟨m+1, by rw [hA_len]; omega⟩ := by
        rw [List.get_eq_getElem]
        change ((E ++ a₀) :: A.tail)[m+1]'(by simp only [List.length_cons, List.length_tail]; omega)
          = A.get ⟨m+1, by rw [hA_len]; omega⟩
        rw [List.getElem_cons_succ]
        rw [List.getElem_tail (h := by
          have h1 : A.tail.length = A.length - 1 := List.length_tail
          have h2 : A.length = G₁.card := hA_len
          omega)]
        rw [List.get_eq_getElem]
      rw [hget]
      have hAsum : (A.get ⟨m+1, by rw [hA_len]; omega⟩).sum
          = a.get ⟨m+1, by rw [ha_len]; omega⟩ := by
        have hopt : (A.map List.sum)[m+1]? = a[m+1]? := congrArg (fun L => L[m+1]?) hA
        have hAq : (A.map List.sum)[m+1]?
            = some ((A[m+1]'(by rw [hA_len]; omega)).sum) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hA_len]; omega)]
          simp
        have haq : a[m+1]? = some (a[m+1]'(by rw [ha_len]; omega)) :=
          List.getElem?_eq_getElem (by rw [ha_len]; omega)
        rw [hAq, haq] at hopt
        have h1 := Option.some.inj hopt
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact h1
      rw [hAsum]
      have hag : a.get ⟨m+1, by rw [ha_len]; omega⟩
          = f₁ (l1.get ⟨m+1, by rw [hl1card]; omega⟩) := by
        have haq : a[m+1]? = (l1[m+1]?).map f₁ := by rw [ha, List.getElem?_map]
        rw [List.getElem?_eq_getElem (by rw [ha_len]; omega)] at haq
        rw [List.getElem?_eq_getElem (by rw [hl1card]; omega)] at haq
        have h1 := Option.some.inj haq
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact h1
      rw [hag, hf₁]
      have hne : l1.get ⟨m+1, by rw [hl1card]; omega⟩ ≠ i₀ := by
        intro h
        have h1 : l1.idxOf (l1.get ⟨m+1, by rw [hl1card]; omega⟩) = m+1 :=
          List.get_idxOf hl1nodup ⟨m+1, by rw [hl1card]; omega⟩
        have h2 : l1.idxOf i₀ = 0 := by
          rw [hi₀]; exact List.get_idxOf hl1nodup ⟨0, hl1len⟩
        rw [h] at h1
        omega
      simp only [if_neg hne]
  
  -- positivity of the blocks of `Xof E`
  have hXof_get_zero : ∀ E : List ℝ,
      (Xof E).get (Fin.cast (hXof_len E).symm ⟨0, hG₁card_pos⟩) = E ++ a₀ := by
    intro E
    rw [List.get_eq_getElem]
    change ((E ++ a₀) :: A.tail)[0] = E ++ a₀
    simp
  have hXof_get_succ : ∀ (E : List ℝ) (m : ℕ) (hm : m + 1 < G₁.card),
      (Xof E).get (Fin.cast (hXof_len E).symm ⟨m+1, hm⟩)
        = A.get ⟨m+1, by rw [hA_len]; omega⟩ := by
    intro E m hm
    rw [List.get_eq_getElem]
    change ((E ++ a₀) :: A.tail)[m+1]'(by simp only [List.length_cons, List.length_tail]; omega)
      = A.get ⟨m+1, by rw [hA_len]; omega⟩
    rw [List.getElem_cons_succ]
    rw [List.getElem_tail (h := by
      have h1 : A.tail.length = A.length - 1 := List.length_tail
      have h2 : A.length = G₁.card := hA_len
      omega)]
    rw [List.get_eq_getElem]
  have hXof_pos : ∀ (E : List ℝ), (∀ x ∈ E, 0 < x) → ∀ k : Fin G₁.card,
      ∀ x ∈ (Xof E).get (Fin.cast (hXof_len E).symm k), 0 < x := by
    intro E hEpos k
    rcases k with ⟨n, hn⟩
    cases n with
    | zero =>
      rw [hXof_get_zero E]
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hEpos x h
      · exact hApos a₀ (by rw [hA_split]; exact List.mem_cons_self ..) x h
    | succ m =>
      rw [hXof_get_succ E m hn]
      intro x hx
      exact hApos (A.get ⟨m+1, by rw [hA_len]; omega⟩) (List.get_mem _ _) x hx
  -- the complement
  set comp : Finset (Fin l.length) := Finset.univ \ (G₁ ∪ G₂) with hcomp
  set L₀ : List (Fin l.length) := comp.sort (· ≤ ·) with hL₀
  set halfL : List ℝ := L₀.map (fun i => l.get i / 2) with hhalfL
  set outerHalves : List ℝ := List.flatMap (fun i => [l.get i / 2, l.get i / 2]) L₀ with houter
  have hdisj_comp : Disjoint (G₁ ∪ G₂) comp := by
    rw [Finset.disjoint_left]
    intro a ha hab
    exact (Finset.mem_sdiff.mp hab).2 ha
  have hunion_comp : (G₁ ∪ G₂) ∪ comp = Finset.univ := by
    rw [hcomp]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hpermfin : List.Perm (List.finRange l.length) (l1 ++ l2 ++ L₀) := by
    rw [← Multiset.coe_eq_coe]
    have h1 : ((l1 ++ l2 ++ L₀ : List (Fin l.length)) : Multiset (Fin l.length))
        = (G₁.val : Multiset (Fin l.length)) + G₂.val + comp.val := by
      rw [← Multiset.coe_add (l1 ++ l2) L₀, ← Multiset.coe_add l1 l2,
        hl1, hl2, hL₀, Finset.sort_eq, Finset.sort_eq, Finset.sort_eq]
    have h2 : ((G₁.val : Multiset (Fin l.length)) + G₂.val + comp.val)
        = (Finset.univ : Finset (Fin l.length)).val := by
      have hval : ((G₁.val : Multiset (Fin l.length)) + G₂.val) = (G₁ ∪ G₂).val := by
        rw [Finset.union_val,
          Multiset.add_eq_union_iff_disjoint.mpr (Finset.disjoint_val.mpr hdisj)]
      rw [hval, Multiset.add_eq_union_iff_disjoint.mpr
        (Finset.disjoint_val.mpr hdisj_comp), ← Finset.union_val, hunion_comp]
    calc (↑(List.finRange l.length) : Multiset (Fin l.length))
        = (Finset.univ : Finset (Fin l.length)).val := by
          rw [← Fin.sort_univ (l.length), Finset.sort_eq]
      _ = (G₁.val : Multiset (Fin l.length)) + G₂.val + comp.val := h2.symm
      _ = ↑(l1 ++ l2 ++ L₀) := h1.symm
  have hL₀_len : L₀.length = l.length - (G₁.card + G₂.card) := by
    rw [hL₀, Finset.length_sort, hcomp, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_union_of_disjoint hdisj]
    simp
  have houter_len : outerHalves.length = 2 * L₀.length := by
    rw [houter]
    induction L₀ with
    | nil => simp
    | cons a t ih => simp [ih]; ring
  -- the block functions
  let blocksE : List ℝ → Fin l.length → List ℝ :=
    fun E => mkBlocks l G₁ G₂ (Xof E) B (hXof_len E) hB_len
  have hmap1 : ∀ E : List ℝ, l1.map (blocksE E) = Xof E := by
    intro E
    rw [hl1]
    exact map_mkBlocks_left l G₁ G₂ (Xof E) B (hXof_len E) hB_len
  have hmap2 : ∀ E : List ℝ, l2.map (blocksE E) = B := by
    intro E
    rw [hl2]
    exact map_mkBlocks_right l G₁ G₂ (Xof E) B (hXof_len E) hB_len hdisj
  have hblocks_outer : ∀ E : List ℝ, List.flatMap (blocksE E) L₀ = outerHalves := by
    intro E
    rw [houter]
    apply List.flatMap_congr
    intro i hi
    have hi' : i ∈ comp := by rwa [hL₀, Finset.mem_sort] at hi
    have hni : i ∉ G₁ ∪ G₂ := (Finset.mem_sdiff.mp hi').2
    have h1 : i ∉ G₁ := fun h => hni (Finset.mem_union_left _ h)
    have h2 : i ∉ G₂ := fun h => hni (Finset.mem_union_right _ h)
    change mkBlocks l G₁ G₂ (Xof E) B (hXof_len E) hB_len i
      = [l.get i / 2, l.get i / 2]
    simp only [mkBlocks]
    rw [dif_neg h1, dif_neg h2]
  -- the flattens
  have hflat_perm : ∀ E : List ℝ,
      List.Perm (List.ofFn (blocksE E)).flatten
        (List.flatMap (blocksE E) (l1 ++ l2 ++ L₀)) := by
    intro E
    have hfin : List.ofFn (blocksE E) = List.map (blocksE E) (List.finRange l.length) :=
      List.ofFn_eq_map
    rw [hfin]
    exact List.Perm.flatMap hpermfin (fun a ha => List.Perm.refl _)
  have hflat_eq : ∀ E : List ℝ, List.flatMap (blocksE E) (l1 ++ l2 ++ L₀)
      = (List.flatMap (blocksE E) l1 ++ List.flatMap (blocksE E) l2)
          ++ List.flatMap (blocksE E) L₀ := by
    intro E
    rw [List.flatMap_append, List.flatMap_append, List.append_assoc]
  have hflat_l1 : ∀ E : List ℝ, List.flatMap (blocksE E) l1 = (Xof E).flatten := by
    intro E
    rw [show List.flatMap (blocksE E) l1 = (l1.map (blocksE E)).flatten from rfl, hmap1 E]
  have hflat_l2 : ∀ E : List ℝ, List.flatMap (blocksE E) l2 = B.flatten := by
    intro E
    rw [show List.flatMap (blocksE E) l2 = (l2.map (blocksE E)).flatten from rfl, hmap2 E]
  have hperm_base : ∀ E : List ℝ,
      List.Perm (List.ofFn (blocksE E)).flatten (E ++ A.flatten ++ B.flatten ++ outerHalves) := by
    intro E
    refine (hflat_perm E).trans ?_
    rw [hflat_eq E, hflat_l1 E, hflat_l2 E, hblocks_outer E, hXof_flatten E]
  have hflatten_len : ∀ E : List ℝ, (List.ofFn (blocksE E)).flatten.length
      = E.length + A.flatten.length + B.flatten.length + outerHalves.length := by
    intro E
    rw [(hperm_base E).length_eq]
    simp only [List.length_append, ← List.length_flatten]
  -- per-piece sums and positivity, for a general leftover list `E`
  have hsum_blocks_gen : ∀ E : List ℝ, E.sum = r → ∀ i : Fin l.length,
      (blocksE E i).sum = l.get i := by
    intro E hE i
    by_cases h1 : i ∈ G₁
    · have hi1 : i ∈ l1 := by rw [hl1, Finset.mem_sort]; exact h1
      have hidx_lt : l1.idxOf i < l1.length := List.idxOf_lt_length_iff.mpr hi1
      have hidx_card : l1.idxOf i < G₁.card := by rw [hl1card] at hidx_lt; exact hidx_lt
      have hblk : blocksE E i
          = (Xof E).get (Fin.cast (hXof_len E).symm ⟨l1.idxOf i, hidx_card⟩) := by
        have h2 : blocksE E (l1.get ⟨l1.idxOf i, hidx_lt⟩)
            = (Xof E).get (Fin.cast (hXof_len E).symm ⟨l1.idxOf i, hidx_card⟩) := by
          change mkBlocks l G₁ G₂ (Xof E) B (hXof_len E) hB_len
            (l1.get ⟨l1.idxOf i, hidx_lt⟩) = _
          rw [mkBlocks_apply_left]
          rfl
        rwa [List.idxOf_get hidx_lt] at h2
      rw [hblk, hXof_get_sum E hE ⟨l1.idxOf i, hidx_card⟩]
      rw [show l1.get ⟨l1.idxOf i, by rw [hl1card]; exact hidx_card⟩ = i from
        List.idxOf_get hidx_lt]
    · by_cases h2 : i ∈ G₂
      · have hi2 : i ∈ l2 := by rw [hl2, Finset.mem_sort]; exact h2
        have hidx_lt : l2.idxOf i < l2.length := List.idxOf_lt_length_iff.mpr hi2
        have hidx_card : l2.idxOf i < G₂.card := by rw [hl2card] at hidx_lt; exact hidx_lt
        have hblk : blocksE E i
            = B.get (Fin.cast (hB_len).symm ⟨l2.idxOf i, hidx_card⟩) := by
          have h2 : blocksE E (l2.get ⟨l2.idxOf i, hidx_lt⟩)
              = B.get (Fin.cast (hB_len).symm ⟨l2.idxOf i, hidx_card⟩) := by
            change mkBlocks l G₁ G₂ (Xof E) B (hXof_len E) hB_len
              (l2.get ⟨l2.idxOf i, hidx_lt⟩) = _
            rw [mkBlocks_apply_right (hdisj := hdisj)]
            rfl
          rwa [List.idxOf_get hidx_lt] at h2
        rw [hblk]
        have hBs : (B.get (Fin.cast hB_len.symm ⟨l2.idxOf i, hidx_card⟩)).sum
            = b.get ⟨l2.idxOf i, by rw [hb_len]; exact hidx_card⟩ := by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          exact getElem_eq_of_map_sum B b hB (l2.idxOf i)
            (by rw [hB_len]; exact hidx_card) (by rw [hb_len]; exact hidx_card)
        rw [hBs]
        have hbg : b.get ⟨l2.idxOf i, by rw [hb_len]; exact hidx_card⟩
            = l.get (l2.get ⟨l2.idxOf i, by rw [hl2card]; exact hidx_card⟩) := by
          have hq : b[l2.idxOf i]? = (l2[l2.idxOf i]?).map l.get := by
            rw [hb, List.getElem?_map]
          rw [List.getElem?_eq_getElem (by rw [hb_len]; exact hidx_card)] at hq
          rw [List.getElem?_eq_getElem hidx_lt] at hq
          have h1' : b[l2.idxOf i]'(by rw [hb_len]; exact hidx_card)
              = l.get (l2[l2.idxOf i]'hidx_lt) := Option.some.inj hq
          rw [List.get_eq_getElem, List.get_eq_getElem]
          exact h1'
        rw [hbg]
        rw [show l2.get ⟨l2.idxOf i, by rw [hl2card]; exact hidx_card⟩ = i from
          List.idxOf_get hidx_lt]
      · have hblk : blocksE E i = [l.get i / 2, l.get i / 2] := by
          change mkBlocks l G₁ G₂ (Xof E) B (hXof_len E) hB_len i = _
          simp only [mkBlocks]
          rw [dif_neg h1, dif_neg h2]
        rw [hblk]
        simp only [List.sum_cons, List.sum_nil, add_zero]
        ring
  have hpos_blocks_gen : ∀ (E : List ℝ), (∀ x ∈ E, 0 < x) → ∀ i : Fin l.length,
      ∀ x ∈ blocksE E i, 0 < x := by
    intro E hEpos i
    by_cases h1 : i ∈ G₁
    · have hi1 : i ∈ l1 := by rw [hl1, Finset.mem_sort]; exact h1
      have hidx_lt : l1.idxOf i < l1.length := List.idxOf_lt_length_iff.mpr hi1
      have hidx_card : l1.idxOf i < G₁.card := by rw [hl1card] at hidx_lt; exact hidx_lt
      have hblk : blocksE E i
          = (Xof E).get (Fin.cast (hXof_len E).symm ⟨l1.idxOf i, hidx_card⟩) := by
        have h2 : blocksE E (l1.get ⟨l1.idxOf i, hidx_lt⟩)
            = (Xof E).get (Fin.cast (hXof_len E).symm ⟨l1.idxOf i, hidx_card⟩) := by
          change mkBlocks l G₁ G₂ (Xof E) B (hXof_len E) hB_len
            (l1.get ⟨l1.idxOf i, hidx_lt⟩) = _
          rw [mkBlocks_apply_left]
          rfl
        rwa [List.idxOf_get hidx_lt] at h2
      rw [hblk]
      exact hXof_pos E hEpos ⟨l1.idxOf i, hidx_card⟩
    · by_cases h2 : i ∈ G₂
      · have hi2 : i ∈ l2 := by rw [hl2, Finset.mem_sort]; exact h2
        have hidx_lt : l2.idxOf i < l2.length := List.idxOf_lt_length_iff.mpr hi2
        have hidx_card : l2.idxOf i < G₂.card := by rw [hl2card] at hidx_lt; exact hidx_lt
        have hblk : blocksE E i
            = B.get (Fin.cast (hB_len).symm ⟨l2.idxOf i, hidx_card⟩) := by
          have h2 : blocksE E (l2.get ⟨l2.idxOf i, hidx_lt⟩)
              = B.get (Fin.cast (hB_len).symm ⟨l2.idxOf i, hidx_card⟩) := by
            change mkBlocks l G₁ G₂ (Xof E) B (hXof_len E) hB_len
              (l2.get ⟨l2.idxOf i, hidx_lt⟩) = _
            rw [mkBlocks_apply_right (hdisj := hdisj)]
            rfl
          rwa [List.idxOf_get hidx_lt] at h2
        rw [hblk]
        exact hBpos _ (List.get_mem _ _)
      · have hblk : blocksE E i = [l.get i / 2, l.get i / 2] := by
          change mkBlocks l G₁ G₂ (Xof E) B (hXof_len E) hB_len i = _
          simp only [mkBlocks]
          rw [dif_neg h1, dif_neg h2]
        rw [hblk]
        intro x hx
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact half_pos (hq i)
        · exact half_pos (hq i)
  -- card estimates
  have hAbound' : A.flatten.length ≤ G₁.card + G₂.card - 1 := by
    rw [ha_len, hb_len] at hAbound
    exact hAbound
  have hcardG : G₁.card + G₂.card ≤ l.length := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc (G₁ ∪ G₂).card ≤ (Finset.univ : Finset (Fin l.length)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = l.length := by simp
  have hcard1 : (List.ofFn (blocksE leftover)).flatten.length ≤ 2 * l.length - 1 := by
    rw [hflatten_len]
    have h1 : leftover.length ≤ 1 := hleftover_len
    have h2 : A.flatten.length ≤ G₁.card + G₂.card - 1 := hAbound'
    have h3 : B.flatten.length = A.flatten.length := hABperm.length_eq.symm
    have h4 : 1 ≤ G₁.card + G₂.card := by omega
    have h5 : L₀.length = l.length - (G₁.card + G₂.card) := hL₀_len
    have h6 : outerHalves.length = 2 * L₀.length := houter_len
    have h7 : G₁.card + G₂.card ≤ l.length := hcardG
    omega
  have hcard2 : (List.ofFn (blocksE hpair)).flatten.length ≤ 2 * l.length := by
    rw [hflatten_len]
    have h1 : hpair.length = 2 := hpair_len
    have h2 : A.flatten.length ≤ G₁.card + G₂.card - 1 := hAbound'
    have h3 : B.flatten.length = A.flatten.length := hABperm.length_eq.symm
    have h4 : 1 ≤ G₁.card + G₂.card := by omega
    have h5 : L₀.length = l.length - (G₁.card + G₂.card) := hL₀_len
    have h6 : outerHalves.length = 2 * L₀.length := houter_len
    have h7 : G₁.card + G₂.card ≤ l.length := hcardG
    omega
    -- first application of `refine_blocks`
  obtain ⟨B1, hB1sub, hB1disj, hB1card, hB1perm⟩ :=
    refine_blocks S hS (blocksE leftover)
      (fun i => hsum_blocks_gen leftover hleftover_sum i)
      (fun i => hpos_blocks_gen leftover hleftover_pos i)
  have hB1card_le : B1.card ≤ S.card := by
    rw [hB1card]
    have h1 : (List.ofFn (blocksE leftover)).flatten.length ≤ 2 * l.length - 1 := hcard1
    have h2 : l.length = S.card + 1 := hl_len
    have h3 : (pieceLengths S).length = l.length := rfl
    omega
  -- the multiset computation for the first clause
  have hmult1 : (↑(leftover ++ A.flatten ++ B.flatten ++ outerHalves) : Multiset ℝ)
      = ↑(List.flatMap (fun x => [x, x]) (halfL ++ A.flatten) ++ leftover) := by
    have hB_eq : (↑B.flatten : Multiset ℝ) = ↑A.flatten :=
      Multiset.coe_eq_coe.mpr hABperm.symm
    have hhalf_eq : (↑(List.flatMap (fun x => [x, x]) halfL) : Multiset ℝ) = ↑outerHalves := by
      rw [Multiset.coe_eq_coe, hhalfL, houter, List.flatMap_map]
    have hA_eq : (↑(List.flatMap (fun x => [x, x]) A.flatten) : Multiset ℝ)
        = ↑A.flatten + ↑A.flatten := by
      rw [Multiset.coe_eq_coe.mpr (flatMap_pairs_perm A.flatten), ← Multiset.coe_add]
    rw [List.flatMap_append]
    simp only [← Multiset.coe_add]
    rw [hhalf_eq, hA_eq, hB_eq]
    ac_rfl
  have hperm1 : List.Perm (List.ofFn (blocksE leftover)).flatten
      (List.flatMap (fun x => [x, x]) (halfL ++ A.flatten) ++ leftover) :=
    (hperm_base leftover).trans (Multiset.coe_eq_coe.mp hmult1)
  refine ⟨B1, hB1sub, hB1disj, hB1card_le, ?_, ?_⟩
  · refine ⟨halfL ++ A.flatten, ?_⟩
    exact hB1perm.trans hperm1
  · -- the second clause
    intro hrne
    have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hrne)
    have hpair_pos : ∀ x ∈ hpair, 0 < x := by
      rw [hhpair]
      intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> linarith
    obtain ⟨B2, hB2sub, hB2disj, hB2card, hB2perm⟩ :=
      refine_blocks S hS (blocksE hpair)
        (fun i => hsum_blocks_gen hpair hpair_sum i)
        (fun i => hpos_blocks_gen hpair hpair_pos i)
    have hB2card_le : B2.card ≤ S.card + 1 := by
      rw [hB2card]
      have h1 : (List.ofFn (blocksE hpair)).flatten.length ≤ 2 * l.length := hcard2
      have h2 : l.length = S.card + 1 := hl_len
      have h3 : (pieceLengths S).length = l.length := rfl
      omega
    have hpair_eq : (↑(List.flatMap (fun x => [x, x]) [r / 2]) : Multiset ℝ) = ↑hpair := by
      rw [Multiset.coe_eq_coe, hhpair]
      exact List.Perm.refl _
    have hmult2 : (↑(hpair ++ A.flatten ++ B.flatten ++ outerHalves) : Multiset ℝ)
        = ↑(List.flatMap (fun x => [x, x]) (halfL ++ A.flatten ++ [r / 2])) := by
      have hB_eq : (↑B.flatten : Multiset ℝ) = ↑A.flatten :=
        Multiset.coe_eq_coe.mpr hABperm.symm
      have hhalf_eq : (↑(List.flatMap (fun x => [x, x]) halfL) : Multiset ℝ) = ↑outerHalves := by
        rw [Multiset.coe_eq_coe, hhalfL, houter, List.flatMap_map]
      have hA_eq : (↑(List.flatMap (fun x => [x, x]) A.flatten) : Multiset ℝ)
          = ↑A.flatten + ↑A.flatten := by
        rw [Multiset.coe_eq_coe.mpr (flatMap_pairs_perm A.flatten), ← Multiset.coe_add]
      rw [List.flatMap_append, List.flatMap_append]
      simp only [← Multiset.coe_add]
      rw [hhalf_eq, hA_eq, hB_eq, hpair_eq]
      ac_rfl
    have hperm2 : List.Perm (List.ofFn (blocksE hpair)).flatten
        (List.flatMap (fun x => [x, x]) (halfL ++ A.flatten ++ [r / 2])) :=
      (hperm_base hpair).trans (Multiset.coe_eq_coe.mp hmult2)
    refine ⟨B2, hB2sub, hB2disj, hB2card_le, ?_⟩
    refine ⟨halfL ++ A.flatten ++ [r / 2], ?_⟩
    exact hB2perm.trans hperm2
