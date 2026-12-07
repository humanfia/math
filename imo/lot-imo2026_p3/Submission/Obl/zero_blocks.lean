import Mathlib
import ChallengeDeps
import Submission.Obl.two_row_matching
set_option linter.unusedVariables false

/-!
# `Submission.zero_blocks`

Zero-gap block decomposition: if two disjoint nonempty families `G₁`, `G₂` of
pieces of `S` have equal total length, then the pieces of `S` can be decomposed
into positive-length blocks (one list of positive reals per piece, summing to the
piece) such that the flattened block list is a permutation of equal pairs and has
at most `2m - 2` entries, where `m = (pieceLengths S).length`.

The construction: the entries of `G₁` and `G₂` are matched against one another by
the two-row matching lemma (`Submission.two_row_matching`), every piece outside
`G₁ ∪ G₂` is halved, and the blocks of all pieces are concatenated.  The
flattened list is a multiset union of `A.flatten`, `B.flatten` (a permutation of
`A.flatten`) and two copies of every half, hence two copies of one list; the
entry count is `2N + 2(m - |G₁| - |G₂|)` with `N ≤ |G₁| + |G₂| - 1`.
-/

namespace Submission.Obl.zero_blocks

/-- Mapping a function that picks the `idxOf`-th entry of `M` over a nodup list
gives `M`. -/
lemma map_eq_of_forall_getElem {α β : Type*} [DecidableEq α]
    {l : List α} (hl : l.Nodup) {M : List β} (hM : M.length = l.length)
    {g : α → β}
    (hg : ∀ x (hx : x ∈ l), g x = M[l.idxOf x]'(hM ▸ List.idxOf_lt_length_of_mem hx)) :
    l.map g = M := by
  apply List.ext_getElem
  · simp [hM]
  · intro n h1 h2
    have h1' : n < l.length := by rwa [List.length_map] at h1
    rw [List.getElem_map]
    rw [hg _ (List.getElem_mem h1')]
    have hidx : l.idxOf l[n] = n := hl.idxOf_getElem n h1'
    simp only [hidx]

/-- `p.flatMap (fun x => [x, x])` is a permutation of `p ++ p`. -/
lemma flatMap_pairs_perm {α : Type*} (p : List α) :
    List.Perm (p.flatMap (fun x => [x, x])) (p ++ p) := by
  induction p with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons]
    have h1 : List.Perm ([a, a] ++ t.flatMap (fun x => [x, x])) ([a, a] ++ (t ++ t)) :=
      List.Perm.append_left [a, a] ih
    have h2 : List.Perm ([a] ++ (t ++ t)) (t ++ ([a] ++ t)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right t
    have h3 : List.Perm (a :: ([a] ++ (t ++ t))) (a :: (t ++ ([a] ++ t))) :=
      List.Perm.cons a h2
    have h4 : List.Perm ([a, a] ++ (t ++ t)) ((a :: t) ++ (a :: t)) := h3
    exact h1.trans h4

/-- Sum of `s.sort` mapped through `f` is the `Finset` sum. -/
lemma sort_map_sum {α : Type*} [LinearOrder α] (s : Finset α) (f : α → ℝ) :
    ((s.sort (· ≤ ·)).map f).sum = s.sum f := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq s (· ≤ ·)]
  rw [Multiset.map_coe, Multiset.sum_coe]

/-- If two mapped lists are equal, their entries agree pointwise. -/
lemma getElem_map_eq {α β γ : Type*} {l₁ : List α} {l₂ : List β} {f₁ : α → γ} {f₂ : β → γ}
    (h : l₁.map f₁ = l₂.map f₂) (hlen : l₁.length = l₂.length) :
    ∀ (k : ℕ) (hk : k < l₁.length), f₁ (l₁[k]'hk) = f₂ (l₂[k]'(hlen ▸ hk)) := by
  intro k hk
  have hk2 : k < l₂.length := hlen ▸ hk
  have hc : (l₁.map f₁)[k]? = (l₂.map f₂)[k]? := congrArg (fun L => L[k]?) h
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hk2] at hc
  simp only [Option.map_some] at hc
  exact Option.some.inj hc

/-- **Zero-gap block decomposition**, abstract form: for a list `q` of positive
piece lengths indexed by `Fin m` and two disjoint nonempty families `G₁`, `G₂`
of indices with equal total length, there is a block decomposition of the pieces
whose flattened block list is a permutation of equal pairs with at most `2m - 2`
entries. -/
lemma exists_blocks_aux (m : ℕ) (q : Fin m → ℝ) (G₁ G₂ : Finset (Fin m))
    (hqpos : ∀ i, 0 < q i) (hdisj : Disjoint G₁ G₂)
    (hG₁ : G₁.Nonempty) (hG₂ : G₂.Nonempty)
    (hsum : G₁.sum q = G₂.sum q) :
    ∃ blocks : Fin m → List ℝ,
      (∀ i, (blocks i).sum = q i) ∧
      (∀ i, ∀ x ∈ blocks i, 0 < x) ∧
      (∃ p : List ℝ, List.Perm (List.ofFn blocks).flatten (p.flatMap (fun x => [x, x]))) ∧
      (List.ofFn blocks).flatten.length ≤ 2 * m - 2 := by
  -- The three index families: `G₁`, `G₂` and the complement of their union.
  let l1 : List (Fin m) := G₁.sort (· ≤ ·)
  let l2 : List (Fin m) := G₂.sort (· ≤ ·)
  let l3 : List (Fin m) := ((Finset.univ : Finset (Fin m)) \ (G₁ ∪ G₂)).sort (· ≤ ·)
  have hmem1 : ∀ x : Fin m, x ∈ l1 ↔ x ∈ G₁ := by
    intro x
    simp only [l1]
    exact Finset.mem_sort (· ≤ ·)
  have hmem2 : ∀ x : Fin m, x ∈ l2 ↔ x ∈ G₂ := by
    intro x
    simp only [l2]
    exact Finset.mem_sort (· ≤ ·)
  have hmem3 : ∀ x : Fin m, x ∈ l3 ↔ x ∈ (Finset.univ : Finset (Fin m)) \ (G₁ ∪ G₂) := by
    intro x
    simp only [l3]
    exact Finset.mem_sort (· ≤ ·)
  have hnd1 : l1.Nodup := by
    simp only [l1]; exact Finset.sort_nodup G₁ (· ≤ ·)
  have hnd2 : l2.Nodup := by
    simp only [l2]; exact Finset.sort_nodup G₂ (· ≤ ·)
  have hnd3 : l3.Nodup := by
    simp only [l3]; exact Finset.sort_nodup _ (· ≤ ·)
  have hlen1 : l1.length = G₁.card := by
    simp only [l1]; exact Finset.length_sort (s := G₁) (r := (· ≤ ·))
  have hlen2 : l2.length = G₂.card := by
    simp only [l2]; exact Finset.length_sort (s := G₂) (r := (· ≤ ·))
  have hdisj12 : ∀ x, x ∈ l1 → x ∉ l2 := by
    intro x hx1 hx2
    exact (Finset.disjoint_left.mp hdisj) ((hmem1 x).mp hx1) ((hmem2 x).mp hx2)
  have hdisj13 : ∀ x, x ∈ l1 → x ∉ l3 := by
    intro x hx1 hx3
    have h3 := (hmem3 x).mp hx3
    exact (Finset.mem_sdiff.mp h3).2 (Finset.mem_union.mpr (Or.inl ((hmem1 x).mp hx1)))
  have hdisj23 : ∀ x, x ∈ l2 → x ∉ l3 := by
    intro x hx2 hx3
    have h3 := (hmem3 x).mp hx3
    exact (Finset.mem_sdiff.mp h3).2 (Finset.mem_union.mpr (Or.inr ((hmem2 x).mp hx2)))
  -- The two lists of family lengths.
  let a : List ℝ := l1.map q
  let b : List ℝ := l2.map q
  have ha_pos : ∀ x ∈ a, 0 < x := by
    intro x hx
    simp only [a, List.mem_map] at hx
    obtain ⟨i, -, hix⟩ := hx
    rw [← hix]
    exact hqpos i
  have hb_pos : ∀ x ∈ b, 0 < x := by
    intro x hx
    simp only [b, List.mem_map] at hx
    obtain ⟨i, -, hix⟩ := hx
    rw [← hix]
    exact hqpos i
  have hsum_ab : a.sum = b.sum := by
    simp only [a, b]
    rw [sort_map_sum, sort_map_sum]
    exact hsum
  -- Two-row matching of the two families.
  obtain ⟨A, B, hA_map, hB_map, hlenAB, hpermAB, hposA, hposB⟩ :=
    Submission.two_row_matching a b ha_pos hb_pos hsum_ab
  have hA_len : A.length = l1.length := by
    have h := congrArg List.length hA_map
    simpa [a] using h
  have hB_len : B.length = l2.length := by
    have h := congrArg List.length hB_map
    simpa [b] using h
  -- The block decomposition.
  let blocks : Fin m → List ℝ := fun i =>
    if h1 : i ∈ l1 then A[l1.idxOf i]'(by rw [hA_len]; exact List.idxOf_lt_length_of_mem h1)
    else if h2 : i ∈ l2 then B[l2.idxOf i]'(by rw [hB_len]; exact List.idxOf_lt_length_of_mem h2)
    else [q i / 2, q i / 2]
  -- Each block sums to the piece.
  have hA_sum_get : ∀ (k : ℕ) (hk : k < A.length),
      (A[k]'hk).sum = q (l1[k]'(by rw [← hA_len]; exact hk)) := by
    intro k hk
    exact getElem_map_eq (l₁ := A) (l₂ := l1) (f₁ := List.sum) (f₂ := q) hA_map hA_len k hk
  have hB_sum_get : ∀ (k : ℕ) (hk : k < B.length),
      (B[k]'hk).sum = q (l2[k]'(by rw [← hB_len]; exact hk)) := by
    intro k hk
    exact getElem_map_eq (l₁ := B) (l₂ := l2) (f₁ := List.sum) (f₂ := q) hB_map hB_len k hk
  have hblocks_sum : ∀ i, (blocks i).sum = q i := by
    intro i
    by_cases h1 : i ∈ l1
    · have hidx : l1.idxOf i < l1.length := List.idxOf_lt_length_of_mem h1
      simp only [blocks, dif_pos h1]
      exact (hA_sum_get (l1.idxOf i) (by rw [hA_len]; exact hidx)).trans
        (congrArg q (List.getElem_idxOf hidx))
    · by_cases h2 : i ∈ l2
      · have hidx : l2.idxOf i < l2.length := List.idxOf_lt_length_of_mem h2
        simp only [blocks, dif_neg h1, dif_pos h2]
        exact (hB_sum_get (l2.idxOf i) (by rw [hB_len]; exact hidx)).trans
          (congrArg q (List.getElem_idxOf hidx))
      · simp only [blocks, dif_neg h1, dif_neg h2]
        simp only [List.sum_cons, List.sum_nil]
        ring
  -- Each block has positive entries.
  have hblocks_pos : ∀ i, ∀ x ∈ blocks i, 0 < x := by
    intro i
    by_cases h1 : i ∈ l1
    · simp only [blocks, dif_pos h1]
      intro x hx
      exact hposA _ (List.getElem_mem _) x hx
    · by_cases h2 : i ∈ l2
      · simp only [blocks, dif_neg h1, dif_pos h2]
        intro x hx
        exact hposB _ (List.getElem_mem _) x hx
      · simp only [blocks, dif_neg h1, dif_neg h2]
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have hqi := hqpos i
        rcases hx with rfl | rfl <;> linarith
  -- The blocks of the three index families.
  have hmap1 : l1.map blocks = A := by
    apply map_eq_of_forall_getElem hnd1 hA_len
    intro x hx
    simp only [blocks, dif_pos hx]
  have hmap2 : l2.map blocks = B := by
    apply map_eq_of_forall_getElem hnd2 hB_len
    intro x hx
    simp only [blocks, dif_neg (fun h => hdisj12 x h hx), dif_pos hx]
  have hmap3 : l3.map blocks = l3.map (fun x => [q x / 2, q x / 2]) := by
    apply List.map_congr_left
    intro x hx
    have hx1 : x ∉ l1 := fun h => hdisj13 x h hx
    have hx2 : x ∉ l2 := fun h => hdisj23 x h hx
    simp only [blocks, dif_neg hx1, dif_neg hx2]
  -- `(l1 ++ l2 ++ l3)` is a permutation of `finRange m`.
  have hcount1 : ∀ x : Fin m, List.count x l1 = if x ∈ G₁ then 1 else 0 := by
    intro x
    rw [List.Nodup.count hnd1]
    by_cases hx : x ∈ G₁
    · have hxl : x ∈ l1 := (hmem1 x).mpr hx
      simp [hxl, hx]
    · have hxl : x ∉ l1 := fun h => hx ((hmem1 x).mp h)
      simp [hxl, hx]
  have hcount2 : ∀ x : Fin m, List.count x l2 = if x ∈ G₂ then 1 else 0 := by
    intro x
    rw [List.Nodup.count hnd2]
    by_cases hx : x ∈ G₂
    · have hxl : x ∈ l2 := (hmem2 x).mpr hx
      simp [hxl, hx]
    · have hxl : x ∉ l2 := fun h => hx ((hmem2 x).mp h)
      simp [hxl, hx]
  have hcount3 : ∀ x : Fin m,
      List.count x l3 = if x ∈ (Finset.univ : Finset (Fin m)) \ (G₁ ∪ G₂) then 1 else 0 := by
    intro x
    rw [List.Nodup.count hnd3]
    by_cases hx : x ∈ (Finset.univ : Finset (Fin m)) \ (G₁ ∪ G₂)
    · have hxl : x ∈ l3 := (hmem3 x).mpr hx
      simp [hxl, hx]
    · have hxl : x ∉ l3 := fun h => hx ((hmem3 x).mp h)
      simp [hxl, hx]
  have hσ_perm : List.Perm (l1 ++ l2 ++ l3) (List.finRange m) := by
    rw [List.perm_iff_count]
    intro x
    rw [List.count_append, List.count_append, hcount1 x, hcount2 x, hcount3 x,
      List.count_finRange]
    by_cases hx1 : x ∈ G₁
    · have hx2 : x ∉ G₂ := fun h => (Finset.disjoint_left.mp hdisj) hx1 h
      simp [hx1, hx2, Finset.mem_sdiff, Finset.mem_union]
    · by_cases hx2 : x ∈ G₂
      · simp [hx1, hx2, Finset.mem_sdiff, Finset.mem_union]
      · have hx3 : x ∈ (Finset.univ : Finset (Fin m)) \ (G₁ ∪ G₂) := by
          simp [Finset.mem_sdiff, Finset.mem_union, hx1, hx2]
        simp [hx1, hx2, hx3]
  have hσ_len : l1.length + l2.length + l3.length = m := by
    have h := hσ_perm.length_eq
    have h' : l1.length + (l2.length + l3.length) = m := by
      simpa [List.length_append, List.length_finRange] using h
    omega
  -- The flattened block list is the concatenation of the three pieces.
  set H : List ℝ := l3.flatMap (fun x => [q x / 2, q x / 2]) with hH
  set h : List ℝ := l3.map (fun x => q x / 2) with hh
  have hmapσ : (l1 ++ l2 ++ l3).map blocks = A ++ B ++ l3.map (fun x => [q x / 2, q x / 2]) := by
    rw [List.map_append, List.map_append, hmap1, hmap2, hmap3]
  have hflatt : List.Perm (List.ofFn blocks).flatten (A.flatten ++ B.flatten ++ H) := by
    have h1 : List.Perm (List.ofFn blocks).flatten ((l1 ++ l2 ++ l3).map blocks).flatten := by
      rw [List.ofFn_eq_map]
      exact (List.Perm.map blocks hσ_perm.symm).flatten
    have h2 : (A ++ B ++ l3.map (fun x => [q x / 2, q x / 2])).flatten
        = A.flatten ++ B.flatten ++ H := by
      rw [List.flatten_append, List.flatten_append, ← List.flatMap_def, ← hH]
    rw [hmapσ, h2] at h1
    exact h1
  -- The halved list is the doubled list of halves.
  have hH_eq : H = h.flatMap (fun y => [y, y]) := by
    rw [hH, hh]
    exact (List.flatMap_map (fun x => q x / 2) (fun y => [y, y]) l3).symm
  have hH_perm : List.Perm H (h ++ h) := by
    rw [hH_eq]
    exact flatMap_pairs_perm h
  -- Multiset identity: the flattened blocks are two copies of one list.
  have hB_ms : (B.flatten : Multiset ℝ) = A.flatten :=
    (Multiset.coe_eq_coe.mpr hpermAB).symm
  have hH_ms : (H : Multiset ℝ) = (h : Multiset ℝ) + h := by
    rw [Multiset.coe_eq_coe.mpr hH_perm, Multiset.coe_add]
  have hms : ((A.flatten ++ B.flatten ++ H : List ℝ) : Multiset ℝ)
      = (((A.flatten ++ h) ++ (A.flatten ++ h) : List ℝ) : Multiset ℝ) := by
    simp only [← Multiset.coe_add]
    rw [hB_ms, hH_ms]
    ac_rfl
  have hms2 : ((A.flatten ++ B.flatten ++ H : List ℝ) : Multiset ℝ)
      = (((A.flatten ++ h).flatMap (fun y => [y, y])) : List ℝ) := by
    rw [hms]
    exact (Multiset.coe_eq_coe.mpr (flatMap_pairs_perm (A.flatten ++ h))).symm
  have hflatt' : List.Perm (List.ofFn blocks).flatten (A.flatten ++ B.flatten ++ H) := hflatt
  refine ⟨blocks, hblocks_sum, hblocks_pos, ⟨A.flatten ++ h, ?_⟩, ?_⟩
  · exact hflatt'.trans (Multiset.coe_eq_coe.mp hms2)
  · have hlen_eq : (List.ofFn blocks).flatten.length = (A.flatten ++ B.flatten ++ H).length :=
      hflatt'.length_eq
    rw [hlen_eq, List.length_append, List.length_append]
    have hBH : B.flatten.length = A.flatten.length := hpermAB.length_eq.symm
    have hH_len : H.length = 2 * l3.length := by
      have h1 : H.length = (h ++ h).length := hH_perm.length_eq
      rw [h1, List.length_append, hh, List.length_map]
      ring
    have hA_flat : A.flatten.length ≤ l1.length + l2.length - 1 := by
      have h := hlenAB
      simp only [a, b, List.length_map] at h
      exact h
    have h1pos : 0 < l1.length := by
      rw [hlen1]
      exact Finset.card_pos.mpr hG₁
    have h2pos : 0 < l2.length := by
      rw [hlen2]
      exact Finset.card_pos.mpr hG₂
    omega

end Submission.Obl.zero_blocks

theorem Submission.zero_blocks : ∀ (S : Finset ℝ), (↑S ⊆ Set.Ioo (0 : ℝ) 1) → ∀ (G₁ G₂ : Finset (Fin (LiuBangXiangYu.pieceLengths S).length)), (∀ i, 0 < (LiuBangXiangYu.pieceLengths S).get i) → Disjoint G₁ G₂ → G₁.Nonempty → G₂.Nonempty → (G₁.sum (fun i => (LiuBangXiangYu.pieceLengths S).get i) = G₂.sum (fun i => (LiuBangXiangYu.pieceLengths S).get i)) → ∃ blocks : Fin (LiuBangXiangYu.pieceLengths S).length → List ℝ, (∀ i, (blocks i).sum = (LiuBangXiangYu.pieceLengths S).get i) ∧ (∀ i, ∀ x ∈ blocks i, 0 < x) ∧ (∃ p : List ℝ, List.Perm (List.ofFn blocks).flatten (p.flatMap (fun x => [x, x]))) ∧ (List.ofFn blocks).flatten.length ≤ 2 * (LiuBangXiangYu.pieceLengths S).length - 2 := by
  intro S hS G₁ G₂ hpos hdisj hG1 hG2 hsum
  exact Submission.Obl.zero_blocks.exists_blocks_aux
    (LiuBangXiangYu.pieceLengths S).length (fun i => (LiuBangXiangYu.pieceLengths S).get i)
    G₁ G₂ hpos hdisj hG1 hG2 hsum
