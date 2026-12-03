import Mathlib

open Filter Topology Real Nat

private def partsOfCard (P : Finpartition (Finset.range 9)) (n : ℕ) : Finset (Finset ℕ) :=
  P.parts.filter fun t => t.card = n

private def elemsOfCard (P : Finpartition (Finset.range 9)) (n : ℕ) : Finset ℕ :=
  (partsOfCard P n).biUnion id

private def partSizes (P : Finpartition (Finset.range 9)) : Finset ℕ :=
  P.parts.image Finset.card

private lemma four_pos_sum_ge_ten {s : Finset ℕ}
    (hpos : ∀ n ∈ s, 0 < n) (hcard : 4 ≤ s.card) :
    10 ≤ ∑ n ∈ s, n := by
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hcard
  have hpos_t : ∀ n ∈ t, 0 < n := fun n hn => hpos n (hts hn)
  have hsum_t_le_s : (∑ n ∈ t, n) ≤ ∑ n ∈ s, n := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hts (by intro x _ _; exact Nat.zero_le x)
  let f := t.orderEmbOfFin htcard
  have hf0mem : f (0 : Fin 4) ∈ t := Finset.orderEmbOfFin_mem t htcard _
  have h0 : 1 ≤ f (0 : Fin 4) := hpos_t _ hf0mem
  have h01 : f (0 : Fin 4) < f (1 : Fin 4) := f.strictMono (by decide)
  have h12 : f (1 : Fin 4) < f (2 : Fin 4) := f.strictMono (by decide)
  have h23 : f (2 : Fin 4) < f (3 : Fin 4) := f.strictMono (by decide)
  have h1 : 2 ≤ f (1 : Fin 4) := by omega
  have h2 : 3 ≤ f (2 : Fin 4) := by omega
  have h3 : 4 ≤ f (3 : Fin 4) := by omega
  have hsum_t : 10 ≤ ∑ n ∈ t, n := by
    rw [← Finset.image_orderEmbOfFin_univ t htcard]
    rw [Finset.sum_image]
    · norm_num [Fin.sum_univ_four]
      change 10 ≤ f (0 : Fin 4) + f (1 : Fin 4) + f (2 : Fin 4) + f (3 : Fin 4)
      omega
    · intro a _ b _ hab
      exact f.injective hab
  exact hsum_t.trans hsum_t_le_s

private lemma support_card_le_three_counts
    (c : ℕ → ℕ)
    (hzero : c 0 = 0)
    (hsum : (∑ i ∈ Finset.range 10, i * c i) = 9) :
    ((Finset.range 10).filter fun i => c i ≠ 0).card ≤ 3 := by
  let S := (Finset.range 10).filter fun i => c i ≠ 0
  have hSsubset : S ⊆ Finset.range 10 := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  have hSpos : ∀ i ∈ S, 0 < i := by
    intro i hi
    have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hi0
    have : i = 0 := by omega
    exact hci (by simpa [this] using hzero)
  have hsumS_le_weighted : (∑ i ∈ S, i) ≤ ∑ i ∈ Finset.range 10, i * c i := by
    calc
      (∑ i ∈ S, i) ≤ ∑ i ∈ S, i * c i := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero hci)
      _ ≤ ∑ i ∈ Finset.range 10, i * c i := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hSsubset
          (by intro x _ _; exact Nat.zero_le _)
  by_contra hcard
  change ¬ S.card ≤ 3 at hcard
  have h4 : 4 ≤ S.card := by omega
  have hten : 10 ≤ ∑ i ∈ S, i := four_pos_sum_ge_ten hSpos h4
  omega

private lemma exists_large_weighted_count
    (c : ℕ → ℕ)
    (hsum : (∑ i ∈ Finset.range 10, i * c i) = 9) :
    ∃ i ∈ Finset.range 10, 3 < i * c i := by
  by_contra h
  push_neg at h
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num)
  have h7 := h 7 (by norm_num)
  have h8 := h 8 (by norm_num)
  have h9 := h 9 (by norm_num)
  norm_num [Finset.sum_range_succ] at hsum h1 h2 h3 h4 h5 h6 h7 h8 h9
  omega

private lemma part_card_mem_range_ten (P : Finpartition (Finset.range 9)) {t : Finset ℕ}
    (ht : t ∈ P.parts) : t.card ∈ Finset.range 10 := by
  have hsub : t ⊆ Finset.range 9 := P.subset ht
  have hcard : t.card ≤ (Finset.range 9).card := Finset.card_le_card hsub
  simp only [Finset.card_range] at hcard
  exact Finset.mem_range.mpr (by omega)

private lemma sum_card_parts_by_card (P : Finpartition (Finset.range 9)) :
    (∑ n ∈ Finset.range 10, n * (partsOfCard P n).card) = 9 := by
  have hsum : (∑ t ∈ P.parts, t.card) = 9 := by
    simpa [Finset.card_range] using P.sum_card_parts
  calc
    (∑ n ∈ Finset.range 10, n * (partsOfCard P n).card)
        = ∑ n ∈ Finset.range 10, ∑ t ∈ partsOfCard P n, t.card := by
            apply Finset.sum_congr rfl
            intro n _
            rw [Finset.sum_const_nat (s := partsOfCard P n) (m := n) (f := fun t => t.card)]
            · rw [Nat.mul_comm]
            · intro t ht
              exact (Finset.mem_filter.mp ht).2
    _ = ∑ t ∈ P.parts, t.card := by
            simp_rw [partsOfCard, Finset.sum_filter]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro t ht
            have htcard : t.card ∈ Finset.range 10 := part_card_mem_range_ten P ht
            show (∑ x ∈ Finset.range 10, (if t.card = x then t.card else 0)) = t.card
            simpa using
              (Finset.sum_eq_single_of_mem (s := Finset.range 10)
                (f := fun x => if t.card = x then t.card else 0) (a := t.card) htcard
                (by
                  intro b _ hne
                  have : t.card ≠ b := hne.symm
                  simp [this]))
    _ = 9 := hsum

private lemma elemsOfCard_card (P : Finpartition (Finset.range 9)) (n : ℕ) :
    (elemsOfCard P n).card = n * (partsOfCard P n).card := by
  have hdisj : ((partsOfCard P n : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint id := by
    exact P.disjoint.subset (by
      intro t ht
      exact (Finset.mem_filter.mp ht).1)
  rw [elemsOfCard, Finset.card_biUnion hdisj]
  change (∑ u ∈ partsOfCard P n, u.card) = n * (partsOfCard P n).card
  rw [Finset.sum_const_nat (s := partsOfCard P n) (m := n) (f := fun t => t.card)]
  · rw [Nat.mul_comm]
  · intro t ht
    exact (Finset.mem_filter.mp ht).2

private lemma elemsOfCard_subset (P : Finpartition (Finset.range 9)) (n : ℕ) :
    elemsOfCard P n ⊆ Finset.range 9 := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
  exact P.subset (Finset.mem_filter.mp ht).1 hxt

private lemma mem_elemsOfCard_part_card (P : Finpartition (Finset.range 9)) {n x : ℕ}
    (hx : x ∈ elemsOfCard P n) : (P.part x).card = n := by
  rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
  have htP : t ∈ P.parts := (Finset.mem_filter.mp ht).1
  have htcard : t.card = n := (Finset.mem_filter.mp ht).2
  have hpart : P.part x = t := P.part_eq_of_mem htP hxt
  rw [hpart, htcard]

private lemma partSizes_eq_support (P : Finpartition (Finset.range 9)) :
    partSizes P = (Finset.range 10).filter fun n => (partsOfCard P n).card ≠ 0 := by
  ext n
  constructor
  · intro hn
    rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
    have hnonempty : (partsOfCard P t.card).Nonempty := by
      refine ⟨t, ?_⟩
      simp [partsOfCard, ht]
    exact Finset.mem_filter.mpr ⟨part_card_mem_range_ten P ht, Finset.card_ne_zero.mpr hnonempty⟩
  · intro hn
    rcases Finset.mem_filter.mp hn with ⟨_, hcount⟩
    have hnonempty : (partsOfCard P n).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hcount)
    rcases hnonempty with ⟨t, ht⟩
    exact Finset.mem_image.mpr ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩

private lemma partsOfCard_zero_card (P : Finpartition (Finset.range 9)) :
    (partsOfCard P 0).card = 0 := by
  apply Finset.card_eq_zero.mpr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨htP, hcard⟩
  have hempty : t = ∅ := Finset.card_eq_zero.mp hcard
  subst t
  exact P.empty_notMem_parts htP

private lemma partSizes_card_le_three (P : Finpartition (Finset.range 9)) :
    (partSizes P).card ≤ 3 := by
  rw [partSizes_eq_support P]
  exact support_card_le_three_counts (fun n => (partsOfCard P n).card)
    (partsOfCard_zero_card P) (sum_card_parts_by_card P)

private lemma exists_large_elemsOfCard (P : Finpartition (Finset.range 9)) :
    ∃ n : ℕ, 3 < (elemsOfCard P n).card := by
  obtain ⟨n, _, hn⟩ := exists_large_weighted_count
    (fun n => (partsOfCard P n).card) (sum_card_parts_by_card P)
  exact ⟨n, by simpa [elemsOfCard_card P n] using hn⟩

private lemma chosen_part_card_eq_part_card (P : Finpartition (Finset.range 9))
    (k : Finset.range 9) :
    (Exists.choose (Finpartition.exists_mem P k.2)).card = (P.part (k : ℕ)).card := by
  have hchoose := Exists.choose_spec (Finpartition.exists_mem P k.2)
  have hpart : P.part (k : ℕ) = Exists.choose (Finpartition.exists_mem P k.2) :=
    P.part_eq_of_mem hchoose.1 hchoose.2
  rw [hpart]

private lemma Pi_eq_part_card
    (Pi : Finpartition (Finset.range 9) → (Finset.range 9) → ℕ)
    (Pi_def : ∀ partition k,
      Pi partition k = (Exists.choose (Finpartition.exists_mem partition k.2)).card)
    (P : Finpartition (Finset.range 9)) (k : Finset.range 9) :
    Pi P k = (P.part (k : ℕ)).card := by
  rw [Pi_def]
  exact chosen_part_card_eq_part_card P k

/--
For a partition $\pi$ of $\{1, 2, 3, 4, 5, 6, 7, 8, 9\}$, let $\pi(x)$ be the number of elements in the part containing $x$. Prove that for any two partitions $\pi$ and $\pi'$, there are two distinct numbers $x$ and $y$ in $\{1, 2, 3, 4, 5, 6, 7, 8, 9\}$ such that $\pi(x) = \pi(y)$ and $\pi'(x) = \pi'(y)$. [A {\em partition} of a set $S$ is a collection of disjoint subsets (parts) whose union is $S$.]
-/
theorem putnam_1995_b1
  (Pi : Finpartition (Finset.range 9) → (Finset.range 9) → ℕ)
  (Pi_def : ∀ partition k, Pi partition k = (Exists.choose (Finpartition.exists_mem partition k.2)).card) :
  ∀ Pt1 Pt2,
    ∃ x y : Finset.range 9,
      x ≠ y ∧
      Pi Pt1 x = Pi Pt1 y ∧
      Pi Pt2 x = Pi Pt2 y :=
by
  intro Pt1 Pt2
  obtain ⟨n, hnlarge⟩ := exists_large_elemsOfCard Pt1
  let C : Finset (Finset.range 9) :=
    Finset.subtype (fun x => x ∈ Finset.range 9) (elemsOfCard Pt1 n)
  have hCcard : 3 < C.card := by
    dsimp [C]
    rw [Finset.card_subtype]
    rw [Finset.filter_true_of_mem (elemsOfCard_subset Pt1 n)]
    exact hnlarge
  have himage_le : (C.image fun x => Pi Pt2 x).card ≤ 3 := by
    calc
      (C.image fun x => Pi Pt2 x).card ≤ (partSizes Pt2).card := by
        refine Finset.card_le_card ?_
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
        rw [Pi_eq_part_card Pi Pi_def Pt2 x]
        exact Finset.mem_image.mpr ⟨Pt2.part (x : ℕ), Pt2.part_mem.2 x.2, rfl⟩
      _ ≤ 3 := partSizes_card_le_three Pt2
  have hlt : (C.image fun x => Pi Pt2 x).card < C.card := lt_of_le_of_lt himage_le hCcard
  obtain ⟨x, hxC, y, hyC, hxy, hPi2⟩ :=
    Finset.exists_ne_map_eq_of_card_image_lt (s := C) (f := fun x => Pi Pt2 x) hlt
  have hxelem : (x : ℕ) ∈ elemsOfCard Pt1 n := Finset.mem_subtype.mp hxC
  have hyelem : (y : ℕ) ∈ elemsOfCard Pt1 n := Finset.mem_subtype.mp hyC
  have hPi1x : Pi Pt1 x = n := by
    rw [Pi_eq_part_card Pi Pi_def Pt1 x]
    exact mem_elemsOfCard_part_card Pt1 hxelem
  have hPi1y : Pi Pt1 y = n := by
    rw [Pi_eq_part_card Pi Pi_def Pt1 y]
    exact mem_elemsOfCard_part_card Pt1 hyelem
  refine ⟨x, y, hxy, ?_, hPi2⟩
  rw [hPi1x, hPi1y]
