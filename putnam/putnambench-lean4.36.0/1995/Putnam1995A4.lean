import Mathlib

open Filter Topology Real

private def putnam_1995_a4_label {n : ℕ} (hn : 0 < n)
    (necklace : Fin n → ℤ) (i : ℕ) : ℤ :=
  necklace ⟨i % n, Nat.mod_lt i hn⟩

private def putnam_1995_a4_term {n : ℕ} (hn : 0 < n)
    (necklace : Fin n → ℤ) (i : ℕ) : ℤ :=
  putnam_1995_a4_label hn necklace i - 1

private def putnam_1995_a4_prefix {n : ℕ} (hn : 0 < n)
    (necklace : Fin n → ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, putnam_1995_a4_term hn necklace i

private def putnam_1995_a4_prefixEquiv {n k : ℕ} (hk : k < n) :
    Fin (k + 1) ≃ {j : Fin n | j.1 ≤ k} where
  toFun i := ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_of_lt hk)⟩, Nat.le_of_lt_succ i.2⟩
  invFun j := ⟨j.1.1, Nat.lt_succ_of_le j.2⟩
  left_inv i := by ext; rfl
  right_inv j := by ext; rfl

private def putnam_1995_a4_allEquiv {n k : ℕ} (hk : n ≤ k) :
    Fin n ≃ {j : Fin n | j.1 ≤ k} where
  toFun i := ⟨i, le_trans (Nat.le_of_lt i.2) hk⟩
  invFun j := j.1
  left_inv i := rfl
  right_inv j := by ext; rfl

private lemma putnam_1995_a4_term_period {n : ℕ} (hn : 0 < n)
    (necklace : Fin n → ℤ) (i : ℕ) :
    putnam_1995_a4_term hn necklace (n + i) = putnam_1995_a4_term hn necklace i := by
  simp [putnam_1995_a4_term, putnam_1995_a4_label, Nat.add_mod_left]

private lemma putnam_1995_a4_prefix_add {n : ℕ} (hn : 0 < n)
    (necklace : Fin n → ℤ) (a b : ℕ) :
    putnam_1995_a4_prefix hn necklace (a + b) =
      putnam_1995_a4_prefix hn necklace a +
        ∑ i ∈ Finset.range b, putnam_1995_a4_term hn necklace (a + i) := by
  simp [putnam_1995_a4_prefix, Finset.sum_range_add]

private lemma putnam_1995_a4_prefix_period {n : ℕ} (hn : 0 < n)
    (necklace : Fin n → ℤ) (m : ℕ) :
    putnam_1995_a4_prefix hn necklace (n + m) =
      putnam_1995_a4_prefix hn necklace n + putnam_1995_a4_prefix hn necklace m := by
  rw [putnam_1995_a4_prefix_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact putnam_1995_a4_term_period hn necklace i

private lemma putnam_1995_a4_segment_eq_prefix_sub {n : ℕ} (hn : 0 < n)
    (necklace : Fin n → ℤ) (c m : ℕ) :
    (∑ i ∈ Finset.range m, putnam_1995_a4_term hn necklace (c + i)) =
      putnam_1995_a4_prefix hn necklace (c + m) -
        putnam_1995_a4_prefix hn necklace c := by
  have h := putnam_1995_a4_prefix_add hn necklace c m
  rw [h]
  abel

private lemma putnam_1995_a4_prefix_total {n : ℕ} (hn : 0 < n)
    (necklace : Fin n → ℤ)
    (hnecklacesum : ∑ i : Fin n, necklace i = (n : ℤ) - 1) :
    putnam_1995_a4_prefix hn necklace n = -1 := by
  unfold putnam_1995_a4_prefix putnam_1995_a4_term putnam_1995_a4_label
  rw [Finset.sum_sub_distrib]
  have hlabels :
      (∑ i ∈ Finset.range n, necklace ⟨i % n, Nat.mod_lt i hn⟩) =
        ∑ i : Fin n, necklace i := by
    rw [Finset.sum_fin_eq_sum_range]
    symm
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    simp [hin, Nat.mod_eq_of_lt hin]
  rw [hlabels, hnecklacesum]
  simp [Finset.sum_const, Finset.card_range]

private lemma putnam_1995_a4_subtype_sum_eq_range {n m k : ℕ} (hn : 0 < n)
    (necklace : Fin n → ℤ) (c : ℕ) (hc : c < n)
    (e : Fin m ≃ {j : Fin n | j.1 ≤ k})
    (he : ∀ i : Fin m, ((e i).1 : Fin n).1 = i.1) :
    (∑ i : {j : Fin n | j.1 ≤ k}, necklace (⟨c, hc⟩ + (i : Fin n))) =
      ∑ i ∈ Finset.range m, putnam_1995_a4_label hn necklace (c + i) := by
  calc
    (∑ i : {j : Fin n | j.1 ≤ k}, necklace (⟨c, hc⟩ + (i : Fin n)))
        = ∑ i : Fin m, necklace (⟨c, hc⟩ + ((e i).1 : Fin n)) := by
      symm
      exact Fintype.sum_equiv e
        (fun i : Fin m => necklace (⟨c, hc⟩ + ((e i).1 : Fin n)))
        (fun j : {j : Fin n | j.1 ≤ k} => necklace (⟨c, hc⟩ + (j : Fin n)))
        (by intro i; rfl)
    _ = ∑ i : Fin m, putnam_1995_a4_label hn necklace (c + i.1) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [putnam_1995_a4_label]
      apply congrArg necklace
      apply Fin.ext
      simpa [Fin.val_add] using congrArg (fun x : ℕ => (c + x) % n) (he i)
    _ = ∑ i ∈ Finset.range m, putnam_1995_a4_label hn necklace (c + i) := by
      exact Fin.sum_univ_eq_sum_range (fun i => putnam_1995_a4_label hn necklace (c + i)) m

/--
Suppose we have a necklace of $n$ beads. Each bead is labeled with an integer and the sum of all these labels is $n-1$. Prove that we can cut the necklace to form a string whose consecutive labels $x_{1},x\_{2},\dots,x_{n}$ satisfy \[\sum_{i=1}^{k} x_{i} \leq k-1 \qquad \mbox{for} \quad k=1,2,\dots,n.\]
-/
theorem putnam_1995_a4
(n : ℕ)
(hn : n > 0)
(necklace : Fin n → ℤ)
(hnecklacesum : ∑ i : Fin n, necklace i = n - 1)
: ∃ cut, ∀ k, ∑ i : {j : Fin n | j.1 ≤ k}, necklace (cut + i) ≤ k :=
by
  classical
  let pref := putnam_1995_a4_prefix hn necklace
  obtain ⟨m0, hm0mem, hm0max⟩ :=
    Finset.exists_max_image (Finset.range n) pref ⟨0, Finset.mem_range.mpr hn⟩
  let maxSet : Finset ℕ := (Finset.range n).filter (fun m => pref m = pref m0)
  have hmaxSet_nonempty : maxSet.Nonempty := by
    refine ⟨m0, ?_⟩
    exact Finset.mem_filter.mpr ⟨hm0mem, rfl⟩
  let c : ℕ := maxSet.max' hmaxSet_nonempty
  have hc_mem : c ∈ maxSet := Finset.max'_mem maxSet hmaxSet_nonempty
  have hc_range : c ∈ Finset.range n := (Finset.mem_filter.mp hc_mem).1
  have hc_lt : c < n := Finset.mem_range.mp hc_range
  have hc_pref : pref c = pref m0 := (Finset.mem_filter.mp hc_mem).2
  have hmax : ∀ j : ℕ, j < n → pref j ≤ pref c := by
    intro j hj
    have hjmem : j ∈ Finset.range n := Finset.mem_range.mpr hj
    have hle := hm0max j hjmem
    simpa [hc_pref] using hle
  have hlast : ∀ j : ℕ, c < j → j < n → pref j < pref c := by
    intro j hcj hjn
    have hle : pref j ≤ pref c := hmax j hjn
    have hne : pref j ≠ pref c := by
      intro heq
      have hjA : j ∈ maxSet := by
        refine Finset.mem_filter.mpr ?_
        exact ⟨Finset.mem_range.mpr hjn, heq.trans hc_pref⟩
      have hjle : j ≤ c := Finset.le_max' maxSet j hjA
      omega
    exact lt_of_le_of_ne hle hne
  have hpref0 : pref 0 = 0 := by
    simp [pref, putnam_1995_a4_prefix]
  have hc_nonneg : 0 ≤ pref c := by
    have hle := hmax 0 hn
    simpa [hpref0] using hle
  have htotal : pref n = -1 := by
    simpa [pref] using putnam_1995_a4_prefix_total hn necklace hnecklacesum
  have hsegment : ∀ m : ℕ, 0 < m → m ≤ n →
      (∑ i ∈ Finset.range m, putnam_1995_a4_term hn necklace (c + i)) ≤ -1 := by
    intro m hmpos hmle
    have hseg_eq :
        (∑ i ∈ Finset.range m, putnam_1995_a4_term hn necklace (c + i)) =
          pref (c + m) - pref c := by
      simpa [pref] using putnam_1995_a4_segment_eq_prefix_sub hn necklace c m
    by_cases hcm : c + m ≤ n
    · by_cases hcmn : c + m = n
      · rw [hseg_eq, hcmn, htotal]
        omega
      · have hlt : c + m < n := lt_of_le_of_ne hcm hcmn
        have hc_lt_cm : c < c + m := Nat.lt_add_of_pos_right hmpos
        have hstrict := hlast (c + m) hc_lt_cm hlt
        rw [hseg_eq]
        omega
    · have hgt : n < c + m := Nat.lt_of_not_ge hcm
      let r : ℕ := c + m - n
      have hcm_eq : c + m = n + r := by omega
      have hr_le_c : r ≤ c := by omega
      have hr_lt_n : r < n := lt_of_le_of_lt hr_le_c hc_lt
      have hperiod : pref (c + m) = pref n + pref r := by
        rw [hcm_eq]
        exact putnam_1995_a4_prefix_period hn necklace r
      have hr_pref_le : pref r ≤ pref c := hmax r hr_lt_n
      rw [hseg_eq, hperiod, htotal]
      omega
  have hlabel_segment : ∀ m : ℕ, 0 < m → m ≤ n →
      (∑ i ∈ Finset.range m, putnam_1995_a4_label hn necklace (c + i)) ≤ (m : ℤ) - 1 := by
    intro m hmpos hmle
    have hterm_le := hsegment m hmpos hmle
    have hterm_expand :
        (∑ i ∈ Finset.range m, putnam_1995_a4_term hn necklace (c + i)) =
          (∑ i ∈ Finset.range m, putnam_1995_a4_label hn necklace (c + i)) - (m : ℤ) := by
      simp [putnam_1995_a4_term, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range]
    rw [hterm_expand] at hterm_le
    omega
  let cut : Fin n := ⟨c, hc_lt⟩
  refine ⟨cut, ?_⟩
  intro k
  by_cases hk : k < n
  · let e := putnam_1995_a4_prefixEquiv hk
    have hmle : k + 1 ≤ n := Nat.succ_le_of_lt hk
    have hlabels := hlabel_segment (k + 1) (Nat.succ_pos k) hmle
    calc
      (∑ i : {j : Fin n | j.1 ≤ k}, necklace (cut + (i : Fin n)))
          = ∑ i ∈ Finset.range (k + 1), putnam_1995_a4_label hn necklace (c + i) := by
        exact putnam_1995_a4_subtype_sum_eq_range hn necklace c hc_lt e (by
          intro i
          simp [e, putnam_1995_a4_prefixEquiv])
      _ ≤ (k : ℤ) := by omega
  · have hkn : n ≤ k := le_of_not_gt hk
    let e := putnam_1995_a4_allEquiv hkn
    have hlabels := hlabel_segment n hn le_rfl
    calc
      (∑ i : {j : Fin n | j.1 ≤ k}, necklace (cut + (i : Fin n)))
          = ∑ i ∈ Finset.range n, putnam_1995_a4_label hn necklace (c + i) := by
        exact putnam_1995_a4_subtype_sum_eq_range hn necklace c hc_lt e (by
          intro i
          simp [e, putnam_1995_a4_allEquiv])
      _ ≤ (k : ℤ) := by
        have hnk : ((n : ℤ) - 1) ≤ (k : ℤ) := by omega
        exact le_trans hlabels hnk
