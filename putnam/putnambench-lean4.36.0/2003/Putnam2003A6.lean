import Mathlib

open MvPolynomial Set

abbrev putnam_2003_a6_solution : Prop := True
-- True

private def putnam_2003_a6_tm : ℕ → ℤ :=
  Nat.binaryRec (motive := fun _ => ℤ) 1 (fun b _ v => if b then -v else v)

private lemma putnam_2003_a6_tm_zero : putnam_2003_a6_tm 0 = 1 := by
  simp [putnam_2003_a6_tm, Nat.binaryRec_zero]

private lemma putnam_2003_a6_tm_two_mul (n : ℕ) :
    putnam_2003_a6_tm (2 * n) = putnam_2003_a6_tm n := by
  have h : putnam_2003_a6_tm (Nat.bit false n) = putnam_2003_a6_tm n := by
    rw [putnam_2003_a6_tm, Nat.binaryRec_eq]
    · simp
    · left
      simp
  simpa [Nat.bit_false] using h

private lemma putnam_2003_a6_tm_two_mul_add_one (n : ℕ) :
    putnam_2003_a6_tm (2 * n + 1) = -putnam_2003_a6_tm n := by
  have h : putnam_2003_a6_tm (Nat.bit true n) = -putnam_2003_a6_tm n := by
    rw [putnam_2003_a6_tm, Nat.binaryRec_eq]
    · simp
    · right
      intro h
      rfl
  simpa [Nat.bit_true] using h

private lemma putnam_2003_a6_tm_values (n : ℕ) :
    putnam_2003_a6_tm n = 1 ∨ putnam_2003_a6_tm n = -1 := by
  induction n using Nat.binaryRec with
  | zero => simp [putnam_2003_a6_tm_zero]
  | bit b n ih =>
      cases b
      · simpa [Nat.bit_false, putnam_2003_a6_tm_two_mul] using ih
      · rcases ih with ih | ih <;> simp [putnam_2003_a6_tm_two_mul_add_one, ih]

private lemma putnam_2003_a6_tm_prefix_even (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), putnam_2003_a6_tm i) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        (∑ i ∈ Finset.range (2 * (m + 1)), putnam_2003_a6_tm i)
            = (∑ i ∈ Finset.range (2 * m), putnam_2003_a6_tm i) +
              putnam_2003_a6_tm (2 * m) + putnam_2003_a6_tm (2 * m + 1) := by
                norm_num [Nat.mul_succ, Finset.sum_range_succ, add_assoc]
        _ = 0 := by
          simp [ih, putnam_2003_a6_tm_two_mul, putnam_2003_a6_tm_two_mul_add_one]

private lemma putnam_2003_a6_tm_prefix_odd (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1), putnam_2003_a6_tm i) =
      putnam_2003_a6_tm m := by
  calc
    (∑ i ∈ Finset.range (2 * m + 1), putnam_2003_a6_tm i)
        = (∑ i ∈ Finset.range (2 * m), putnam_2003_a6_tm i) +
          putnam_2003_a6_tm (2 * m) := by
            rw [Finset.sum_range_succ]
    _ = putnam_2003_a6_tm m := by
      simp [putnam_2003_a6_tm_prefix_even, putnam_2003_a6_tm_two_mul]

private lemma putnam_2003_a6_tm_excluding_middle_even (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1),
      if i ≠ 2 * m - i then putnam_2003_a6_tm i else 0) = 0 := by
  have hcond :
      (∑ i ∈ Finset.range (2 * m + 1),
        if i ≠ 2 * m - i then putnam_2003_a6_tm i else 0) =
        ∑ i ∈ Finset.range (2 * m + 1),
          if i ≠ m then putnam_2003_a6_tm i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases him : i = m
    · subst i
      have hmid : m = 2 * m - m := by omega
      rw [if_neg (by intro hne; exact hne hmid), if_neg (by simp)]
    · have hne : i ≠ 2 * m - i := by
        intro h
        omega
      simp [him, hne]
  calc
    (∑ i ∈ Finset.range (2 * m + 1),
      if i ≠ 2 * m - i then putnam_2003_a6_tm i else 0)
        = ∑ i ∈ Finset.range (2 * m + 1),
            if i ≠ m then putnam_2003_a6_tm i else 0 := hcond
    _ = ∑ i ∈ (Finset.range (2 * m + 1)).filter (fun i => i ≠ m),
          putnam_2003_a6_tm i := by
            rw [Finset.sum_filter]
    _ = ∑ i ∈ (Finset.range (2 * m + 1)).erase m, putnam_2003_a6_tm i := by
          rw [Finset.filter_ne']
    _ = (∑ i ∈ Finset.range (2 * m + 1), putnam_2003_a6_tm i) -
          putnam_2003_a6_tm m := by
            exact Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega))
    _ = 0 := by
      rw [putnam_2003_a6_tm_prefix_odd]
      simp

private lemma putnam_2003_a6_tm_excluding_middle_odd (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 2),
      if i ≠ (2 * m + 1) - i then putnam_2003_a6_tm i else 0) = 0 := by
  calc
    (∑ i ∈ Finset.range (2 * m + 2),
      if i ≠ (2 * m + 1) - i then putnam_2003_a6_tm i else 0)
        = ∑ i ∈ Finset.range (2 * m + 2), putnam_2003_a6_tm i := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi_le : i ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hne : i ≠ (2 * m + 1) - i := by
              intro h
              omega
            simp [hne]
    _ = 0 := by
      simpa [Nat.mul_succ, add_comm, add_left_comm, add_assoc]
        using putnam_2003_a6_tm_prefix_even (m + 1)

private lemma putnam_2003_a6_tm_excluding_middle (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), if i ≠ n - i then putnam_2003_a6_tm i else 0) =
      0 := by
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · subst n
    simpa using putnam_2003_a6_tm_excluding_middle_even m
  · subst n
    simpa [add_assoc] using putnam_2003_a6_tm_excluding_middle_odd m

private noncomputable def putnam_2003_a6_bounded (S : Set ℕ) (n : ℕ) : Finset S := by
  classical
  exact (Finset.range (n + 1)).subtype fun x => x ∈ S

private noncomputable def putnam_2003_a6_boundedNat (S : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun x => x ∈ S

private noncomputable def putnam_2003_a6_pairCountSub (S : Set ℕ) (n : ℕ) : ℕ :=
  ∑ s1 ∈ putnam_2003_a6_bounded S n, ∑ s2 ∈ putnam_2003_a6_bounded S n,
    if ((s1 : ℕ) ≠ (s2 : ℕ) ∧ (s1 : ℕ) + (s2 : ℕ) = n) then 1 else 0

private noncomputable def putnam_2003_a6_pairCountFilt (S : Set ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ putnam_2003_a6_boundedNat S n, ∑ j ∈ putnam_2003_a6_boundedNat S n,
    if (i ≠ j ∧ i + j = n) then 1 else 0

private noncomputable def putnam_2003_a6_pairCountFiltZ (S : Set ℕ) (n : ℕ) : ℤ :=
  ∑ i ∈ putnam_2003_a6_boundedNat S n, ∑ j ∈ putnam_2003_a6_boundedNat S n,
    if (i ≠ j ∧ i + j = n) then (1 : ℤ) else 0

private noncomputable def putnam_2003_a6_pairCountProdZ (S : Set ℕ) (n : ℕ) : ℤ :=
  ∑ p ∈ putnam_2003_a6_boundedNat S n ×ˢ putnam_2003_a6_boundedNat S n,
    if (p.1 ≠ p.2 ∧ p.1 + p.2 = n) then (1 : ℤ) else 0

private def putnam_2003_a6_tmValFin (v : ℤ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun k => putnam_2003_a6_tm k = v)

private def putnam_2003_a6_pairCountTmProdZ (v : ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
    if (putnam_2003_a6_tm p.1 = v ∧ putnam_2003_a6_tm p.2 = v ∧
      p.1 ≠ p.2 ∧ p.1 + p.2 = n) then (1 : ℤ) else 0

private lemma putnam_2003_a6_inner_tsum_eq (S : Set ℕ) (n : ℕ) (s1 : S) :
    (∑' s2 : S,
      if ((s1 : ℕ) ≠ (s2 : ℕ) ∧ (s1 : ℕ) + (s2 : ℕ) = n) then 1 else 0) =
      ∑ s2 ∈ putnam_2003_a6_bounded S n,
        if ((s1 : ℕ) ≠ (s2 : ℕ) ∧ (s1 : ℕ) + (s2 : ℕ) = n) then 1 else 0 := by
  classical
  refine tsum_eq_sum (s := putnam_2003_a6_bounded S n) ?_
  intro s2 hs2
  have hs2not : (s2 : ℕ) ∉ Finset.range (n + 1) := by
    intro hs2range
    exact hs2 (by simpa [putnam_2003_a6_bounded] using hs2range)
  by_cases h : (s1 : ℕ) ≠ (s2 : ℕ) ∧ (s1 : ℕ) + (s2 : ℕ) = n
  · have hsum : (s1 : ℕ) + (s2 : ℕ) = n := h.2
    have hle : (s2 : ℕ) ≤ n := by omega
    have : (s2 : ℕ) ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle)
    exact (hs2not this).elim
  · simp [h]

private lemma putnam_2003_a6_r_eq_pairCountSub
    (r : Set ℕ → ℕ → ℕ)
    (hr : ∀ S n, r S n = ∑' s1 : S, ∑' s2 : S,
      if (s1 ≠ s2 ∧ s1 + s2 = n) then 1 else 0)
    (S : Set ℕ) (n : ℕ) :
    r S n = putnam_2003_a6_pairCountSub S n := by
  classical
  rw [hr]
  unfold putnam_2003_a6_pairCountSub
  rw [tsum_eq_sum (s := putnam_2003_a6_bounded S n)]
  · apply Finset.sum_congr rfl
    intro s1 hs1
    simpa [Subtype.ext_iff] using putnam_2003_a6_inner_tsum_eq S n s1
  · intro s1 hs1
    have hs1not : (s1 : ℕ) ∉ Finset.range (n + 1) := by
      intro hs1range
      exact hs1 (by simpa [putnam_2003_a6_bounded] using hs1range)
    have hz :
        (∑' s2 : S, if (s1 ≠ s2 ∧ (s1 : ℕ) + (s2 : ℕ) = n) then 1 else 0) =
          ∑ s2 ∈ (∅ : Finset S),
            if (s1 ≠ s2 ∧ (s1 : ℕ) + (s2 : ℕ) = n) then 1 else 0 := by
      refine tsum_eq_sum (s := (∅ : Finset S)) ?_
      intro s2 hs2
      by_cases h : s1 ≠ s2 ∧ (s1 : ℕ) + (s2 : ℕ) = n
      · have hsum : (s1 : ℕ) + (s2 : ℕ) = n := h.2
        have hle : (s1 : ℕ) ≤ n := by omega
        have : (s1 : ℕ) ∈ Finset.range (n + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle)
        exact (hs1not this).elim
      · simp [h]
    simpa using hz

private lemma putnam_2003_a6_bounded_sum₂
    (S : Set ℕ) (n : ℕ) (F : ℕ → ℕ → ℕ) :
    (∑ s1 ∈ putnam_2003_a6_bounded S n, ∑ s2 ∈ putnam_2003_a6_bounded S n,
      F s1 s2) =
      ∑ i ∈ putnam_2003_a6_boundedNat S n, ∑ j ∈ putnam_2003_a6_boundedNat S n,
        F i j := by
  classical
  unfold putnam_2003_a6_bounded putnam_2003_a6_boundedNat
  conv_lhs =>
    arg 2
    intro s1
    rw [Finset.sum_subtype_eq_sum_filter (f := fun y => F (s1 : ℕ) y)]
  exact Finset.sum_subtype_eq_sum_filter
    (f := fun x => ∑ j ∈ Finset.filter (fun y => y ∈ S) (Finset.range (n + 1)), F x j)

private lemma putnam_2003_a6_pairCountSub_eq_pairCountFilt (S : Set ℕ) (n : ℕ) :
    putnam_2003_a6_pairCountSub S n = putnam_2003_a6_pairCountFilt S n := by
  classical
  unfold putnam_2003_a6_pairCountSub putnam_2003_a6_pairCountFilt
  exact putnam_2003_a6_bounded_sum₂ S n
    (fun i j => if (i ≠ j ∧ i + j = n) then 1 else 0)

private lemma putnam_2003_a6_pairCountFilt_cast (S : Set ℕ) (n : ℕ) :
    (putnam_2003_a6_pairCountFilt S n : ℤ) = putnam_2003_a6_pairCountFiltZ S n := by
  classical
  simp [putnam_2003_a6_pairCountFilt, putnam_2003_a6_pairCountFiltZ]

private lemma putnam_2003_a6_pairCountFiltZ_eq_prodZ (S : Set ℕ) (n : ℕ) :
    putnam_2003_a6_pairCountFiltZ S n = putnam_2003_a6_pairCountProdZ S n := by
  classical
  unfold putnam_2003_a6_pairCountFiltZ putnam_2003_a6_pairCountProdZ
  rw [Finset.sum_product]

private lemma putnam_2003_a6_boundedNat_tmSet (v : ℤ) (n : ℕ) :
    putnam_2003_a6_boundedNat {k | putnam_2003_a6_tm k = v} n =
      putnam_2003_a6_tmValFin v n := by
  classical
  ext x
  simp [putnam_2003_a6_boundedNat, putnam_2003_a6_tmValFin]

private lemma putnam_2003_a6_pairCountProdZ_tmSet (v : ℤ) (n : ℕ) :
    putnam_2003_a6_pairCountProdZ {k | putnam_2003_a6_tm k = v} n =
      putnam_2003_a6_pairCountTmProdZ v n := by
  classical
  have hS :
      putnam_2003_a6_boundedNat {k | putnam_2003_a6_tm k = v} n =
        putnam_2003_a6_tmValFin v n :=
    putnam_2003_a6_boundedNat_tmSet v n
  unfold putnam_2003_a6_pairCountProdZ putnam_2003_a6_pairCountTmProdZ
  rw [hS]
  unfold putnam_2003_a6_tmValFin
  have hprod :
      ({x ∈ Finset.range (n + 1) | putnam_2003_a6_tm x = v} ×ˢ
          {x ∈ Finset.range (n + 1) | putnam_2003_a6_tm x = v}) =
        {p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) |
          putnam_2003_a6_tm p.1 = v ∧ putnam_2003_a6_tm p.2 = v} := by
    ext p
    simp [Finset.mem_product, and_assoc, and_left_comm]
  rw [hprod]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hmem : putnam_2003_a6_tm p.1 = v ∧ putnam_2003_a6_tm p.2 = v
  · simp [hmem]
  · by_cases hpair : p.1 ≠ p.2 ∧ p.1 + p.2 = n <;> simp [hmem, hpair]

private lemma putnam_2003_a6_same_sign_term (i j n : ℕ) :
    2 * (((if (putnam_2003_a6_tm i = 1 ∧ putnam_2003_a6_tm j = 1 ∧
      i ≠ j ∧ i + j = n) then (1 : ℤ) else 0) -
      (if (putnam_2003_a6_tm i = -1 ∧ putnam_2003_a6_tm j = -1 ∧
        i ≠ j ∧ i + j = n) then (1 : ℤ) else 0))) =
        if (i ≠ j ∧ i + j = n) then
          putnam_2003_a6_tm i + putnam_2003_a6_tm j else 0 := by
  rcases putnam_2003_a6_tm_values i with hi | hi <;>
    rcases putnam_2003_a6_tm_values j with hj | hj <;>
      by_cases hp : i ≠ j ∧ i + j = n <;> simp [hi, hj, hp]

private lemma putnam_2003_a6_inner_pair_tm_sum (n i : ℕ)
    (hi : i ∈ Finset.range (n + 1)) :
    (∑ j ∈ Finset.range (n + 1),
      if (i ≠ j ∧ i + j = n) then
        putnam_2003_a6_tm i + putnam_2003_a6_tm j else 0) =
        if i ≠ n - i then putnam_2003_a6_tm i + putnam_2003_a6_tm (n - i) else
          0 := by
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hni_mem : n - i ∈ Finset.range (n + 1) := by
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by omega))
  calc
    (∑ j ∈ Finset.range (n + 1),
      if (i ≠ j ∧ i + j = n) then
        putnam_2003_a6_tm i + putnam_2003_a6_tm j else 0)
        = (if (i ≠ n - i ∧ i + (n - i) = n) then
            putnam_2003_a6_tm i + putnam_2003_a6_tm (n - i) else 0) := by
            refine Finset.sum_eq_single (n - i) ?_ ?_
            · intro j hj hneq
              by_cases hp : i ≠ j ∧ i + j = n
              · have hj_eq : j = n - i := by omega
                exact (hneq hj_eq).elim
              · simp [hp]
            · intro hnot
              exact (hnot hni_mem).elim
    _ = if i ≠ n - i then putnam_2003_a6_tm i + putnam_2003_a6_tm (n - i) else
          0 := by
            have hsum : i + (n - i) = n := by omega
            by_cases hne : i ≠ n - i <;> simp [hne, hsum]

private lemma putnam_2003_a6_reflected_excluding_sum (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      if i ≠ n - i then putnam_2003_a6_tm (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1),
        if i ≠ n - i then putnam_2003_a6_tm i else 0 := by
  have hreflect :=
    Finset.sum_range_reflect (fun k => if k ≠ n - k then putnam_2003_a6_tm k else 0)
      (n + 1)
  symm
  calc
    (∑ i ∈ Finset.range (n + 1),
      if i ≠ n - i then putnam_2003_a6_tm i else 0)
        = ∑ i ∈ Finset.range (n + 1),
            (if (n + 1) - 1 - i ≠ n - ((n + 1) - 1 - i) then
              putnam_2003_a6_tm ((n + 1) - 1 - i) else 0) := by
                simpa using hreflect.symm
    _ = ∑ i ∈ Finset.range (n + 1),
          if i ≠ n - i then putnam_2003_a6_tm (n - i) else 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hsub1 : (n + 1) - 1 - i = n - i := by omega
            have hsub2 : n - (n - i) = i := by omega
            rw [hsub1, hsub2]
            by_cases h : i ≠ n - i <;> simp [h, eq_comm]

private lemma putnam_2003_a6_pair_tm_product_sum_zero (n : ℕ) :
    (∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      if (p.1 ≠ p.2 ∧ p.1 + p.2 = n) then
        putnam_2003_a6_tm p.1 + putnam_2003_a6_tm p.2 else 0) = 0 := by
  rw [Finset.sum_product]
  calc
    (∑ x ∈ Finset.range (n + 1), ∑ y ∈ Finset.range (n + 1),
      if (x ≠ y ∧ x + y = n) then
        putnam_2003_a6_tm x + putnam_2003_a6_tm y else 0)
        = ∑ i ∈ Finset.range (n + 1),
            if i ≠ n - i then putnam_2003_a6_tm i + putnam_2003_a6_tm (n - i) else
              0 := by
                apply Finset.sum_congr rfl
                intro i hi
                exact putnam_2003_a6_inner_pair_tm_sum n i hi
    _ = ∑ i ∈ Finset.range (n + 1),
          ((if i ≠ n - i then putnam_2003_a6_tm i else 0) +
            (if i ≠ n - i then putnam_2003_a6_tm (n - i) else 0)) := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases h : i ≠ n - i <;> simp [h]
    _ = (∑ i ∈ Finset.range (n + 1),
            if i ≠ n - i then putnam_2003_a6_tm i else 0) +
        (∑ i ∈ Finset.range (n + 1),
            if i ≠ n - i then putnam_2003_a6_tm (n - i) else 0) := by
          rw [Finset.sum_add_distrib]
    _ = 0 := by
      rw [putnam_2003_a6_reflected_excluding_sum, putnam_2003_a6_tm_excluding_middle]
      simp

private lemma putnam_2003_a6_pairCountTmProdZ_one_eq_neg_one (n : ℕ) :
    putnam_2003_a6_pairCountTmProdZ 1 n = putnam_2003_a6_pairCountTmProdZ (-1) n := by
  classical
  let s := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let f : ℕ × ℕ → ℤ := fun p =>
    if putnam_2003_a6_tm p.1 = 1 ∧ putnam_2003_a6_tm p.2 = 1 ∧
      p.1 ≠ p.2 ∧ p.1 + p.2 = n then 1 else 0
  let g : ℕ × ℕ → ℤ := fun p =>
    if putnam_2003_a6_tm p.1 = -1 ∧ putnam_2003_a6_tm p.2 = -1 ∧
      p.1 ≠ p.2 ∧ p.1 + p.2 = n then 1 else 0
  have hdouble :
      2 * (putnam_2003_a6_pairCountTmProdZ 1 n -
        putnam_2003_a6_pairCountTmProdZ (-1) n) = 0 := by
    have hsum : 2 * ((∑ p ∈ s, f p) - (∑ p ∈ s, g p)) =
        ∑ p ∈ s, 2 * (f p - g p) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    unfold putnam_2003_a6_pairCountTmProdZ
    change 2 * ((∑ p ∈ s, f p) - (∑ p ∈ s, g p)) = 0
    rw [hsum]
    calc
      (∑ p ∈ s, 2 * (f p - g p)) =
          ∑ p ∈ s,
            if (p.1 ≠ p.2 ∧ p.1 + p.2 = n) then
              putnam_2003_a6_tm p.1 + putnam_2003_a6_tm p.2 else 0 := by
                apply Finset.sum_congr rfl
                intro p hp
                exact putnam_2003_a6_same_sign_term p.1 p.2 n
      _ = 0 := by
        simpa [s] using putnam_2003_a6_pair_tm_product_sum_zero n
  have hsub :
      putnam_2003_a6_pairCountTmProdZ 1 n -
        putnam_2003_a6_pairCountTmProdZ (-1) n = 0 := by
    omega
  omega

private def putnam_2003_a6_A : Set ℕ := {k | putnam_2003_a6_tm k = 1}

private def putnam_2003_a6_B : Set ℕ := {k | putnam_2003_a6_tm k = -1}

private lemma putnam_2003_a6_pairCountFilt_A_eq_B (n : ℕ) :
    putnam_2003_a6_pairCountFilt putnam_2003_a6_A n =
      putnam_2003_a6_pairCountFilt putnam_2003_a6_B n := by
  have hZ :
      (putnam_2003_a6_pairCountFilt putnam_2003_a6_A n : ℤ) =
        (putnam_2003_a6_pairCountFilt putnam_2003_a6_B n : ℤ) := by
    rw [putnam_2003_a6_pairCountFilt_cast, putnam_2003_a6_pairCountFilt_cast,
      putnam_2003_a6_pairCountFiltZ_eq_prodZ, putnam_2003_a6_pairCountFiltZ_eq_prodZ]
    rw [putnam_2003_a6_A, putnam_2003_a6_B]
    rw [putnam_2003_a6_pairCountProdZ_tmSet 1 n,
      putnam_2003_a6_pairCountProdZ_tmSet (-1) n]
    exact putnam_2003_a6_pairCountTmProdZ_one_eq_neg_one n
  exact_mod_cast hZ

private lemma putnam_2003_a6_A_union_B :
    putnam_2003_a6_A ∪ putnam_2003_a6_B = (Set.univ : Set ℕ) := by
  ext n
  rcases putnam_2003_a6_tm_values n with h | h <;>
    simp [putnam_2003_a6_A, putnam_2003_a6_B, h]

private lemma putnam_2003_a6_A_inter_B :
    putnam_2003_a6_A ∩ putnam_2003_a6_B = (∅ : Set ℕ) := by
  ext n
  simp [putnam_2003_a6_A, putnam_2003_a6_B]
  intro h1 h2
  omega

/--
For a set $S$ of nonnegative integers, let $r_S(n)$ denote the number of ordered pairs $(s_1,s_2)$ such that $s_1 \in S$, $s_2 \in S$, $s_1 \ne s_2$, and $s_1+s_2=n$. Is it possible to partition the nonnegative integers into two sets $A$ and $B$ in such a way that $r_A(n)=r_B(n)$ for all $n$?
-/
theorem putnam_2003_a6
(r : Set ℕ → ℕ → ℕ)
(hr : ∀ S n, r S n = ∑' s1 : S, ∑' s2 : S, if (s1 ≠ s2 ∧ s1 + s2 = n) then 1 else 0)
: (∃ A B : Set ℕ, A ∪ B = (Set.univ : Set ℕ) ∧ A ∩ B = ∅ ∧ (∀ n : ℕ, r A n = r B n)) ↔ putnam_2003_a6_solution :=
by
  constructor
  · intro h
    trivial
  · intro h
    refine ⟨putnam_2003_a6_A, putnam_2003_a6_B, putnam_2003_a6_A_union_B,
      putnam_2003_a6_A_inter_B, ?_⟩
    intro n
    rw [putnam_2003_a6_r_eq_pairCountSub r hr,
      putnam_2003_a6_r_eq_pairCountSub r hr,
      putnam_2003_a6_pairCountSub_eq_pairCountFilt,
      putnam_2003_a6_pairCountSub_eq_pairCountFilt]
    exact putnam_2003_a6_pairCountFilt_A_eq_B n
