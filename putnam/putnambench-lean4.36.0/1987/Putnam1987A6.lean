import Mathlib

open MvPolynomial Real Nat

abbrev putnam_1987_a6_solution : Set ℝ := {x : ℝ | x > 0 ∧ x < 25}
-- {x : ℝ | x > 0 ∧ x < 25}

lemma putnam_1987_a6_zero_fin_sum_eq_count (L : List ℕ) :
    (∑ i : Fin L.length, (if L.get i = 0 then 1 else 0)) = L.count 0 := by
  induction L with
  | nil => simp
  | cons d L ih =>
      change (∑ i : Fin (L.length + 1), (if (d :: L).get i = 0 then 1 else 0)) =
        List.count 0 (d :: L)
      rw [Fin.sum_univ_succ]
      have hsucc : ∀ i : Fin L.length, (d :: L).get i.succ = L.get i := by
        intro i
        simp
      simp_rw [List.get_cons_zero, hsucc]
      rw [ih]
      simp [List.count_cons, Nat.add_comm] <;> by_cases hd0 : d = 0 <;> simp [hd0]

lemma putnam_1987_a6_zero_fin_ncard_eq_count (L : List ℕ) :
    ({i : Fin L.length | L.get i = 0}.ncard) = L.count 0 := by
  rw [Set.ncard_eq_toFinset_card']
  rw [Set.toFinset_setOf]
  rw [Finset.card_filter]
  simpa using putnam_1987_a6_zero_fin_sum_eq_count L

lemma putnam_1987_a6_sum_fixedLengthDigits_zeroWeight (x : ℝ) (l : ℕ) :
    (∑ L ∈ List.fixedLengthDigits (by norm_num : 1 < 3) l, x ^ (L.count 0)) =
      (x + 2) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
      rw [List.fixedLengthDigits_succ_eq_disjiUnion]
      rw [Finset.sum_disjiUnion]
      simp only [List.consFixedLengthDigits, List.cons.injEq, true_and, implies_true,
        Set.injOn_of_eq_iff_eq, Finset.sum_image, List.count_cons]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_range_succ]
      norm_num
      simp_rw [_root_.pow_succ' x]
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      rw [ih]
      ring

lemma putnam_1987_a6_sum_range_digitsAppend_zeroWeight (x : ℝ) (k : ℕ) :
    (∑ m ∈ Finset.range (3 ^ k), x ^ ((Nat.digitsAppend 3 k m).count 0)) =
      (x + 2) ^ k := by
  have h3 : 1 < 3 := by norm_num
  rw [← putnam_1987_a6_sum_fixedLengthDigits_zeroWeight x k]
  refine Finset.sum_nbij (Nat.digitsAppend 3 k)
    (s := Finset.range (3 ^ k)) (t := List.fixedLengthDigits h3 k)
    (f := fun m : ℕ => x ^ ((Nat.digitsAppend 3 k m).count 0))
    (g := fun L : List ℕ => x ^ (L.count 0))
    (by exact (Nat.bijOn_digitsAppend' h3 k).1)
    (Nat.bijOn_digitsAppend' h3 k).2.1 (Nat.bijOn_digitsAppend' h3 k).2.2 ?_
  intro _ _
  rfl

lemma putnam_1987_a6_ofDigits_digitsAppend_three (k m : ℕ) :
    Nat.ofDigits 3 (Nat.digitsAppend 3 k m) = m := by
  simp [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

lemma putnam_1987_a6_digits_three_pow_add (k m : ℕ) (hm : m < 3 ^ k) :
    Nat.digits 3 (3 ^ k + m) = Nat.digitsAppend 3 k m ++ [1] := by
  have h3 : 1 < 3 := by norm_num
  have hlen : (Nat.digitsAppend 3 k m).length = k := Nat.length_digitsAppend h3 k hm
  have hlt : ∀ x ∈ (Nat.digitsAppend 3 k m ++ [1]), x < 3 := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact Nat.lt_of_mem_digitsAppend h3 k x hx
    · simp at hx
      omega
  have hlast : ∀ h : (Nat.digitsAppend 3 k m ++ [1]) ≠ [],
      (Nat.digitsAppend 3 k m ++ [1]).getLast h ≠ 0 := by
    intro _
    simp
  have hof : Nat.ofDigits 3 (Nat.digitsAppend 3 k m ++ [1]) = 3 ^ k + m := by
    rw [Nat.ofDigits_append, putnam_1987_a6_ofDigits_digitsAppend_three, hlen]
    simp [Nat.add_comm]
  rw [← hof]
  exact Nat.digits_ofDigits 3 h3 (Nat.digitsAppend 3 k m ++ [1]) hlt hlast

lemma putnam_1987_a6_count_digits_three_pow_add (k m : ℕ) (hm : m < 3 ^ k) :
    (Nat.digits 3 (3 ^ k + m)).count 0 = (Nat.digitsAppend 3 k m).count 0 := by
  rw [putnam_1987_a6_digits_three_pow_add k m hm]
  simp

lemma putnam_1987_a6_digits_mem_fixedLength_three {k n : ℕ}
    (hn : n ∈ Finset.Ico (3 ^ k) (3 ^ (k + 1))) :
    Nat.digits 3 n ∈ List.fixedLengthDigits (by norm_num : 1 < 3) (k + 1) := by
  have h3 : 1 < 3 := by norm_num
  rw [List.mem_fixedLengthDigits_iff h3]
  rw [Finset.mem_Ico] at hn
  constructor
  · have hle : (Nat.digits 3 n).length ≤ k + 1 := (Nat.digits_length_le_iff h3 n).2 hn.2
    have hgt : k < (Nat.digits 3 n).length := (Nat.lt_digits_length_iff h3 n).2 hn.1
    omega
  · intro x hx
    exact Nat.digits_lt_base h3 hx

lemma putnam_1987_a6_digits_injOn_three_Ico (k : ℕ) :
    Set.InjOn (Nat.digits 3) (↑(Finset.Ico (3 ^ k) (3 ^ (k + 1))) : Set ℕ) := by
  intro m _ n _ h
  exact Nat.digits_inj_iff.mp h

lemma putnam_1987_a6_sum_Ico_digitWeight_le (x : ℝ) (hx0 : 0 ≤ x) (k : ℕ) :
    (∑ n ∈ Finset.Ico (3 ^ k) (3 ^ (k + 1)), x ^ ((Nat.digits 3 n).count 0)) ≤
      (x + 2) ^ (k + 1) := by
  have h3 : 1 < 3 := by norm_num
  let s := Finset.Ico (3 ^ k) (3 ^ (k + 1))
  let t := List.fixedLengthDigits h3 (k + 1)
  have hsum_image :
      (∑ L ∈ Finset.image (Nat.digits 3) s, x ^ (L.count 0)) =
        ∑ n ∈ s, x ^ ((Nat.digits 3 n).count 0) := by
    exact Finset.sum_image (s := s) (f := fun L : List ℕ => x ^ (L.count 0))
      (g := Nat.digits 3) (putnam_1987_a6_digits_injOn_three_Ico k)
  rw [← hsum_image]
  calc
    (∑ L ∈ Finset.image (Nat.digits 3) s, x ^ (L.count 0)) ≤
        ∑ L ∈ t, x ^ (L.count 0) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · rw [Finset.image_subset_iff]
        intro n hn
        exact putnam_1987_a6_digits_mem_fixedLength_three hn
      · intro L _ _
        exact pow_nonneg hx0 _
    _ = (x + 2) ^ (k + 1) :=
      putnam_1987_a6_sum_fixedLengthDigits_zeroWeight x (k + 1)

lemma putnam_1987_a6_sum_Ico_term_le (x : ℝ) (hx0 : 0 ≤ x) (k : ℕ) :
    (∑ n ∈ Finset.Ico (3 ^ k) (3 ^ (k + 1)),
        x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3)) ≤
      (x + 2) ^ (k + 1) / ((((3 ^ k : ℕ) : ℝ) ^ 3)) := by
  have hcpos : 0 < (((3 ^ k : ℕ) : ℝ) ^ 3) := by positivity
  calc
    (∑ n ∈ Finset.Ico (3 ^ k) (3 ^ (k + 1)),
        x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3)) ≤
      ∑ n ∈ Finset.Ico (3 ^ k) (3 ^ (k + 1)),
        x ^ ((Nat.digits 3 n).count 0) / ((((3 ^ k : ℕ) : ℝ) ^ 3)) := by
        refine Finset.sum_le_sum ?_
        intro n hn
        have hn_ge : (3 ^ k : ℕ) ≤ n := (Finset.mem_Ico.mp hn).1
        have hden : (((3 ^ k : ℕ) : ℝ) ^ 3) ≤ (n : ℝ) ^ 3 := by
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn_ge) 3
        exact div_le_div_of_nonneg_left (pow_nonneg hx0 _) hcpos hden
    _ = (∑ n ∈ Finset.Ico (3 ^ k) (3 ^ (k + 1)),
        x ^ ((Nat.digits 3 n).count 0)) / ((((3 ^ k : ℕ) : ℝ) ^ 3)) := by
        rw [Finset.sum_div]
    _ ≤ (x + 2) ^ (k + 1) / ((((3 ^ k : ℕ) : ℝ) ^ 3)) := by
        exact div_le_div_of_nonneg_right
          (putnam_1987_a6_sum_Ico_digitWeight_le x hx0 k) (le_of_lt hcpos)

lemma putnam_1987_a6_block_bound_eq_geometric (x : ℝ) (k : ℕ) :
    (x + 2) ^ (k + 1) / ((((3 ^ k : ℕ) : ℝ) ^ 3)) =
      (x + 2) * ((x + 2) / 27) ^ k := by
  norm_num [Nat.cast_pow]
  rw [← pow_mul]
  rw [show k * 3 = 3 * k by omega]
  rw [pow_mul]
  norm_num
  rw [show k + 1 = Nat.succ k by omega]
  rw [Nat.succ_eq_add_one]
  rw [_root_.pow_succ']
  rw [div_pow]
  field_simp [pow_ne_zero k (by norm_num : (27 : ℝ) ≠ 0)]

lemma putnam_1987_a6_sum_range_pow_three_eq (f : ℕ → ℝ) (K : ℕ) :
    (∑ n ∈ Finset.range (3 ^ K), f n) =
      f 0 + ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (3 ^ k) (3 ^ (k + 1)), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [show 3 ^ (K + 1) = 3 ^ K * 3 by rw [pow_succ]]
      have hle : 3 ^ K ≤ 3 ^ K * 3 :=
        Nat.le_mul_of_pos_right (3 ^ K) (by norm_num : 0 < 3)
      have hsplit := Finset.sum_range_add_sum_Ico f (m := 3 ^ K) (n := 3 ^ K * 3) hle
      rw [← hsplit]
      rw [ih]
      rw [Finset.sum_range_succ]
      ring_nf

lemma putnam_1987_a6_summable_digits_count_of_lt_25 {x : ℝ}
    (hxpos : 0 < x) (hxlt : x < 25) :
    Summable (fun n : ℕ => x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3)) := by
  have hx0 : 0 ≤ x := le_of_lt hxpos
  let r : ℝ := (x + 2) / 27
  have hr0 : 0 ≤ r := by positivity
  have hrlt : r < 1 := by
    dsimp [r]
    nlinarith
  have hgeom : Summable (fun k : ℕ => (x + 2) * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hrlt).mul_left (x + 2)
  refine summable_of_sum_range_le (c := ∑' k : ℕ, (x + 2) * r ^ k) (fun n => ?_) ?_
  · exact div_nonneg (pow_nonneg hx0 _) (pow_nonneg (Nat.cast_nonneg n) _)
  · intro N
    have hNle : N ≤ 3 ^ N :=
      le_of_lt (Nat.lt_pow_self (n := N) (a := 3) (by norm_num : 1 < 3))
    calc
      (∑ n ∈ Finset.range N, x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3)) ≤
          ∑ n ∈ Finset.range (3 ^ N),
            x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (by rwa [Finset.range_subset_range]) ?_
        intro n _ _
        exact div_nonneg (pow_nonneg hx0 _) (pow_nonneg (Nat.cast_nonneg n) _)
      _ = (fun n : ℕ => x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3)) 0 +
          ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ico (3 ^ k) (3 ^ (k + 1)),
            x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3) :=
        putnam_1987_a6_sum_range_pow_three_eq
          (fun n : ℕ => x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3)) N
      _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ico (3 ^ k) (3 ^ (k + 1)),
            x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3) := by simp
      _ ≤ ∑ k ∈ Finset.range N, (x + 2) * r ^ k := by
        refine Finset.sum_le_sum ?_
        intro k _
        calc
          (∑ n ∈ Finset.Ico (3 ^ k) (3 ^ (k + 1)),
            x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3)) ≤
              (x + 2) ^ (k + 1) / ((((3 ^ k : ℕ) : ℝ) ^ 3)) :=
            putnam_1987_a6_sum_Ico_term_le x hx0 k
          _ = (x + 2) * r ^ k := by
            simpa [r] using putnam_1987_a6_block_bound_eq_geometric x k
      _ ≤ ∑' k : ℕ, (x + 2) * r ^ k := by
        exact hgeom.sum_le_tsum (Finset.range N)
          (fun k _ => mul_nonneg (by linarith) (pow_nonneg hr0 _))

lemma putnam_1987_a6_half_denom_eq (k : ℕ) :
    ((((2 * 3 ^ k : ℕ) : ℝ) ^ 3)) = 8 * (27 : ℝ) ^ k := by
  norm_num [Nat.cast_mul, Nat.cast_pow]
  rw [mul_pow]
  norm_num
  rw [← pow_mul]
  rw [show k * 3 = 3 * k by omega]
  rw [pow_mul]
  norm_num

lemma putnam_1987_a6_lower_ge_one_eighth {x : ℝ} (hxge : 25 ≤ x) (k : ℕ) :
    (1 / 8 : ℝ) ≤ (x + 2) ^ k / ((((2 * 3 ^ k : ℕ) : ℝ) ^ 3)) := by
  have hx27 : (27 : ℝ) ≤ x + 2 := by linarith
  have hpow : (27 : ℝ) ^ k ≤ (x + 2) ^ k := pow_le_pow_left₀ (by norm_num) hx27 k
  calc
    (1 / 8 : ℝ) = (27 : ℝ) ^ k / (8 * (27 : ℝ) ^ k) := by
      field_simp [pow_ne_zero k (by norm_num : (27 : ℝ) ≠ 0)]
    _ ≤ (x + 2) ^ k / (8 * (27 : ℝ) ^ k) := by
      exact div_le_div_of_nonneg_right hpow (by positivity)
    _ = (x + 2) ^ k / ((((2 * 3 ^ k : ℕ) : ℝ) ^ 3)) := by
      rw [putnam_1987_a6_half_denom_eq]

lemma putnam_1987_a6_halfblock_sum_ge_one_eighth {x : ℝ}
    (hx0 : 0 ≤ x) (hxge : 25 ≤ x) (k : ℕ) :
    (1 / 8 : ℝ) ≤
      ∑ n ∈ Finset.Ico (3 ^ k) (2 * 3 ^ k),
        x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3) := by
  let C : ℝ := (((2 * 3 ^ k : ℕ) : ℝ) ^ 3)
  calc
    (1 / 8 : ℝ) ≤ (x + 2) ^ k / C := putnam_1987_a6_lower_ge_one_eighth hxge k
    _ = (∑ m ∈ Finset.range (3 ^ k), x ^ ((Nat.digitsAppend 3 k m).count 0)) / C := by
      rw [putnam_1987_a6_sum_range_digitsAppend_zeroWeight]
    _ = ∑ m ∈ Finset.range (3 ^ k), x ^ ((Nat.digitsAppend 3 k m).count 0) / C := by
      rw [Finset.sum_div]
    _ ≤ ∑ m ∈ Finset.range (3 ^ k),
          x ^ ((Nat.digits 3 (3 ^ k + m)).count 0) / (((3 ^ k + m : ℕ) : ℝ) ^ 3) := by
      refine Finset.sum_le_sum ?_
      intro m hm
      have hm_lt : m < 3 ^ k := Finset.mem_range.mp hm
      have hcount : (Nat.digits 3 (3 ^ k + m)).count 0 =
          (Nat.digitsAppend 3 k m).count 0 :=
        putnam_1987_a6_count_digits_three_pow_add k m hm_lt
      have hle_nat : 3 ^ k + m ≤ 2 * 3 ^ k := by omega
      have hden_le : (((3 ^ k + m : ℕ) : ℝ) ^ 3) ≤ C := by
        dsimp [C]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle_nat) 3
      have hden_pos : 0 < (((3 ^ k + m : ℕ) : ℝ) ^ 3) := by positivity
      rw [hcount]
      exact div_le_div_of_nonneg_left (pow_nonneg hx0 _) hden_pos hden_le
    _ = ∑ n ∈ Finset.Ico (3 ^ k) (2 * 3 ^ k),
          x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3) := by
      rw [Finset.sum_Ico_eq_sum_range]
      rw [show 2 * 3 ^ k - 3 ^ k = 3 ^ k by omega]

lemma putnam_1987_a6_not_summable_digits_count_of_ge_25 {x : ℝ} (hxge : 25 ≤ x) :
    ¬ Summable (fun n : ℕ => x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3)) := by
  intro hs
  have hx0 : 0 ≤ x := by linarith
  rcases (summable_iff_vanishing_norm.mp hs) (1 / 16) (by norm_num) with ⟨s, hs_small⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ n ∈ s, n < 3 ^ K := by
    by_cases hne : s.Nonempty
    · refine ⟨s.max' hne + 1, ?_⟩
      intro n hn
      have hnle : n ≤ s.max' hne := Finset.le_max' s n hn
      have hltpow : s.max' hne + 1 < 3 ^ (s.max' hne + 1) :=
        Nat.lt_pow_self (n := s.max' hne + 1) (a := 3) (by norm_num : 1 < 3)
      omega
    · refine ⟨0, ?_⟩
      intro n hn
      exact False.elim (hne ⟨n, hn⟩)
  let t := Finset.Ico (3 ^ K) (2 * 3 ^ K)
  have hdisj : Disjoint t s := by
    rw [Finset.disjoint_left]
    intro n hn hns
    have hlow : 3 ^ K ≤ n := (Finset.mem_Ico.mp hn).1
    have hhigh : n < 3 ^ K := hK n hns
    omega
  have hsmall := hs_small t hdisj
  have hblock : (1 / 8 : ℝ) ≤
      ∑ n ∈ t, x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3) := by
    exact putnam_1987_a6_halfblock_sum_ge_one_eighth hx0 hxge K
  have hnorm_ge : (1 / 8 : ℝ) ≤
      ‖∑ n ∈ t, x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3)‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hblock
    · exact le_trans (by norm_num) hblock
  linarith
/--
For each positive integer $n$, let $a(n)$ be the number of zeroes in the base $3$ representation of $n$. For which positive real numbers $x$ does the series
\[
\sum_{n=1}^\infty \frac{x^{a(n)}}{n^3}
\]
converge?
-/
theorem putnam_1987_a6
(a : ℕ → ℕ)
(ha : a = fun n ↦ {i | (digits 3 n).get i = 0}.ncard)
: ({x : ℝ | x > 0 ∧ Summable (fun n ↦ x ^ (a n) / (n ^ 3))} = putnam_1987_a6_solution) :=
by
  have hcount : ∀ n, a n = (Nat.digits 3 n).count 0 := by
    intro n
    rw [ha]
    exact putnam_1987_a6_zero_fin_ncard_eq_count (Nat.digits 3 n)
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxpos, hs⟩
    refine ⟨hxpos, ?_⟩
    by_contra hxlt
    have hxge : 25 ≤ x := le_of_not_gt hxlt
    have hs_count : Summable
        (fun n : ℕ => x ^ ((Nat.digits 3 n).count 0) / ((n : ℝ) ^ 3)) := by
      refine hs.congr ?_
      intro n
      rw [hcount n]
    exact putnam_1987_a6_not_summable_digits_count_of_ge_25 hxge hs_count
  · intro hx
    rcases hx with ⟨hxpos, hxlt⟩
    refine ⟨hxpos, ?_⟩
    have hs_count := putnam_1987_a6_summable_digits_count_of_lt_25 hxpos hxlt
    refine hs_count.congr ?_
    intro n
    rw [hcount n]
