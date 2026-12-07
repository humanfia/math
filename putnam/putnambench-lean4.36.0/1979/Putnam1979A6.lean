import Mathlib

open Set
open scoped BigOperators

private lemma grid_floor_bounds (M : ℕ) (x : ℝ) (hM : 0 < M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ⌊(M : ℝ) * x⌋₊ ≤ M ∧
      (⌊(M : ℝ) * x⌋₊ : ℝ) ≤ (M : ℝ) * x ∧
      (M : ℝ) * x < (⌊(M : ℝ) * x⌋₊ : ℝ) + 1 := by
  have hMx_nonneg : 0 ≤ (M : ℝ) * x := mul_nonneg (by positivity) hx0
  have hfloor_le : (⌊(M : ℝ) * x⌋₊ : ℝ) ≤ (M : ℝ) * x := Nat.floor_le hMx_nonneg
  have hlt : (M : ℝ) * x < (⌊(M : ℝ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ((M : ℝ) * x)
  have hMx_le : (M : ℝ) * x ≤ M := by
    calc
      (M : ℝ) * x ≤ (M : ℝ) * 1 := by gcongr
      _ = M := by ring
  have hleM : ⌊(M : ℝ) * x⌋₊ ≤ M := by
    exact_mod_cast hfloor_le.trans hMx_le
  exact ⟨hleM, hfloor_le, hlt⟩

private lemma recip_left_bound (M lo j : ℕ) (x : ℝ)
    (hM : 0 < M) (hlo : (lo : ℝ) ≤ (M : ℝ) * x) (hj : j < lo) :
    1 / |(j : ℝ) / M - x| ≤ (M : ℝ) / (lo - j : ℕ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hdpos_nat : 0 < lo - j := Nat.sub_pos_of_lt hj
  have hdpos : (0 : ℝ) < (lo - j : ℕ) := by exact_mod_cast hdpos_nat
  have hdist_pos : 0 < ((lo - j : ℕ) : ℝ) / M := div_pos hdpos hMpos
  have h_lower : ((lo - j : ℕ) : ℝ) / M ≤ |(j : ℝ) / M - x| := by
    have hle : ((lo - j : ℕ) : ℝ) / M ≤ x - (j : ℝ) / M := by
      rw [div_le_iff₀ hMpos]
      have hcalc : ((lo - j : ℕ) : ℝ) + j = (lo : ℝ) := by
        norm_num [Nat.cast_sub (Nat.le_of_lt hj)]
      have hmul : (x - (j : ℝ) / M) * (M : ℝ) = (M : ℝ) * x - j := by
        field_simp [hMpos.ne']
      linarith
    have hnonneg : 0 ≤ x - (j : ℝ) / M := hdist_pos.le.trans hle
    have habs : |(j : ℝ) / M - x| = x - (j : ℝ) / M := by
      have hnonpos : (j : ℝ) / M - x ≤ 0 := by
        have hneg : (j : ℝ) / M - x = -(x - (j : ℝ) / M) := by ring
        rw [hneg]
        exact neg_nonpos.mpr hnonneg
      rw [abs_of_nonpos hnonpos]
      have hneg : (j : ℝ) / M - x = -(x - (j : ℝ) / M) := by ring
      rw [hneg]
      ring
    simpa [habs] using hle
  calc
    1 / |(j : ℝ) / M - x| ≤ 1 / (((lo - j : ℕ) : ℝ) / M) := by
      exact one_div_le_one_div_of_le hdist_pos h_lower
    _ = (M : ℝ) / (lo - j : ℕ) := by
      field_simp [hMpos.ne', hdpos.ne']

private lemma recip_right_bound (M lo j : ℕ) (x : ℝ)
    (hM : 0 < M) (hlo : (M : ℝ) * x < (lo : ℝ) + 1) (hj : lo + 1 < j) :
    1 / |(j : ℝ) / M - x| ≤ (M : ℝ) / (j - (lo + 1) : ℕ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hdpos_nat : 0 < j - (lo + 1) := Nat.sub_pos_of_lt hj
  have hdpos : (0 : ℝ) < (j - (lo + 1) : ℕ) := by exact_mod_cast hdpos_nat
  have hdist_pos : 0 < ((j - (lo + 1) : ℕ) : ℝ) / M := div_pos hdpos hMpos
  have h_lower : ((j - (lo + 1) : ℕ) : ℝ) / M ≤ |(j : ℝ) / M - x| := by
    have hle : ((j - (lo + 1) : ℕ) : ℝ) / M ≤ (j : ℝ) / M - x := by
      rw [div_le_iff₀ hMpos]
      have hcalc : ((j - (lo + 1) : ℕ) : ℝ) + (lo + 1 : ℕ) = (j : ℝ) := by
        norm_num [Nat.cast_sub (Nat.le_of_lt hj)]
      have hmul : ((j : ℝ) / M - x) * (M : ℝ) = (j : ℝ) - (M : ℝ) * x := by
        field_simp [hMpos.ne']
      have hlo' : (M : ℝ) * x < (lo + 1 : ℕ) := by
        simpa using hlo
      linarith
    have hnonneg : 0 ≤ (j : ℝ) / M - x := hdist_pos.le.trans hle
    have habs : |(j : ℝ) / M - x| = (j : ℝ) / M - x := abs_of_nonneg hnonneg
    simpa [habs] using hle
  calc
    1 / |(j : ℝ) / M - x| ≤ 1 / (((j - (lo + 1) : ℕ) : ℝ) / M) := by
      exact one_div_le_one_div_of_le hdist_pos h_lower
    _ = (M : ℝ) / (j - (lo + 1) : ℕ) := by
      field_simp [hMpos.ne', hdpos.ne']

private lemma left_grid_sum_bound (M lo : ℕ) (hloM : lo ≤ M) :
    (∑ j ∈ (Finset.range (M + 1)).filter (fun j => j < lo),
        (M : ℝ) / (lo - j : ℕ)) ≤
      (M : ℝ) * ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℕ) := by
  have hfilter : (Finset.range (M + 1)).filter (fun j => j < lo) = Finset.range lo := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      exact h.2
    · intro hj
      constructor
      · omega
      · exact hj
  rw [hfilter]
  have hreflect :=
    Finset.sum_range_reflect (fun j => (M : ℝ) / (lo - j : ℕ)) lo
  rw [← hreflect]
  have hden :
      (∑ x ∈ Finset.range lo, (M : ℝ) / (lo - (lo - 1 - x) : ℕ)) =
        ∑ x ∈ Finset.range lo, (M : ℝ) * ((1 : ℝ) / (x + 1 : ℕ)) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hxlt : x < lo := Finset.mem_range.mp hx
    have hsub : lo - (lo - 1 - x) = x + 1 := by omega
    rw [hsub]
    ring
  rw [hden]
  rw [← Finset.mul_sum]
  gcongr

private lemma right_grid_sum_bound (M lo : ℕ) :
    (∑ j ∈ (Finset.range (M + 1)).filter (fun j => lo + 1 < j),
        (M : ℝ) / (j - (lo + 1) : ℕ)) ≤
      (M : ℝ) * ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℕ) := by
  let L := M - (lo + 1)
  have hbij :
      (∑ j ∈ (Finset.range (M + 1)).filter (fun j => lo + 1 < j),
          (M : ℝ) / (j - (lo + 1) : ℕ)) =
        ∑ k ∈ Finset.range L, (M : ℝ) * ((1 : ℝ) / (k + 1 : ℕ)) := by
    refine Finset.sum_bij (fun j _ => j - (lo + 2)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_range, L]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      change a - (lo + 2) = b - (lo + 2) at hab
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨lo + 2 + k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        constructor <;> omega
      · change lo + 2 + k - (lo + 2) = k
        omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hden : j - (lo + 1) = (j - (lo + 2)) + 1 := by omega
      rw [hden]
      ring
  rw [hbij]
  rw [← Finset.mul_sum]
  gcongr
  exact Nat.sub_le M (lo + 1)

private lemma grid_recip_sum_bound (M : ℕ) (x : ℝ)
    (hM : 0 < M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let lo := ⌊(M : ℝ) * x⌋₊
    (∑ j ∈ (Finset.range (M + 1)).filter (fun j => j ≠ lo ∧ j ≠ lo + 1),
        1 / |(j : ℝ) / M - x|) ≤
      2 * (M : ℝ) * ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℕ) := by
  intro lo
  have hfloor := grid_floor_bounds M x hM hx0 hx1
  have hloM : lo ≤ M := hfloor.1
  have hlo_lower : (lo : ℝ) ≤ (M : ℝ) * x := hfloor.2.1
  have hlo_upper : (M : ℝ) * x < (lo : ℝ) + 1 := hfloor.2.2
  let left := (Finset.range (M + 1)).filter (fun j => j < lo)
  let right := (Finset.range (M + 1)).filter (fun j => lo + 1 < j)
  have hsplit :
      (Finset.range (M + 1)).filter (fun j => j ≠ lo ∧ j ≠ lo + 1) =
        left ∪ right := by
    ext j
    simp only [left, right, Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    omega
  have hdisj : Disjoint left right := by
    rw [Finset.disjoint_left]
    intro j hjL hjR
    simp only [left, Finset.mem_filter] at hjL
    simp only [right, Finset.mem_filter] at hjR
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft_actual :
      (∑ j ∈ left, 1 / |(j : ℝ) / M - x|) ≤
        ∑ j ∈ left, (M : ℝ) / (lo - j : ℕ) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    simp only [left, Finset.mem_filter] at hj
    exact recip_left_bound M lo j x hM hlo_lower hj.2
  have hright_actual :
      (∑ j ∈ right, 1 / |(j : ℝ) / M - x|) ≤
        ∑ j ∈ right, (M : ℝ) / (j - (lo + 1) : ℕ) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    simp only [right, Finset.mem_filter] at hj
    exact recip_right_bound M lo j x hM hlo_upper hj.2
  have hleft_bound :
      (∑ j ∈ left, (M : ℝ) / (lo - j : ℕ)) ≤
        (M : ℝ) * ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℕ) := by
    simpa [left] using left_grid_sum_bound M lo hloM
  have hright_bound :
      (∑ j ∈ right, (M : ℝ) / (j - (lo + 1) : ℕ)) ≤
        (M : ℝ) * ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℕ) := by
    simpa [right] using right_grid_sum_bound M lo
  calc
    (∑ j ∈ left, 1 / |(j : ℝ) / M - x|) +
        (∑ j ∈ right, 1 / |(j : ℝ) / M - x|)
        ≤ (∑ j ∈ left, (M : ℝ) / (lo - j : ℕ)) +
          (∑ j ∈ right, (M : ℝ) / (j - (lo + 1) : ℕ)) := add_le_add hleft_actual hright_actual
    _ ≤ (M : ℝ) * ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℕ) +
          (M : ℝ) * ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℕ) :=
        add_le_add hleft_bound hright_bound
    _ = 2 * (M : ℝ) * ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℕ) := by ring

private lemma sum_range_two_mul_recip_add (a n : ℕ) :
    (∑ k ∈ Finset.range (2 * n), (1 : ℝ) / (a + k + 1 : ℕ)) =
      (∑ i ∈ Finset.range n, (1 : ℝ) / (a + 2 * i + 1 : ℕ)) +
        ∑ i ∈ Finset.range n, (1 : ℝ) / (a + (2 * i + 1) + 1 : ℕ) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (2 * n))
      (p := fun k => Even k) (f := fun k => (1 : ℝ) / (a + k + 1 : ℕ))]
  refine congrArg₂ (· + ·) ?_ ?_
  · symm
    refine Finset.sum_bij (fun i _ => 2 * i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · have hi' := Finset.mem_range.mp hi
        omega
      · exact ⟨i, by omega⟩
    · intro i hi j hj hij
      change 2 * i = 2 * j at hij
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk.2 with ⟨i, rfl⟩
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · change 2 * i = i + i
        omega
    · intro i hi
      congr 3

  · symm
    refine Finset.sum_bij (fun i _ => 2 * i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · have hi' := Finset.mem_range.mp hi
        omega
      · exact Nat.not_even_iff_odd.mpr ⟨i, by omega⟩
    · intro i hi j hj hij
      change 2 * i + 1 = 2 * j + 1 at hij
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rcases Nat.not_even_iff_odd.mp hk.2 with ⟨i, hi⟩
      subst k
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · rfl
    · intro i hi
      congr 3

private lemma sum_range_two_mul_recip (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n), (1 : ℝ) / (k + 1 : ℕ)) =
      (∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1 : ℕ)) +
        ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 2 : ℕ) := by
  calc
    (∑ k ∈ Finset.range (2 * n), (1 : ℝ) / (k + 1 : ℕ)) =
        (∑ i ∈ Finset.range n, (1 : ℝ) / (0 + 2 * i + 1 : ℕ)) +
          ∑ i ∈ Finset.range n, (1 : ℝ) / (0 + (2 * i + 1) + 1 : ℕ) := by
      simpa using (sum_range_two_mul_recip_add 0 n)
    _ = (∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1 : ℕ)) +
        ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 2 : ℕ) := by
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl ?_
        intro i hi
        simp
      · refine Finset.sum_congr rfl ?_
        intro i hi
        have hden : 0 + (2 * i + 1) + 1 = 2 * i + 2 := by omega
        rw [hden]

private lemma tail_pair_bound (n i : ℕ) :
    (n : ℝ) *
        ((1 : ℝ) / (2 * n + 2 * i + 1 : ℕ) +
          (1 : ℝ) / (2 * n + 2 * i + 2 : ℕ)) ≤
      (n + 1 : ℝ) / (n + i + 1 : ℕ) := by
  have h1 : (0 : ℝ) < (2 * n + 2 * i + 1 : ℕ) := by positivity
  have h2 : (0 : ℝ) < (2 * n + 2 * i + 2 : ℕ) := by positivity
  have h3 : (0 : ℝ) < (n + i + 1 : ℕ) := by positivity
  field_simp [h1.ne', h2.ne', h3.ne']
  norm_num [Nat.cast_add, Nat.cast_mul] at *
  ring_nf
  nlinarith

private lemma harmonic_grid_compare (n : ℕ) :
    (n : ℝ) * (∑ k ∈ Finset.range (4 * n), (1 : ℝ) / (k + 1 : ℕ)) ≤
      (2 * n + 1 : ℝ) * ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1 : ℕ) := by
  let odd : ℝ := ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1 : ℕ)
  let even : ℝ := ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 2 : ℕ)
  let mid : ℝ := ∑ i ∈ Finset.range n, (1 : ℝ) / (n + i + 1 : ℕ)
  let tail : ℝ :=
    ∑ i ∈ Finset.range n,
      ((1 : ℝ) / (2 * n + 2 * i + 1 : ℕ) +
        (1 : ℝ) / (2 * n + 2 * i + 2 : ℕ))
  have htail_split :
      (∑ k ∈ Finset.range (2 * n), (1 : ℝ) / (2 * n + k + 1 : ℕ)) = tail := by
    rw [sum_range_two_mul_recip_add (2 * n) n]
    dsimp [tail]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    congr 2
  have hH4 :
      (∑ k ∈ Finset.range (4 * n), (1 : ℝ) / (k + 1 : ℕ)) = odd + even + tail := by
    have h4 : 4 * n = 2 * n + 2 * n := by omega
    rw [h4, Finset.sum_range_add]
    rw [sum_range_two_mul_recip n, htail_split]
  have hblock :
      (∑ k ∈ Finset.range (2 * n), (1 : ℝ) / (k + 1 : ℕ)) =
        (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1 : ℕ)) + mid := by
    have h2 : 2 * n = n + n := by omega
    rw [h2, Finset.sum_range_add]
  have hA_even :
      (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1 : ℕ)) = 2 * even := by
    dsimp [even]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h1 : (0 : ℝ) < (i + 1 : ℕ) := by positivity
    have h2 : (0 : ℝ) < (2 * i + 2 : ℕ) := by positivity
    field_simp [h1.ne', h2.ne']
    norm_num [Nat.cast_add, Nat.cast_mul]
    ring
  have hparity :
      (∑ k ∈ Finset.range (2 * n), (1 : ℝ) / (k + 1 : ℕ)) = odd + even := by
    rw [sum_range_two_mul_recip n]
  have hodd : odd = even + mid := by
    nlinarith
  have htail_bound : (n : ℝ) * tail ≤ (n + 1 : ℝ) * mid := by
    dsimp [tail, mid]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hi
    simpa [div_eq_mul_inv] using tail_pair_bound n i
  have heven_nonneg : 0 ≤ even := by
    dsimp [even]
    positivity
  calc
    (n : ℝ) * (∑ k ∈ Finset.range (4 * n), (1 : ℝ) / (k + 1 : ℕ))
        = (n : ℝ) * (odd + even + tail) := by rw [hH4]
    _ = (n : ℝ) * odd + (n : ℝ) * even + (n : ℝ) * tail := by ring
    _ ≤ (n : ℝ) * odd + (n : ℝ) * even + (n + 1 : ℝ) * mid := by
      gcongr
    _ ≤ (n : ℝ) * odd + (n + 1 : ℝ) * (even + mid) := by
      nlinarith
    _ = (2 * n + 1 : ℝ) * odd := by
      rw [hodd]
      ring

/--
For all $i \in \{0, 1, \dots, n - 1\}$, let $p_i \in [0, 1]$. Prove that there exists some $x \in [0, 1]$ such that $$\sum_{i = 0}^{n - 1} \frac{1}{|x - p_i|} \le 8n\left(\sum_{i = 0}^{n-1} \frac{1}{2i + 1}\right).$$
-/
theorem putnam_1979_a6
(n : ℕ)
(p : ℕ → ℝ)
(hp : ∀ i ∈ Finset.range n, p i ∈ Icc 0 1)
: ∃ x ∈ Icc 0 1, (∀ i ∈ Finset.range n, x ≠ p i) ∧ ∑ i ∈ Finset.range n, 1/|x - p i| ≤ 8*n*∑ i ∈ Finset.range n, (1 : ℝ)/(2*i + 1) := by
  classical
  by_cases hn0 : n = 0
  · subst n
    refine ⟨0, by simp, ?_⟩
    simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    let M : ℕ := 4 * n
    have hMpos_nat : 0 < M := by
      dsimp [M]
      omega
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hMpos_nat
    let lo : ℕ → ℕ := fun i => ⌊(M : ℝ) * p i⌋₊
    let bad : Finset ℕ :=
      (Finset.range n).image (fun i => lo i) ∪
        (Finset.range n).image (fun i => lo i + 1)
    let good : Finset ℕ := Finset.range (M + 1) \ bad
    let odd : ℝ := ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1 : ℕ)
    let gridH : ℝ := ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℕ)
    let B : ℝ := 8 * (n : ℝ) * odd
    have hbad_card : bad.card ≤ 2 * n := by
      dsimp [bad]
      calc
        ((Finset.range n).image (fun i => lo i) ∪
            (Finset.range n).image (fun i => lo i + 1)).card ≤
            ((Finset.range n).image (fun i => lo i)).card +
            ((Finset.range n).image (fun i => lo i + 1)).card := Finset.card_union_le _ _
        _ ≤ n + n := by
          apply add_le_add
          · simpa using (Finset.card_image_le (s := Finset.range n) (f := fun i => lo i))
          · simpa using (Finset.card_image_le (s := Finset.range n) (f := fun i => lo i + 1))
        _ = 2 * n := by omega
    have hgood_card : 2 * n + 1 ≤ good.card := by
      have hsdiff := Finset.le_card_sdiff bad (Finset.range (M + 1))
      have hcard : (Finset.range (M + 1)).card = M + 1 := Finset.card_range (M + 1)
      have hpre : 2 * n + 1 ≤ (Finset.range (M + 1)).card - bad.card := by
        rw [hcard]
        dsimp [M] at *
        omega
      exact le_trans hpre hsdiff
    have hgood_nonempty : good.Nonempty := by
      exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) hgood_card)
    have hgood_subset (i : ℕ) (hi : i ∈ Finset.range n) :
        good ⊆ (Finset.range (M + 1)).filter (fun j => j ≠ lo i ∧ j ≠ lo i + 1) := by
      intro j hj
      simp only [good, Finset.mem_sdiff] at hj
      simp only [Finset.mem_filter]
      refine ⟨hj.1, ?_⟩
      constructor
      · intro hji
        apply hj.2
        simp only [bad, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨i, hi, hji.symm⟩
      · intro hji
        apply hj.2
        simp only [bad, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨i, hi, hji.symm⟩
    have hinner (i : ℕ) (hi : i ∈ Finset.range n) :
        (∑ j ∈ good, 1 / |(j : ℝ) / M - p i|) ≤ 2 * (M : ℝ) * gridH := by
      have hpi := hp i hi
      have hsubset := hgood_subset i hi
      have hsubsum :
          (∑ j ∈ good, 1 / |(j : ℝ) / M - p i|) ≤
            ∑ j ∈ (Finset.range (M + 1)).filter (fun j => j ≠ lo i ∧ j ≠ lo i + 1),
              1 / |(j : ℝ) / M - p i| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
        intro j hjbig hjgood
        positivity
      exact hsubsum.trans (by
        dsimp [gridH, lo]
        exact grid_recip_sum_bound M (p i) hMpos_nat hpi.1 hpi.2)
    have htotal :
        (∑ j ∈ good, ∑ i ∈ Finset.range n, 1 / |(j : ℝ) / M - p i|) ≤
          good.card * B := by
      calc
        (∑ j ∈ good, ∑ i ∈ Finset.range n, 1 / |(j : ℝ) / M - p i|)
            = ∑ i ∈ Finset.range n, ∑ j ∈ good, 1 / |(j : ℝ) / M - p i| := by
              rw [Finset.sum_comm]
        _ ≤ ∑ i ∈ Finset.range n, 2 * (M : ℝ) * gridH := by
              exact Finset.sum_le_sum hinner
        _ = (n : ℝ) * (2 * (M : ℝ) * gridH) := by
              simp
        _ = 8 * (n : ℝ) * ((n : ℝ) * gridH) := by
              dsimp [M]
              norm_num [Nat.cast_mul] at *
              ring_nf
        _ ≤ 8 * (n : ℝ) * ((2 * n + 1 : ℝ) * odd) := by
              have hc := harmonic_grid_compare n
              have hc' : (n : ℝ) * gridH ≤ (2 * n + 1 : ℝ) * odd := by
                dsimp [gridH, odd, M]
                simpa using hc
              nlinarith [show 0 ≤ (8 : ℝ) * n by positivity, hc']
        _ ≤ good.card * B := by
              dsimp [B]
              have hgc : (2 * n + 1 : ℝ) ≤ good.card := by exact_mod_cast hgood_card
              have hodd_nonneg : 0 ≤ odd := by
                dsimp [odd]
                positivity
              nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * n) hodd_nonneg, hgc]
    have hsum_const :
        (∑ j ∈ good, B) = good.card * B := by
      simp
    have hchoose :
        ∃ j ∈ good, (∑ i ∈ Finset.range n, 1 / |(j : ℝ) / M - p i|) ≤ B := by
      have := Finset.exists_le_of_sum_le (s := good)
        (f := fun j : ℕ => ∑ i ∈ Finset.range n, 1 / |(j : ℝ) / M - p i|)
        (g := fun _ : ℕ => B) hgood_nonempty ?_
      · simpa using this
      · simpa [hsum_const] using htotal
    rcases hchoose with ⟨j, hjgood, hjle⟩
    have hjgood_sdiff : j ∈ Finset.range (M + 1) \ bad := by
      simpa [good] using hjgood
    refine ⟨(j : ℝ) / M, ?_, ?_, ?_⟩
    · have hjrange : j ∈ Finset.range (M + 1) := by
        exact (Finset.mem_sdiff.mp hjgood_sdiff).1
      have hjleM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjrange)
      constructor
      · positivity
      · have hjleM' : (j : ℝ) ≤ M := by exact_mod_cast hjleM
        rw [div_le_iff₀ hMpos]
        simpa using hjleM'
    · intro i hi hxp
      have hjnotbad : j ∉ bad := (Finset.mem_sdiff.mp hjgood_sdiff).2
      have hMp : (M : ℝ) * p i = j := by
        rw [← hxp]
        field_simp [hMpos.ne']
      have hloeq : lo i = j := by
        dsimp [lo]
        rw [hMp]
        simp
      apply hjnotbad
      simp only [bad, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨i, hi, hloeq⟩
    · dsimp [B, odd] at hjle
      simpa [abs_sub_comm] using hjle
