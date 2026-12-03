import Mathlib

open Function Set
open scoped BigOperators

private def putnam_2013_a3_poly (n : ℕ) (a : Set.Icc 0 n → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Set.Icc 0 n, a i * y ^ i.1

private lemma putnam_2013_a3_poly_continuous (n : ℕ) (a : Set.Icc 0 n → ℝ) :
    Continuous (putnam_2013_a3_poly n a) := by
  unfold putnam_2013_a3_poly
  exact continuous_finset_sum Finset.univ (by
    intro i _
    exact continuous_const.mul (continuous_id.pow i.1))

private lemma putnam_2013_a3_pow_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {k : ℕ} (hk : k ≠ 0) : x ^ k ∈ Set.Ioo (0 : ℝ) 1 := by
  exact ⟨pow_pos hx0 k, pow_lt_one₀ hx0.le hx1 hk⟩

private lemma putnam_2013_a3_weighted_eq_sum
    (n : ℕ) (a : Set.Icc 0 n → ℝ) (x : ℝ) (k : ℕ) :
    x ^ k * putnam_2013_a3_poly n a (x ^ k) =
      ∑ i : Set.Icc 0 n, a i * (x ^ (i.1 + 1)) ^ k := by
  unfold putnam_2013_a3_poly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private lemma putnam_2013_a3_geometric_summable
    (n : ℕ) (a : Set.Icc 0 n → ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∀ i ∈ (Finset.univ : Finset (Set.Icc 0 n)),
      Summable fun k : ℕ => a i * (x ^ (i.1 + 1)) ^ k := by
  intro i _
  have hpow_nonneg : 0 ≤ x ^ (i.1 + 1) := pow_nonneg hx0 _
  have hpow_lt : x ^ (i.1 + 1) < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  exact (summable_geometric_of_lt_one hpow_nonneg hpow_lt).mul_left (a i)

private lemma putnam_2013_a3_summable_weighted
    (n : ℕ) (a : Set.Icc 0 n → ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun k : ℕ => x ^ k * putnam_2013_a3_poly n a (x ^ k) := by
  classical
  have hsum : Summable fun k : ℕ =>
      ∑ i : Set.Icc 0 n, a i * (x ^ (i.1 + 1)) ^ k := by
    simpa using
      (summable_sum
        (s := (Finset.univ : Finset (Set.Icc 0 n)))
        (f := fun i k => a i * (x ^ (i.1 + 1)) ^ k)
        (putnam_2013_a3_geometric_summable n a hx0 hx1))
  exact hsum.congr fun k => (putnam_2013_a3_weighted_eq_sum n a x k).symm

private lemma putnam_2013_a3_weighted_tsum
    (n : ℕ) (a : Set.Icc 0 n → ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑' k : ℕ, x ^ k * putnam_2013_a3_poly n a (x ^ k)) =
      ∑ i : Set.Icc 0 n, a i / (1 - x ^ (i.1 + 1)) := by
  classical
  have hterm : ∀ i ∈ (Finset.univ : Finset (Set.Icc 0 n)),
      Summable fun k : ℕ => a i * (x ^ (i.1 + 1)) ^ k :=
    putnam_2013_a3_geometric_summable n a hx0 hx1
  calc
    (∑' k : ℕ, x ^ k * putnam_2013_a3_poly n a (x ^ k))
        = ∑' k : ℕ, ∑ i : Set.Icc 0 n, a i * (x ^ (i.1 + 1)) ^ k := by
            apply tsum_congr
            intro k
            exact putnam_2013_a3_weighted_eq_sum n a x k
    _ = ∑ i : Set.Icc 0 n, ∑' k : ℕ, a i * (x ^ (i.1 + 1)) ^ k := by
            simpa using
              (Summable.tsum_finsetSum
                (s := (Finset.univ : Finset (Set.Icc 0 n)))
                (f := fun i k => a i * (x ^ (i.1 + 1)) ^ k) hterm)
    _ = ∑ i : Set.Icc 0 n, a i / (1 - x ^ (i.1 + 1)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            have hpow_nonneg : 0 ≤ x ^ (i.1 + 1) := pow_nonneg hx0 _
            have hpow_lt : x ^ (i.1 + 1) < 1 :=
              pow_lt_one₀ hx0 hx1 (by omega)
            rw [tsum_mul_left, tsum_geometric_of_lt_one hpow_nonneg hpow_lt]
            ring

private lemma putnam_2013_a3_sign_on_Ioo {p : ℝ → ℝ} (hp : Continuous p)
    (hno : ¬ ∃ y : ℝ, y ∈ Set.Ioo (0 : ℝ) 1 ∧ p y = 0) :
    (∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < p y) ∨
      (∀ y ∈ Set.Ioo (0 : ℝ) 1, p y < 0) := by
  classical
  let c : ℝ := 1 / 2
  have hc : c ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [c]
  have hpc_ne : p c ≠ 0 := by
    intro hpc
    exact hno ⟨c, hc, hpc⟩
  rcases lt_or_gt_of_ne hpc_ne.symm with hpc_pos | hpc_neg
  · left
    intro y hy
    have hpy_ne : p y ≠ 0 := by
      intro hpy
      exact hno ⟨y, hy, hpy⟩
    rcases lt_or_gt_of_ne hpy_ne.symm with hpy_pos | hpy_neg
    · exact hpy_pos
    · exfalso
      have hzero : (0 : ℝ) ∈ Set.Icc (p y) (p c) :=
        ⟨le_of_lt hpy_neg, le_of_lt hpc_pos⟩
      rcases (isPreconnected_Ioo.intermediate_value hy hc hp.continuousOn hzero) with
        ⟨z, hz, hpz⟩
      exact hno ⟨z, hz, hpz⟩
  · right
    intro y hy
    have hpy_ne : p y ≠ 0 := by
      intro hpy
      exact hno ⟨y, hy, hpy⟩
    rcases lt_or_gt_of_ne hpy_ne.symm with hpy_pos | hpy_neg
    · exfalso
      have hzero : (0 : ℝ) ∈ Set.Icc (p c) (p y) :=
        ⟨le_of_lt hpc_neg, le_of_lt hpy_pos⟩
      rcases (isPreconnected_Ioo.intermediate_value hc hy hp.continuousOn hzero) with
        ⟨z, hz, hpz⟩
      exact hno ⟨z, hz, hpz⟩
    · exact hpy_neg

private lemma putnam_2013_a3_endpoint_nonneg_of_pos {p : ℝ → ℝ} (hp : Continuous p)
    (hno : ¬ ∃ y : ℝ, y ∈ Set.Ioo (0 : ℝ) 1 ∧ p y = 0)
    (hpos : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < p y) : 0 ≤ p 1 := by
  by_contra h
  have hp1_neg : p 1 < 0 := lt_of_not_ge h
  let c : ℝ := 1 / 2
  have hc : c ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [c]
  have hzero : (0 : ℝ) ∈ Set.Ioo (p 1) (p c) :=
    ⟨hp1_neg, hpos c hc⟩
  have hc1 : c ≤ 1 := by norm_num [c]
  rcases (intermediate_value_Ioo' hc1 (hp.continuousOn) hzero) with ⟨z, hz, hpz⟩
  have hz01 : z ∈ Set.Ioo (0 : ℝ) 1 := by
    exact ⟨lt_trans (by norm_num [c] : (0 : ℝ) < c) hz.1, hz.2⟩
  exact hno ⟨z, hz01, hpz⟩

private lemma putnam_2013_a3_endpoint_nonpos_of_neg {p : ℝ → ℝ} (hp : Continuous p)
    (hno : ¬ ∃ y : ℝ, y ∈ Set.Ioo (0 : ℝ) 1 ∧ p y = 0)
    (hneg : ∀ y ∈ Set.Ioo (0 : ℝ) 1, p y < 0) : p 1 ≤ 0 := by
  by_contra h
  have hp1_pos : 0 < p 1 := lt_of_not_ge h
  let c : ℝ := 1 / 2
  have hc : c ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [c]
  have hzero : (0 : ℝ) ∈ Set.Ioo (p c) (p 1) :=
    ⟨hneg c hc, hp1_pos⟩
  have hc1 : c ≤ 1 := by norm_num [c]
  rcases (intermediate_value_Ioo hc1 (hp.continuousOn) hzero) with ⟨z, hz, hpz⟩
  have hz01 : z ∈ Set.Ioo (0 : ℝ) 1 := by
    exact ⟨lt_trans (by norm_num [c] : (0 : ℝ) < c) hz.1, hz.2⟩
  exact hno ⟨z, hz01, hpz⟩

private lemma putnam_2013_a3_weighted_tsum_pos {p : ℝ → ℝ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hs : Summable fun k : ℕ => x ^ k * p (x ^ k))
    (hp1 : 0 ≤ p 1) (hpos : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < p y) :
    0 < ∑' k : ℕ, x ^ k * p (x ^ k) := by
  refine hs.tsum_pos ?nonneg 1 ?positive
  · intro k
    by_cases hk : k = 0
    · subst k
      simpa using hp1
    · exact mul_nonneg (pow_nonneg hx0.le k)
        (le_of_lt (hpos (x ^ k) (putnam_2013_a3_pow_mem_Ioo hx0 hx1 hk)))
  · have hxmem : x ^ 1 ∈ Set.Ioo (0 : ℝ) 1 :=
      putnam_2013_a3_pow_mem_Ioo hx0 hx1 (by norm_num)
    simpa using mul_pos (pow_pos hx0 1) (hpos (x ^ 1) hxmem)

private lemma putnam_2013_a3_weighted_tsum_neg {p : ℝ → ℝ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hs : Summable fun k : ℕ => x ^ k * p (x ^ k))
    (hp1 : p 1 ≤ 0) (hneg : ∀ y ∈ Set.Ioo (0 : ℝ) 1, p y < 0) :
    (∑' k : ℕ, x ^ k * p (x ^ k)) < 0 := by
  have hsneg : Summable fun k : ℕ => -(x ^ k * p (x ^ k)) := hs.neg
  have hposneg : 0 < ∑' k : ℕ, -(x ^ k * p (x ^ k)) := by
    refine hsneg.tsum_pos ?nonneg 1 ?positive
    · intro k
      by_cases hk : k = 0
      · subst k
        simpa using (neg_nonneg.mpr hp1)
      · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (pow_nonneg hx0.le k)
          (le_of_lt (hneg (x ^ k) (putnam_2013_a3_pow_mem_Ioo hx0 hx1 hk))))
    · have hxmem : x ^ 1 ∈ Set.Ioo (0 : ℝ) 1 :=
        putnam_2013_a3_pow_mem_Ioo hx0 hx1 (by norm_num)
      have hterm : x ^ 1 * p (x ^ 1) < 0 :=
        mul_neg_of_pos_of_neg (pow_pos hx0 1) (hneg (x ^ 1) hxmem)
      simpa using (neg_pos.mpr hterm)
  rw [tsum_neg] at hposneg
  linarith

/-
The copied PutnamBench formal statement below uses `1 - x ^ (i.1 + 1)`.
The prose docstring is preserved verbatim from the benchmark skeleton.
-/

/--
Suppose that the real numbers \( a_0, a_1, \ldots, a_n \) and \( x \), with \( 0 < x < 1 \), satisfy $ \frac{a_0}{1-x} + \frac{a_1}{(1-x)^2} + \cdots + \frac{a_n}{(1-x)^{n+1}} = 0. $ Prove that there exists a real number \( y \) with \( 0 < y < 1 \) such that $ a_0 + a_1y + \cdots + a_ny^n = 0. $.
-/
theorem putnam_2013_a3
(n : ℕ)
(a : Set.Icc 0 n → ℝ)
(x : ℝ)
(hx : 0 < x ∧ x < 1)
(hsum : (∑ i : Set.Icc 0 n, a i / (1 - x ^ (i.1 + 1))) = 0)
: ∃ y : ℝ, 0 < y ∧ y < 1 ∧ (∑ i : Set.Icc 0 n, a i * y ^ i.1) = 0 :=
by
  classical
  let p : ℝ → ℝ := putnam_2013_a3_poly n a
  have hpcont : Continuous p := putnam_2013_a3_poly_continuous n a
  by_contra hno
  have hno' : ¬ ∃ y : ℝ, y ∈ Set.Ioo (0 : ℝ) 1 ∧ p y = 0 := by
    intro h
    rcases h with ⟨y, hy, hpy⟩
    exact hno ⟨y, hy.1, hy.2, by simpa [p, putnam_2013_a3_poly] using hpy⟩
  have hweighted_zero :
      (∑' k : ℕ, x ^ k * p (x ^ k)) = 0 := by
    calc
      (∑' k : ℕ, x ^ k * p (x ^ k))
          = ∑ i : Set.Icc 0 n, a i / (1 - x ^ (i.1 + 1)) := by
              simpa [p] using
                (putnam_2013_a3_weighted_tsum n a hx.1.le hx.2)
      _ = 0 := hsum
  have hsummable : Summable fun k : ℕ => x ^ k * p (x ^ k) := by
    simpa [p] using putnam_2013_a3_summable_weighted n a hx.1.le hx.2
  rcases putnam_2013_a3_sign_on_Ioo hpcont hno' with hpos | hneg
  · have hp1 : 0 ≤ p 1 := putnam_2013_a3_endpoint_nonneg_of_pos hpcont hno' hpos
    have htsum_pos := putnam_2013_a3_weighted_tsum_pos hx.1 hx.2 hsummable hp1 hpos
    linarith
  · have hp1 : p 1 ≤ 0 := putnam_2013_a3_endpoint_nonpos_of_neg hpcont hno' hneg
    have htsum_neg := putnam_2013_a3_weighted_tsum_neg hx.1 hx.2 hsummable hp1 hneg
    linarith
