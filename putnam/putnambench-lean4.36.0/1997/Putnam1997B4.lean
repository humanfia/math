import Mathlib

open Filter Topology Bornology Set Polynomial

private lemma putnam_1997_b4_le_floor_two_mul_div_three_iff (k i : ℕ) :
    i ≤ ⌊2 * (k : ℚ) / 3⌋₊ ↔ 3 * i ≤ 2 * k := by
  constructor
  · intro hi
    have hfloor_le : (⌊2 * (k : ℚ) / 3⌋₊ : ℚ) ≤ 2 * (k : ℚ) / 3 := by
      exact Nat.floor_le (by positivity : 0 ≤ 2 * (k : ℚ) / 3)
    have hiq : (i : ℚ) ≤ 2 * (k : ℚ) / 3 := by
      exact (Nat.cast_le.mpr hi).trans hfloor_le
    have hq : (3 * i : ℚ) ≤ 2 * (k : ℚ) := by nlinarith
    exact_mod_cast hq
  · intro hi
    apply Nat.le_floor
    have hq : (3 * i : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast hi
    nlinarith

private lemma putnam_1997_b4_natDegree_trinomial_pos_le_two :
    (1 + X + X^2 : ℤ[X]).natDegree ≤ 2 := by
  have h1 : (1 + X : ℤ[X]).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le (1 : ℤ[X]) X).trans
    simp
  apply (Polynomial.natDegree_add_le (1 + X : ℤ[X]) (X^2)).trans
  rw [Nat.max_le]
  constructor
  · omega
  · simp

private lemma putnam_1997_b4_coeff_trinomial_pos_eq_zero_of_two_mul_lt
    (m n : ℕ) (h : 2 * m < n) :
    ((1 + X + X^2 : ℤ[X])^m).coeff n = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hpow : ((1 + X + X^2 : ℤ[X])^m).natDegree ≤
      m * (1 + X + X^2 : ℤ[X]).natDegree := Polynomial.natDegree_pow_le
  have hdeg : m * (1 + X + X^2 : ℤ[X]).natDegree ≤ m * 2 :=
    Nat.mul_le_mul_left m putnam_1997_b4_natDegree_trinomial_pos_le_two
  omega

private lemma putnam_1997_b4_sum_cutoff_eq_range (k : ℕ) :
    (∑ i ∈ Finset.Iic ⌊2 * (k : ℚ) / 3⌋₊,
        (-1 : ℤ)^i * ((1 + X + X^2 : ℤ[X])^(k - i)).coeff i) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ)^i * ((1 + X + X^2 : ℤ[X])^(k - i)).coeff i := by
  apply Finset.sum_subset
  · intro i hi
    rw [Finset.mem_range]
    rw [Finset.mem_Iic] at hi
    have h3 : 3 * i ≤ 2 * k :=
      (putnam_1997_b4_le_floor_two_mul_div_three_iff k i).1 hi
    omega
  · intro i hir hiI
    rw [Finset.mem_range] at hir
    rw [Finset.mem_Iic] at hiI
    have hnot3 : ¬ 3 * i ≤ 2 * k := by
      intro h3
      exact hiI ((putnam_1997_b4_le_floor_two_mul_div_three_iff k i).2 h3)
    have hgt3 : 2 * k < 3 * i := Nat.lt_of_not_ge hnot3
    have hik : i ≤ k := by omega
    have hdeg : 2 * (k - i) < i := by omega
    rw [putnam_1997_b4_coeff_trinomial_pos_eq_zero_of_two_mul_lt (k - i) i hdeg]
    simp

private lemma putnam_1997_b4_pow_neg_X (m : ℕ) :
    (-X : ℤ[X]) ^ m = Polynomial.C ((-1 : ℤ)^m) * X ^ m := by
  have hneg : (-X : ℤ[X]) = (Polynomial.C (-1 : ℤ)) * X := by simp
  rw [hneg, mul_pow]
  simp

private lemma putnam_1997_b4_coeff_comp_neg_X_monomial (m n : ℕ) (a : ℤ) :
    ((Polynomial.C a * X ^ m : ℤ[X]).comp (-X)).coeff n =
      (-1 : ℤ)^n * (Polynomial.C a * X ^ m : ℤ[X]).coeff n := by
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [putnam_1997_b4_pow_neg_X m]
  have hpoly : (Polynomial.C a * (Polynomial.C ((-1 : ℤ)^m) * X ^ m) : ℤ[X]) =
      Polynomial.C (a * (-1 : ℤ)^m) * X ^ m := by
    rw [← mul_assoc, ← Polynomial.C_mul]
  rw [hpoly]
  by_cases hnm : n = m
  · subst n
    rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    ring
  · rw [Polynomial.coeff_C_mul_X_pow, if_neg hnm]
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hnm]
    simp

private lemma putnam_1997_b4_coeff_comp_neg_X (p : ℤ[X]) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1 : ℤ)^n * p.coeff n := by
  induction p using Polynomial.induction_on with
  | C a =>
      rw [Polynomial.C_comp]
      by_cases hn : n = 0
      · subst n
        simp
      · rw [Polynomial.coeff_C, if_neg hn]
        simp
  | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add]
      ring
  | monomial m a hm =>
      exact putnam_1997_b4_coeff_comp_neg_X_monomial (m + 1) n a

private lemma putnam_1997_b4_signed_trinomial_coeff (m n : ℕ) :
    ((1 - X + X^2 : ℤ[X])^m).coeff n =
      (-1 : ℤ)^n * ((1 + X + X^2 : ℤ[X])^m).coeff n := by
  have hbase : ((1 - X + X^2 : ℤ[X]) = (1 + X + X^2 : ℤ[X]).comp (-X)) := by
    simp [Polynomial.add_comp, Polynomial.pow_comp]
    ring
  rw [hbase, ← Polynomial.pow_comp]
  exact putnam_1997_b4_coeff_comp_neg_X ((1 + X + X^2 : ℤ[X])^m) n

private noncomputable abbrev putnam_1997_b4_Q : ℤ[X] :=
  X * (1 - X + X^2)

private noncomputable abbrev putnam_1997_b4_G (k : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (k + 1), putnam_1997_b4_Q^j

private lemma putnam_1997_b4_coeff_Q_pow (k i : ℕ) (hi : i ≤ k) :
    (putnam_1997_b4_Q^(k - i)).coeff k =
      ((1 - X + X^2 : ℤ[X])^(k - i)).coeff i := by
  dsimp [putnam_1997_b4_Q]
  calc
    ((X * (1 - X + X^2 : ℤ[X]))^(k - i)).coeff k
        = (X^(k - i) * (1 - X + X^2 : ℤ[X])^(k - i)).coeff ((k - i) + i) := by
            rw [mul_pow]
            congr 1
            omega
    _ = ((1 - X + X^2 : ℤ[X])^(k - i)).coeff i := by
            rw [show (k - i) + i = i + (k - i) by omega]
            exact Polynomial.coeff_X_pow_mul
              ((1 - X + X^2 : ℤ[X])^(k - i)) (k - i) i

private lemma putnam_1997_b4_range_sum_eq_geom_coeff (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ)^i * ((1 + X + X^2 : ℤ[X])^(k - i)).coeff i) =
      (putnam_1997_b4_G k).coeff k := by
  have h1 :
      (∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ)^i * ((1 + X + X^2 : ℤ[X])^(k - i)).coeff i) =
        ∑ i ∈ Finset.range (k + 1),
          ((1 - X + X^2 : ℤ[X])^(k - i)).coeff i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact (putnam_1997_b4_signed_trinomial_coeff (k - i) i).symm
  have h2 :
      (∑ i ∈ Finset.range (k + 1),
          ((1 - X + X^2 : ℤ[X])^(k - i)).coeff i) =
        ∑ i ∈ Finset.range (k + 1),
          (putnam_1997_b4_Q^(k - i)).coeff k := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hik : i ≤ k := by
      rw [Finset.mem_range] at hi
      omega
    exact (putnam_1997_b4_coeff_Q_pow k i hik).symm
  have h3 :
      (∑ i ∈ Finset.range (k + 1), (putnam_1997_b4_Q^(k - i)).coeff k) =
        ∑ j ∈ Finset.range (k + 1), (putnam_1997_b4_Q^j).coeff k := by
    simpa [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun j => (putnam_1997_b4_Q^j).coeff k) (k + 1))
  have h4 :
      (∑ j ∈ Finset.range (k + 1), (putnam_1997_b4_Q^j).coeff k) =
        ((∑ j ∈ Finset.range (k + 1), putnam_1997_b4_Q^j).coeff k) := by
    exact (Polynomial.finsetSum_coeff (Finset.range (k + 1))
      (fun j => putnam_1997_b4_Q^j) k).symm
  simpa [putnam_1997_b4_G] using h1.trans (h2.trans (h3.trans h4))

private lemma putnam_1997_b4_one_sub_Q_mul_one_add_X :
    (1 - putnam_1997_b4_Q) * (1 + X) = (1 - X^4 : ℤ[X]) := by
  dsimp [putnam_1997_b4_Q]
  ring

private lemma putnam_1997_b4_G_mul_one_sub_X_four (k : ℕ) :
    putnam_1997_b4_G k * (1 - X^4 : ℤ[X]) =
      (1 - putnam_1997_b4_Q^(k + 1)) * (1 + X) := by
  have hgeom0 : putnam_1997_b4_G k * (putnam_1997_b4_Q - 1) =
      putnam_1997_b4_Q^(k + 1) - 1 := by
    dsimp [putnam_1997_b4_G]
    exact geom_sum_mul putnam_1997_b4_Q (k + 1)
  have hgeom : putnam_1997_b4_G k * (1 - putnam_1997_b4_Q) =
      1 - putnam_1997_b4_Q^(k + 1) := by
    calc
      putnam_1997_b4_G k * (1 - putnam_1997_b4_Q) =
          -(putnam_1997_b4_G k * (putnam_1997_b4_Q - 1)) := by ring
      _ = -(putnam_1997_b4_Q^(k + 1) - 1) := by rw [hgeom0]
      _ = 1 - putnam_1997_b4_Q^(k + 1) := by ring
  calc
    putnam_1997_b4_G k * (1 - X^4 : ℤ[X]) =
        putnam_1997_b4_G k * ((1 - putnam_1997_b4_Q) * (1 + X)) := by
      rw [putnam_1997_b4_one_sub_Q_mul_one_add_X]
    _ = (putnam_1997_b4_G k * (1 - putnam_1997_b4_Q)) * (1 + X) := by ring
    _ = (1 - putnam_1997_b4_Q^(k + 1)) * (1 + X) := by rw [hgeom]

private lemma putnam_1997_b4_coeff_X_pow_mul_eq_zero_of_lt
    (p : ℤ[X]) {j n : ℕ} (h : n < j) :
    (X^j * p).coeff n = 0 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
      cases n with
      | zero => simp
      | succ n =>
          rw [show X^(j + 1) * p = X * (X^j * p) by ring]
          rw [Polynomial.coeff_X_mul]
          exact ih (by omega)

private lemma putnam_1997_b4_Q_pow_coeff_eq_zero_of_lt {j n : ℕ} (h : n < j) :
    (putnam_1997_b4_Q^j).coeff n = 0 := by
  dsimp [putnam_1997_b4_Q]
  rw [mul_pow]
  exact putnam_1997_b4_coeff_X_pow_mul_eq_zero_of_lt
    ((1 - X + X^2 : ℤ[X])^j) h

private lemma putnam_1997_b4_G_add_four_coeff_low (n : ℕ) :
    (putnam_1997_b4_G (n + 4)).coeff n = (putnam_1997_b4_G n).coeff n := by
  dsimp [putnam_1997_b4_G]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (n + 4 + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  have hsum := Finset.sum_subset (s₁ := Finset.range (n + 1))
      (s₂ := Finset.range (n + 4 + 1))
      (f := fun j => (putnam_1997_b4_Q^j).coeff n) hsub ?_
  exact hsum.symm
  intro j hjbig hjsmall
  rw [Finset.mem_range] at hjbig hjsmall
  exact putnam_1997_b4_Q_pow_coeff_eq_zero_of_lt (by omega)

private lemma putnam_1997_b4_rhs_coeff_zero (n : ℕ) :
    (((1 : ℤ[X]) - putnam_1997_b4_Q^(n + 5)) * (1 + X)).coeff (n + 4) = 0 := by
  have hQ0 : (putnam_1997_b4_Q^(n + 5)).coeff (n + 4) = 0 :=
    putnam_1997_b4_Q_pow_coeff_eq_zero_of_lt (by omega)
  have hQX : (putnam_1997_b4_Q^(n + 5) * X).coeff (n + 4) = 0 := by
    rw [show n + 4 = (n + 3) + 1 by omega]
    rw [Polynomial.coeff_mul_X]
    exact putnam_1997_b4_Q_pow_coeff_eq_zero_of_lt (by omega)
  have hone : (1 : ℤ[X]).coeff (n + 4) = 0 := by
    rw [Polynomial.coeff_one, if_neg (by omega : n + 4 ≠ 0)]
  rw [mul_add, mul_one, sub_mul, one_mul]
  simp [Polynomial.coeff_add, Polynomial.coeff_sub, hQ0, hQX, hone, Polynomial.coeff_X]

private lemma putnam_1997_b4_G_coeff_period_four (n : ℕ) :
    (putnam_1997_b4_G (n + 4)).coeff (n + 4) =
      (putnam_1997_b4_G n).coeff n := by
  have hpoly := congrArg (fun p : ℤ[X] => p.coeff (n + 4))
    (putnam_1997_b4_G_mul_one_sub_X_four (n + 4))
  have hright : (((1 : ℤ[X]) - putnam_1997_b4_Q^(n + 5)) * (1 + X)).coeff
      (n + 4) = 0 := putnam_1997_b4_rhs_coeff_zero n
  have hleft : (putnam_1997_b4_G (n + 4) * (1 - X^4 : ℤ[X])).coeff (n + 4) =
      (putnam_1997_b4_G (n + 4)).coeff (n + 4) -
        (putnam_1997_b4_G (n + 4)).coeff n := by
    rw [mul_sub, mul_one, Polynomial.coeff_sub]
    rw [Polynomial.coeff_mul_X_pow]
  have hdiff : (putnam_1997_b4_G (n + 4)).coeff (n + 4) -
      (putnam_1997_b4_G (n + 4)).coeff n = 0 := by
    rw [← hleft]
    simpa [show n + 4 + 1 = n + 5 by omega] using hpoly.trans hright
  have heq : (putnam_1997_b4_G (n + 4)).coeff (n + 4) =
      (putnam_1997_b4_G (n + 4)).coeff n := by omega
  exact heq.trans (putnam_1997_b4_G_add_four_coeff_low n)

private lemma putnam_1997_b4_G_coeff_mem_Icc (k : ℕ) :
    (putnam_1997_b4_G k).coeff k ∈ Icc (0 : ℤ) 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · norm_num [putnam_1997_b4_G]
        · dsimp [putnam_1997_b4_G, putnam_1997_b4_Q]
          norm_num [Finset.sum_range_succ]
          ring_nf
          simp [Polynomial.coeff_one]
        · dsimp [putnam_1997_b4_G, putnam_1997_b4_Q]
          norm_num [Finset.sum_range_succ]
          ring_nf
          simp [Polynomial.coeff_one]
        · dsimp [putnam_1997_b4_G, putnam_1997_b4_Q]
          norm_num [Finset.sum_range_succ]
          ring_nf
          simp [Polynomial.coeff_one, Polynomial.coeff_X]
      · have hperiod : (putnam_1997_b4_G k).coeff k =
            (putnam_1997_b4_G (k - 4)).coeff (k - 4) := by
          convert putnam_1997_b4_G_coeff_period_four (k - 4) <;> omega
        rw [hperiod]
        exact ih (k - 4) (by omega)

/--
Let $a_{m,n}$ denote the coefficient of $x^n$ in the expansion of $(1+x+x^2)^m$.  Prove that for all [integers] $k\geq 0$, \[0\leq \sum_{i=0}^{\lfloor \frac{2k}{3}\rfloor} (-1)^i a_{k-i,i}\leq 1.\]
-/
theorem putnam_1997_b4
    (a : ℕ → ℕ → ℤ)
    (ha : ∀ m n, a m n = ((1 + X + X ^ 2 : ℤ[X]) ^ m).coeff n)
    (k : ℕ) :
    (∑ i ∈ Finset.Iic ⌊2 * (k : ℚ) / 3⌋₊, (-1) ^ i * a (k - i) i) ∈ Icc 0 1 :=
  by
  have hsum :
      (∑ i ∈ Finset.Iic ⌊2 * (k : ℚ) / 3⌋₊, (-1) ^ i * a (k - i) i) =
        (putnam_1997_b4_G k).coeff k := by
    calc
      (∑ i ∈ Finset.Iic ⌊2 * (k : ℚ) / 3⌋₊, (-1) ^ i * a (k - i) i)
          = ∑ i ∈ Finset.Iic ⌊2 * (k : ℚ) / 3⌋₊,
              (-1 : ℤ)^i * ((1 + X + X^2 : ℤ[X])^(k - i)).coeff i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [ha (k - i) i]
      _ = ∑ i ∈ Finset.range (k + 1),
              (-1 : ℤ)^i * ((1 + X + X^2 : ℤ[X])^(k - i)).coeff i :=
            putnam_1997_b4_sum_cutoff_eq_range k
      _ = (putnam_1997_b4_G k).coeff k :=
            putnam_1997_b4_range_sum_eq_geom_coeff k
  rw [hsum]
  exact putnam_1997_b4_G_coeff_mem_Icc k
