import Mathlib

open MvPolynomial Set Nat

private def putnam_2003_b3_lcmRange (m : ℕ) : ℕ :=
  ((List.range m).map succ).foldl Nat.lcm 1

private lemma putnam_2003_b3_lcmRange_eq_finset_lcm (m : ℕ) :
    putnam_2003_b3_lcmRange m = (Finset.Icc 1 m).lcm id := by
  rw [putnam_2003_b3_lcmRange]
  rw [show ((List.range m).map succ).foldl Nat.lcm 1 =
      (((List.range m).map succ : List ℕ) : Multiset ℕ).lcm by
    rw [Multiset.lcm, Multiset.fold_eq_foldl]
    exact (Multiset.coe_foldl Nat.lcm 1 ((List.range m).map succ)).symm]
  rw [← Multiset.lcm_dedup]
  rw [show (((((List.range m).map succ : List ℕ) : Multiset ℕ).dedup)).lcm =
      (((List.range m).map succ).toFinset).lcm id by
    rw [Finset.lcm_def]
    simp]
  congr
  ext x
  simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ha, rfl⟩
    omega
  · intro hx
    refine ⟨x - 1, ?_, ?_⟩ <;> omega

private lemma putnam_2003_b3_lcm_Icc_ne_zero (m : ℕ) :
    (Finset.Icc 1 m).lcm id ≠ 0 := by
  rw [Finset.lcm_ne_zero_iff]
  intro x hx
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hx).1

private lemma putnam_2003_b3_lcmRange_ne_zero (m : ℕ) :
    putnam_2003_b3_lcmRange m ≠ 0 := by
  rw [putnam_2003_b3_lcmRange_eq_finset_lcm]
  exact putnam_2003_b3_lcm_Icc_ne_zero m

private lemma putnam_2003_b3_lcm_Icc_factorization {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, ((Finset.Icc 1 m).lcm id).factorization p = Nat.log p m
  | 0 => by simp
  | m + 1 => by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp [Finset.mem_Icc]
        omega
      have hpos : (Finset.Icc 1 m).lcm id ≠ 0 := putnam_2003_b3_lcm_Icc_ne_zero m
      haveI : Fact p.Prime := ⟨hp⟩
      rw [hIcc, Finset.lcm_insert]
      change (Nat.lcm (m + 1) ((Finset.Icc 1 m).lcm id)).factorization p =
        Nat.log p (m + 1)
      rw [Nat.factorization_lcm (Nat.succ_ne_zero m) hpos]
      simp only [Finsupp.sup_apply]
      rw [putnam_2003_b3_lcm_Icc_factorization hp m, Nat.factorization_def _ hp, max_comm]
      exact Nat.max_log_padicValNat_succ_eq_log_succ m

private lemma putnam_2003_b3_lcmRange_factorization {p m : ℕ} (hp : p.Prime) :
    (putnam_2003_b3_lcmRange m).factorization p = Nat.log p m := by
  rw [putnam_2003_b3_lcmRange_eq_finset_lcm]
  exact putnam_2003_b3_lcm_Icc_factorization hp m

private lemma putnam_2003_b3_log_div_eq_sum_indicator {p n i : ℕ} (hp : p.Prime)
    (hi : i ∈ Finset.Icc 1 n) :
    Nat.log p (n / i) =
      ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), if i * p ^ k ≤ n then 1 else 0 := by
  have hi_pos : 0 < i := (Finset.mem_Icc.mp hi).1
  have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hdiv_pos : 0 < n / i := Nat.div_pos hi_le hi_pos
  have hlog_le : Nat.log p (n / i) ≤ Nat.log p n :=
    Nat.log_mono_right (Nat.div_le_self n i)
  calc
    Nat.log p (n / i) = (Finset.Icc 1 (Nat.log p (n / i))).card := by simp
    _ = (Finset.filter (fun k => i * p ^ k ≤ n)
        (Finset.Ico 1 (Nat.log p n + 1))).card := by
      congr 1
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro hk
        have hpow : p ^ k ≤ n / i :=
          (Nat.le_log_iff_pow_le hp.one_lt hdiv_pos.ne').1 hk.2
        exact ⟨⟨hk.1, lt_of_le_of_lt (hk.2.trans hlog_le) (Nat.lt_succ_self _)⟩, by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hi_pos).1 hpow⟩
      · intro hk
        have hpow : p ^ k ≤ n / i := by
          rw [Nat.le_div_iff_mul_le hi_pos]
          simpa [mul_comm] using hk.2
        exact ⟨hk.1.1, (Nat.le_log_iff_pow_le hp.one_lt hdiv_pos.ne').2 hpow⟩
    _ = ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), if i * p ^ k ≤ n then 1 else 0 := by
      rw [Finset.card_filter]

private lemma putnam_2003_b3_inner_indicator_sum {p n k : ℕ} (hp : p.Prime) :
    (∑ i ∈ Finset.Icc 1 n, if i * p ^ k ≤ n then 1 else 0) = n / p ^ k := by
  have hpow_pos : 0 < p ^ k := Nat.pow_pos hp.pos
  calc
    (∑ i ∈ Finset.Icc 1 n, if i * p ^ k ≤ n then 1 else 0)
        = (Finset.filter (fun i => i * p ^ k ≤ n) (Finset.Icc 1 n)).card := by
      simp [Finset.sum_boole]
    _ = (Finset.Icc 1 (n / p ^ k)).card := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hi
        exact ⟨hi.1.1, (Nat.le_div_iff_mul_le hpow_pos).2 hi.2⟩
      · intro hi
        have hi_le_n : i ≤ n := hi.2.trans (Nat.div_le_self n (p ^ k))
        exact ⟨⟨hi.1, hi_le_n⟩, (Nat.le_div_iff_mul_le hpow_pos).1 hi.2⟩
    _ = n / p ^ k := by simp

private lemma putnam_2003_b3_log_sum_eq_legendre {p n : ℕ} (hp : p.Prime) :
    (∑ i ∈ Finset.Icc 1 n, Nat.log p (n / i)) =
      ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ k := by
  calc
    (∑ i ∈ Finset.Icc 1 n, Nat.log p (n / i))
        = ∑ i ∈ Finset.Icc 1 n,
            ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), if i * p ^ k ≤ n then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact putnam_2003_b3_log_div_eq_sum_indicator hp hi
    _ = ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1),
            ∑ i ∈ Finset.Icc 1 n, if i * p ^ k ≤ n then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ k := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      exact putnam_2003_b3_inner_indicator_sum hp

/--
Show that for each positive integer $n$, $n!=\prod_{i=1}^n \text{lcm}\{1,2,\dots,\lfloor n/i \rfloor\}$. (Here lcm denotes the least common multiple, and $\lfloor x \rfloor$ denotes the greatest integer $\leq x$.)
-/
theorem putnam_2003_b3 (n : ℕ) :
    n ! = ∏ i ∈ Finset.Icc 1 n, ((List.range ⌊n / i⌋₊).map succ).foldl Nat.lcm 1 :=
  by
  let rhs := ∏ i ∈ Finset.Icc 1 n, ((List.range ⌊n / i⌋₊).map succ).foldl Nat.lcm 1
  have hrhs_ne_zero : rhs ≠ 0 := by
    dsimp [rhs]
    change (∏ i ∈ Finset.Icc 1 n, putnam_2003_b3_lcmRange (n / i)) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun i _ => putnam_2003_b3_lcmRange_ne_zero (n / i)
  apply Nat.eq_of_factorization_eq (Nat.factorial_ne_zero n) hrhs_ne_zero
  intro p
  by_cases hp : p.Prime
  · have hprod : rhs.factorization p = ∑ i ∈ Finset.Icc 1 n, Nat.log p (n / i) := by
      dsimp [rhs]
      change (∏ i ∈ Finset.Icc 1 n, putnam_2003_b3_lcmRange (n / i)).factorization p =
        ∑ i ∈ Finset.Icc 1 n, Nat.log p (n / i)
      rw [Nat.factorization_prod_apply]
      · refine Finset.sum_congr rfl ?_
        intro i _
        exact putnam_2003_b3_lcmRange_factorization (m := n / i) hp
      · intro i _
        exact putnam_2003_b3_lcmRange_ne_zero (n / i)
    calc
      (n !).factorization p = ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ k := by
        exact Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p n))
      _ = ∑ i ∈ Finset.Icc 1 n, Nat.log p (n / i) :=
        (putnam_2003_b3_log_sum_eq_legendre hp).symm
      _ = rhs.factorization p := hprod.symm
  · dsimp [rhs]
    simp [Nat.factorization_eq_zero_of_not_prime, hp]
