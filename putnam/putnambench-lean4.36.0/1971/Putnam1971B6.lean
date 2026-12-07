import Mathlib

open Set MvPolynomial

private noncomputable def putnam_1971_b6_delta (n : ℤ) : ℤ :=
  sSup {t : ℤ | Odd t ∧ t ∣ n}

private noncomputable def putnam_1971_b6_term (n : ℕ) : ℚ :=
  (putnam_1971_b6_delta (n : ℤ) : ℚ) / (n : ℚ)

private noncomputable def putnam_1971_b6_sum (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, putnam_1971_b6_term (k + 1)

private lemma putnam_1971_b6_delta_odd_pos {m : ℤ} (hmpos : 0 < m) (hmodd : Odd m) :
    putnam_1971_b6_delta m = m := by
  unfold putnam_1971_b6_delta
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨m, hmodd, dvd_rfl⟩
  · intro a ha
    have hmnz : m ≠ 0 := by omega
    have hleabs : a ≤ |m| := Int.le_abs_of_dvd hmnz ha.2
    simpa [abs_of_pos hmpos] using hleabs
  · intro w hw
    exact ⟨m, ⟨hmodd, dvd_rfl⟩, hw⟩

private lemma putnam_1971_b6_odd_dvd_two_mul_iff {t n : ℤ} (htodd : Odd t) :
    t ∣ 2 * n ↔ t ∣ n := by
  constructor
  · intro h
    have hnat : t.natAbs ∣ (2 * n).natAbs := Int.natAbs_dvd_natAbs.mpr h
    have hnat' : t.natAbs ∣ 2 * n.natAbs := by
      simpa [Int.natAbs_mul] using hnat
    have hcop : Nat.Coprime t.natAbs 2 :=
      Odd.coprime_two_right ((Int.natAbs_odd).2 htodd)
    have hdiv : t.natAbs ∣ n.natAbs := hcop.dvd_of_dvd_mul_left hnat'
    exact Int.natAbs_dvd_natAbs.mp hdiv
  · intro h
    simpa [mul_comm] using dvd_mul_of_dvd_right h (2 : ℤ)

private lemma putnam_1971_b6_delta_two_mul (n : ℤ) :
    putnam_1971_b6_delta (2 * n) = putnam_1971_b6_delta n := by
  unfold putnam_1971_b6_delta
  congr 1
  ext t
  constructor
  · intro h
    exact ⟨h.1, (putnam_1971_b6_odd_dvd_two_mul_iff (n := n) h.1).1 h.2⟩
  · intro h
    exact ⟨h.1, (putnam_1971_b6_odd_dvd_two_mul_iff (n := n) h.1).2 h.2⟩

private lemma putnam_1971_b6_term_odd (m : ℕ) :
    putnam_1971_b6_term (2 * m + 1) = 1 := by
  have hodd : Odd (((2 * m + 1 : ℕ) : ℤ)) := by
    rw [odd_iff_exists_bit1]
    use (m : ℤ)
    norm_num
  have hpos : (0 : ℤ) < ((2 * m + 1 : ℕ) : ℤ) := by omega
  have hD :
      putnam_1971_b6_delta ((2 * m + 1 : ℕ) : ℤ) =
        ((2 * m + 1 : ℕ) : ℤ) :=
    putnam_1971_b6_delta_odd_pos hpos hodd
  unfold putnam_1971_b6_term
  rw [hD]
  have hne : (((2 * m + 1 : ℕ) : ℚ) ≠ 0) := by positivity
  field_simp [hne]
  norm_num

private lemma putnam_1971_b6_term_even {m : ℕ} (hm : m ≠ 0) :
    putnam_1971_b6_term (2 * m) = putnam_1971_b6_term m / 2 := by
  have hD :
      putnam_1971_b6_delta ((2 * m : ℕ) : ℤ) = putnam_1971_b6_delta (m : ℤ) := by
    have : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by norm_num
    rw [this, putnam_1971_b6_delta_two_mul]
  unfold putnam_1971_b6_term
  rw [hD]
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  norm_num [Nat.cast_mul]
  field_simp [hmQ]

private lemma putnam_1971_b6_sum_succ (n : ℕ) :
    putnam_1971_b6_sum (n + 1) =
      putnam_1971_b6_sum n + putnam_1971_b6_term (n + 1) := by
  unfold putnam_1971_b6_sum
  rw [Finset.sum_range_succ]

private lemma putnam_1971_b6_sum_even (m : ℕ) :
    putnam_1971_b6_sum (2 * m) =
      (m : ℚ) + putnam_1971_b6_sum m / 2 := by
  induction m with
  | zero => simp [putnam_1971_b6_sum]
  | succ m ih =>
      have hm1 : m + 1 ≠ 0 := by omega
      have harg : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      calc
        putnam_1971_b6_sum (2 * (m + 1)) =
            putnam_1971_b6_sum (2 * m + 1 + 1) := by rw [harg]
        _ = putnam_1971_b6_sum (2 * m + 1) +
              putnam_1971_b6_term (2 * m + 1 + 1) :=
            putnam_1971_b6_sum_succ (2 * m + 1)
        _ = (putnam_1971_b6_sum (2 * m) + putnam_1971_b6_term (2 * m + 1)) +
              putnam_1971_b6_term (2 * m + 1 + 1) := by
            rw [putnam_1971_b6_sum_succ (2 * m)]
        _ = (putnam_1971_b6_sum (2 * m) + putnam_1971_b6_term (2 * m + 1)) +
              putnam_1971_b6_term (2 * (m + 1)) := by
            rw [harg]
        _ = ((m : ℚ) + putnam_1971_b6_sum m / 2 + 1) +
              putnam_1971_b6_term (m + 1) / 2 := by
            rw [ih, putnam_1971_b6_term_odd m, putnam_1971_b6_term_even hm1]
        _ = ((m + 1 : ℕ) : ℚ) + putnam_1971_b6_sum (m + 1) / 2 := by
            rw [putnam_1971_b6_sum_succ m]
            norm_num
            ring

private lemma putnam_1971_b6_sum_odd (m : ℕ) :
    putnam_1971_b6_sum (2 * m + 1) =
      (m : ℚ) + putnam_1971_b6_sum m / 2 + 1 := by
  rw [putnam_1971_b6_sum_succ (2 * m), putnam_1971_b6_sum_even m,
    putnam_1971_b6_term_odd m]

private noncomputable def putnam_1971_b6_error (n : ℕ) : ℚ :=
  putnam_1971_b6_sum n - 2 * (n : ℚ) / 3

private lemma putnam_1971_b6_error_even (m : ℕ) :
    putnam_1971_b6_error (2 * m) = putnam_1971_b6_error m / 2 := by
  unfold putnam_1971_b6_error
  rw [putnam_1971_b6_sum_even m]
  norm_num [Nat.cast_mul]
  ring

private lemma putnam_1971_b6_error_odd (m : ℕ) :
    putnam_1971_b6_error (2 * m + 1) = putnam_1971_b6_error m / 2 + 1 / 3 := by
  unfold putnam_1971_b6_error
  rw [putnam_1971_b6_sum_odd m]
  norm_num [Nat.cast_mul, Nat.cast_add]
  ring

private lemma putnam_1971_b6_error_bounds (n : ℕ) :
    0 ≤ putnam_1971_b6_error n ∧ putnam_1971_b6_error n < 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn0 : n = 0
      · subst n
        simp [putnam_1971_b6_error, putnam_1971_b6_sum]
      · rcases Nat.even_or_odd n with he | ho
        · rcases he with ⟨m, hm⟩
          have hmlt : m < n := by omega
          have hb := ih m hmlt
          have hn : n = 2 * m := by omega
          rw [hn, putnam_1971_b6_error_even]
          constructor <;> linarith
        · rcases ho with ⟨m, hm⟩
          have hmlt : m < n := by omega
          have hb := ih m hmlt
          have hn : n = 2 * m + 1 := by omega
          rw [hn, putnam_1971_b6_error_odd]
          constructor <;> linarith

private lemma putnam_1971_b6_sum_eq_Icc (n : ℕ) :
    putnam_1971_b6_sum n =
      ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), (putnam_1971_b6_delta i : ℚ) / (i : ℚ) := by
  unfold putnam_1971_b6_sum putnam_1971_b6_term
  refine Finset.sum_bij (fun k _ => ((k + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc]
    change (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) ∧ ((k + 1 : ℕ) : ℤ) ≤ (n : ℤ)
    have hklt : k < n := Finset.mem_range.mp hk
    constructor
    · exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    · exact_mod_cast Nat.succ_le_of_lt hklt
  · intro a ha b hb h
    change ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) at h
    have hnat : a + 1 = b + 1 := by exact_mod_cast h
    omega
  · intro z hz
    rw [Finset.mem_Icc] at hz
    have hznonneg : 0 ≤ z - 1 := by omega
    refine ⟨(z - 1).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      rw [Int.toNat_lt hznonneg]
      omega
    · change ((((z - 1).toNat + 1 : ℕ) : ℤ) = z)
      have hcast : (((z - 1).toNat : ℕ) : ℤ) = z - 1 :=
        Int.toNat_of_nonneg hznonneg
      omega
  · intro k hk
    simp

private lemma putnam_1971_b6_nat_bound (n : ℕ) :
    |∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), (putnam_1971_b6_delta i : ℚ) / (i : ℚ) -
        2 * (n : ℚ) / 3| < 1 := by
  have hb := putnam_1971_b6_error_bounds n
  rw [← putnam_1971_b6_sum_eq_Icc n]
  have hnonneg : 0 ≤ putnam_1971_b6_sum n - 2 * (n : ℚ) / 3 := by
    simpa [putnam_1971_b6_error] using hb.1
  rw [abs_of_nonneg hnonneg]
  simpa [putnam_1971_b6_error] using hb.2

/--
Let $\delta(x) be the greatest odd divisor of the positive integer $x$. Show that $|\sum_{n = 1}^x \delta(n)/n - 2x/3| < 1$ for all positive integers $x$.
-/
theorem putnam_1971_b6
(δ : ℤ → ℤ)
(hδ : δ = fun n => sSup {t | Odd t ∧ t ∣ n})
: ∀ x : ℤ, x > 0 → |∑ i ∈ Finset.Icc 1 x, (δ i)/(i : ℚ) - 2*x/3| < 1 :=
by
  intro x hx
  rw [hδ]
  let n := x.toNat
  have hxcast : (n : ℤ) = x := Int.toNat_of_nonneg (le_of_lt hx)
  rw [← hxcast]
  simpa [putnam_1971_b6_delta] using putnam_1971_b6_nat_bound n
