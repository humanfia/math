import Mathlib

open Finset

private def oddProd (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (2 * n), if Odd i then (i : ℝ) else 1

private noncomputable def lowerBound (n : ℕ) : ℝ :=
  ((2 * n - 1 : ℝ) / Real.exp 1) ^ ((2 * n - 1 : ℝ) / 2)

private noncomputable def upperBound (n : ℕ) : ℝ :=
  ((2 * n + 1 : ℝ) / Real.exp 1) ^ ((2 * n + 1 : ℝ) / 2)

private lemma oddProd_succ (n : ℕ) :
    oddProd (n + 1) = (2 * n + 1 : ℝ) * oddProd n := by
  unfold oddProd
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  rw [Finset.prod_range_succ]
  have hrange : (∏ x ∈ range (2 * n + 1), if Odd x then (x : ℝ) else 1) =
      ∏ x ∈ range (2 * n), if Odd x then (x : ℝ) else 1 := by
    rw [show 2 * n + 1 = (2 * n) + 1 by omega]
    rw [Finset.prod_range_succ]
    have hnot : ¬ Odd (2 * n) := by
      exact Nat.not_odd_iff_even.mpr ⟨n, by ring_nf⟩
    rw [if_neg hnot]
    simp
  have hodd : Odd (2 * n + 1) := by
    exact ⟨n, by ring_nf⟩
  rw [hrange, if_pos hodd]
  rw [show ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 by norm_num]
  ring

private lemma lower_step_real {x : ℝ} (hx : 0 < x) :
    ((x + 2) / Real.exp 1) ^ ((x + 2) / 2) <
      (x + 2) * (x / Real.exp 1) ^ (x / 2) := by
  have hx2 : 0 < x + 2 := by linarith
  have hb1 : 0 < (x + 2) / Real.exp 1 := div_pos hx2 (Real.exp_pos _)
  have hb0 : 0 < x / Real.exp 1 := div_pos hx (Real.exp_pos _)
  have hleftpos : 0 < ((x + 2) / Real.exp 1) ^ ((x + 2) / 2) :=
    Real.rpow_pos_of_pos hb1 _
  have hrightpos : 0 < (x + 2) * (x / Real.exp 1) ^ (x / 2) :=
    mul_pos hx2 (Real.rpow_pos_of_pos hb0 _)
  refine (Real.log_lt_log_iff hleftpos hrightpos).mp ?_
  have hratio_pos : 0 < (x + 2) / x := div_pos hx2 hx
  have hratio_ne : (x + 2) / x ≠ 1 := by
    intro h
    have : x + 2 = x := by
      rwa [div_eq_one_iff_eq hx.ne'] at h
    linarith
  have hlogratio : Real.log ((x + 2) / x) < 2 / x := by
    have h := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
    have heq : (x + 2) / x - 1 = 2 / x := by
      field_simp [hx.ne']
      ring
    simpa [heq] using h
  have hlogdiff : Real.log (x + 2) - Real.log x < 2 / x := by
    rw [← Real.log_div hx2.ne' hx.ne']
    exact hlogratio
  have hmul : (x / 2) * (Real.log (x + 2) - Real.log x) < 1 := by
    have h := mul_lt_mul_of_pos_left hlogdiff (show 0 < x / 2 by positivity)
    have heq : (x / 2) * (2 / x) = 1 := by
      field_simp [hx.ne']
    simpa [heq] using h
  rw [Real.log_rpow hb1, Real.log_mul (ne_of_gt hx2)
    (ne_of_gt (Real.rpow_pos_of_pos hb0 _)), Real.log_rpow hb0,
    Real.log_div hx2.ne' (Real.exp_pos _).ne',
    Real.log_div hx.ne' (Real.exp_pos _).ne', Real.log_exp]
  nlinarith

private lemma upper_step_real {x : ℝ} (hx : 0 < x) :
    x * (x / Real.exp 1) ^ (x / 2) <
      ((x + 2) / Real.exp 1) ^ ((x + 2) / 2) := by
  have hx2 : 0 < x + 2 := by linarith
  have hb1 : 0 < (x + 2) / Real.exp 1 := div_pos hx2 (Real.exp_pos _)
  have hb0 : 0 < x / Real.exp 1 := div_pos hx (Real.exp_pos _)
  have hleftpos : 0 < x * (x / Real.exp 1) ^ (x / 2) :=
    mul_pos hx (Real.rpow_pos_of_pos hb0 _)
  have hrightpos : 0 < ((x + 2) / Real.exp 1) ^ ((x + 2) / 2) :=
    Real.rpow_pos_of_pos hb1 _
  refine (Real.log_lt_log_iff hleftpos hrightpos).mp ?_
  have htwo_div_pos : 0 < 2 / x := by positivity
  have haux : 2 / (x + 2) < 2 * (2 / x) / (2 / x + 2) := by
    have hx2ne : x + 2 ≠ 0 := by positivity
    have hden : 2 / x + 2 ≠ 0 := by positivity
    field_simp [hx.ne', hx2ne, hden]
    nlinarith [hx]
  have hlogone := Real.lt_log_one_add_of_pos htwo_div_pos
  have hlogratio : 2 / (x + 2) < Real.log ((x + 2) / x) := by
    calc
      2 / (x + 2) < 2 * (2 / x) / (2 / x + 2) := haux
      _ < Real.log (1 + 2 / x) := hlogone
      _ = Real.log ((x + 2) / x) := by
        congr 1
        field_simp [hx.ne']
  have hlogdiff : 2 / (x + 2) < Real.log (x + 2) - Real.log x := by
    rw [← Real.log_div hx2.ne' hx.ne']
    exact hlogratio
  have hmul : 1 < ((x + 2) / 2) * (Real.log (x + 2) - Real.log x) := by
    have h := mul_lt_mul_of_pos_left hlogdiff (show 0 < (x + 2) / 2 by positivity)
    have hone : ((x + 2) / 2) * (2 / (x + 2)) = 1 := by
      field_simp [(by positivity : x + 2 ≠ 0)]
    rw [hone] at h
    exact h
  rw [Real.log_rpow hb1, Real.log_mul (ne_of_gt hx)
    (ne_of_gt (Real.rpow_pos_of_pos hb0 _)), Real.log_rpow hb0,
    Real.log_div hx2.ne' (Real.exp_pos _).ne',
    Real.log_div hx.ne' (Real.exp_pos _).ne', Real.log_exp]
  nlinarith

private lemma lowerBound_step (n : ℕ) (hn : 0 < n) :
    lowerBound (n + 1) < (2 * n + 1 : ℝ) * lowerBound n := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < (2 * (n : ℝ) - 1) := by nlinarith
  have h := lower_step_real (x := 2 * (n : ℝ) - 1) hx
  unfold lowerBound
  norm_num [Nat.cast_add, Nat.cast_one]
  have hA : 2 * ((n : ℝ) + 1) - 1 = 2 * (n : ℝ) - 1 + 2 := by ring
  have hB : 2 * (n : ℝ) + 1 = 2 * (n : ℝ) - 1 + 2 := by ring
  rw [hA, hB]
  exact h

private lemma upperBound_step (n : ℕ) :
    (2 * n + 1 : ℝ) * upperBound n < upperBound (n + 1) := by
  have hx : 0 < 2 * (n : ℝ) + 1 := by positivity
  have h := upper_step_real (x := 2 * (n : ℝ) + 1) hx
  unfold upperBound
  norm_num [Nat.cast_add, Nat.cast_one]
  have hA : 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 1 + 2 := by ring
  rw [hA]
  exact h

private lemma oddProd_one : oddProd 1 = 1 := by
  unfold oddProd
  rw [show 2 * 1 = 2 by norm_num]
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  norm_num

private lemma bounds_base : lowerBound 1 < oddProd 1 ∧ oddProd 1 < upperBound 1 := by
  rw [oddProd_one]
  constructor
  · unfold lowerBound
    norm_num
    have hbase_nonneg : 0 ≤ (Real.exp 1)⁻¹ := by positivity
    have hbase_lt : (Real.exp 1)⁻¹ < 1 := by
      have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      exact inv_lt_one_of_one_lt₀ he
    exact Real.rpow_lt_one hbase_nonneg hbase_lt (by norm_num)
  · unfold upperBound
    norm_num
    have hbase : 1 < (3 : ℝ) / Real.exp 1 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_three
      exact (one_lt_div (Real.exp_pos _)).2 he
    exact Real.one_lt_rpow hbase (by norm_num)

private lemma oddProd_bounds_succ (k : ℕ) :
    lowerBound (k + 1) < oddProd (k + 1) ∧ oddProd (k + 1) < upperBound (k + 1) := by
  induction k with
  | zero =>
      simpa using bounds_base
  | succ k ih =>
      have hfacpos : 0 < (2 * ((k + 1 : ℕ) : ℝ) + 1) := by positivity
      rw [oddProd_succ (k + 1)]
      constructor
      · exact (lowerBound_step (k + 1) (Nat.succ_pos _)).trans
          (mul_lt_mul_of_pos_left ih.1 hfacpos)
      · exact (mul_lt_mul_of_pos_left ih.2 hfacpos).trans (upperBound_step (k + 1))

/--
Show that for every positive integer $n$, $(\frac{2n-1}{e})^{\frac{2n-1}{2}}<1 \cdot 3 \cdot 5 \cdots (2n-1)<(\frac{2n+1}{e})^{\frac{2n+1}{2}}$.
-/
theorem putnam_1996_b2
(n : ℕ)
(prododd : ℝ)
(npos : n > 0)
(hprododd : prododd = ∏ i ∈ Finset.range (2 * n), if Odd i then i else 1)
: ((2 * n - 1 : ℝ) / Real.exp 1) ^ ((2 * n - 1 : ℝ) / 2) < prododd ∧ prododd < ((2 * n + 1 : ℝ) / Real.exp 1) ^ ((2 * n + 1 : ℝ) / 2) :=
by
  cases n with
  | zero => cases npos
  | succ k =>
      rw [hprododd]
      simpa [oddProd, lowerBound, upperBound] using oddProd_bounds_succ k
