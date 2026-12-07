import Mathlib

open Set Filter Topology Asymptotics

noncomputable abbrev putnam_1988_a3_solution : Set ℝ := {x | x > 1 / 2}
-- {x | x > 1 / 2}

private noncomputable abbrev putnam1988A3Base (n : ℕ) : ℝ :=
  ((1 : ℝ) / ((n : ℝ) + 1)) / Real.sin ((1 : ℝ) / ((n : ℝ) + 1)) - 1

private noncomputable abbrev putnam1988A3Term (x : ℝ) (n : ℕ) : ℝ :=
  putnam1988A3Base n ^ x

private noncomputable abbrev putnam1988A3PSeries (x : ℝ) (n : ℕ) : ℝ :=
  1 / |(n : ℝ) + 1| ^ (2 * x)

private lemma putnam1988A3_taylor_sin_two_eval (y : ℝ) (hy : 0 < y) :
    taylorWithinEval Real.sin 2 (Icc 0 y) 0 y = y := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) y := left_mem_Icc.mpr hy.le
  have hder1 : iteratedDerivWithin 1 Real.sin (Icc 0 y) 0 = (1 : ℝ) := by
    rw [Real.iteratedDerivWithin_sin_Icc 1 hy h0mem]
    simp
  have hder2 : iteratedDerivWithin 2 Real.sin (Icc 0 y) 0 = (0 : ℝ) := by
    rw [Real.iteratedDerivWithin_sin_Icc 2 hy h0mem]
    norm_num [Real.iteratedDeriv_even_sin]
  rw [hder1, hder2]
  simp [smul_eq_mul]

private lemma putnam1988A3_sin_remainder_exists (y : ℝ) (hy : 0 < y) :
    ∃ c ∈ Ioo (0 : ℝ) y, y - Real.sin y = Real.cos c * y ^ 3 / 6 := by
  have hf : ContDiffOn ℝ (2 : ℕ) Real.sin (Icc (0 : ℝ) y) := by
    fun_prop
  have hf' :
      DifferentiableOn ℝ (iteratedDerivWithin 2 Real.sin (Icc (0 : ℝ) y))
        (Ioo (0 : ℝ) y) := by
    refine (Real.differentiable_iteratedDeriv_sin 2).differentiableOn.congr ?_
    intro z hz
    exact Real.iteratedDerivWithin_sin_Icc 2 hy (Ioo_subset_Icc_self hz)
  have hIcc : uIcc (0 : ℝ) y = Icc 0 y := uIcc_of_le hy.le
  have hIoo : uIoo (0 : ℝ) y = Ioo 0 y := uIoo_of_le hy.le
  rcases taylor_mean_remainder_lagrange (f := Real.sin) (x := y) (x₀ := 0) (n := 2)
      hy.ne (by rw [hIcc]; exact hf) (by rw [hIcc, hIoo]; exact hf') with ⟨c, hc, hrem⟩
  rw [hIoo] at hc
  rw [hIcc] at hrem
  refine ⟨c, hc, ?_⟩
  have hder3 : iteratedDerivWithin (2 + 1) Real.sin (Icc (0 : ℝ) y) c = -Real.cos c := by
    have hcIcc : c ∈ Icc (0 : ℝ) y := Ioo_subset_Icc_self hc
    rw [Real.iteratedDerivWithin_sin_Icc 3 hy hcIcc]
    norm_num [Real.iteratedDeriv_odd_sin]
  rw [putnam1988A3_taylor_sin_two_eval y hy, hder3] at hrem
  nlinarith

private lemma putnam1988A3_sin_base_bounds {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < y / Real.sin y - 1 ∧
      (Real.cos 1 / 6) * y ^ 2 ≤ y / Real.sin y - 1 ∧
        y / Real.sin y - 1 ≤ (Real.pi / 12) * y ^ 2 := by
  rcases putnam1988A3_sin_remainder_exists y hy0 with ⟨c, hc, hrem⟩
  have hy_pi2 : y ≤ Real.pi / 2 := hy1.trans Real.one_le_pi_div_two
  have hy_pi : y < Real.pi := lt_of_le_of_lt hy_pi2 (half_lt_self Real.pi_pos)
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 hy_pi
  have hsin_le_y : Real.sin y ≤ y := (Real.sin_lt hy0).le
  have hsin_low : (2 / Real.pi) * y ≤ Real.sin y := Real.mul_le_sin hy0.le hy_pi2
  have hc_nonneg : 0 ≤ c := hc.1.le
  have hc_le_one : c ≤ 1 := le_trans hc.2.le hy1
  have hone_le_pi : (1 : ℝ) ≤ Real.pi := by
    linarith [Real.pi_gt_three]
  have hcos1_le : Real.cos 1 ≤ Real.cos c :=
    Real.cos_le_cos_of_nonneg_of_le_pi hc_nonneg hone_le_pi hc_le_one
  have hcos1_pos : 0 < Real.cos 1 := by
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hcosc_pos : 0 < Real.cos c := lt_of_lt_of_le hcos1_pos hcos1_le
  have hcosc_le_one : Real.cos c ≤ 1 := Real.cos_le_one c
  have hbase_eq : y / Real.sin y - 1 = (y - Real.sin y) / Real.sin y := by
    field_simp [hsin_pos.ne']
  have hbase_eq' : y / Real.sin y - 1 = (Real.cos c * y ^ 3 / 6) / Real.sin y := by
    rw [hbase_eq, hrem]
  constructor
  · rw [hbase_eq']
    positivity
  constructor
  · rw [hbase_eq']
    calc
      (Real.cos 1 / 6) * y ^ 2 = (Real.cos 1 * y ^ 3 / 6) / y := by
        field_simp [hy0.ne']
      _ ≤ (Real.cos c * y ^ 3 / 6) / y := by
        apply div_le_div_of_nonneg_right ?_ hy0.le
        nlinarith [mul_le_mul_of_nonneg_right hcos1_le (by positivity : 0 ≤ y ^ 3)]
      _ ≤ (Real.cos c * y ^ 3 / 6) / Real.sin y := by
        apply div_le_div_of_nonneg_left (by positivity) hsin_pos hsin_le_y
  · rw [hbase_eq']
    calc
      (Real.cos c * y ^ 3 / 6) / Real.sin y ≤ (y ^ 3 / 6) / ((2 / Real.pi) * y) := by
        apply div_le_div₀
        · positivity
        · nlinarith [mul_le_mul_of_nonneg_right hcosc_le_one (by positivity : 0 ≤ y ^ 3)]
        · positivity
        · exact hsin_low
      _ = (Real.pi / 12) * y ^ 2 := by
        field_simp [hy0.ne', Real.pi_pos.ne']
        ring

private lemma putnam1988A3_y_pos (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by
  positivity

private lemma putnam1988A3_y_le_one (n : ℕ) : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  field_simp [hden]
  nlinarith

private lemma putnam1988A3_base_pos (n : ℕ) : 0 < putnam1988A3Base n := by
  simpa [putnam1988A3Base] using
    (putnam1988A3_sin_base_bounds (putnam1988A3_y_pos n) (putnam1988A3_y_le_one n)).1

private lemma putnam1988A3_base_lower (n : ℕ) :
    (Real.cos 1 / 6) * (((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) ≤ putnam1988A3Base n := by
  simpa [putnam1988A3Base] using
    (putnam1988A3_sin_base_bounds (putnam1988A3_y_pos n) (putnam1988A3_y_le_one n)).2.1

private lemma putnam1988A3_base_upper (n : ℕ) :
    putnam1988A3Base n ≤ (Real.pi / 12) * (((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) := by
  simpa [putnam1988A3Base] using
    (putnam1988A3_sin_base_bounds (putnam1988A3_y_pos n) (putnam1988A3_y_le_one n)).2.2

private lemma putnam1988A3_base_le_one (n : ℕ) : putnam1988A3Base n ≤ 1 := by
  have hy0 : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := (putnam1988A3_y_pos n).le
  have hy1 := putnam1988A3_y_le_one n
  have hy2 : ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((1 : ℝ) / ((n : ℝ) + 1) - 1),
      sq_nonneg ((1 : ℝ) / ((n : ℝ) + 1))]
  have hpi : Real.pi / 12 ≤ (1 : ℝ) := by
    linarith [Real.pi_le_four]
  have hprod : (Real.pi / 12) * (((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
    have hpi_nonneg : 0 ≤ Real.pi / 12 := by positivity
    have hy2_nonneg : 0 ≤ ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by positivity
    calc
      (Real.pi / 12) * (((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) ≤ 1 * 1 :=
        mul_le_mul hpi hy2 hy2_nonneg (by norm_num)
      _ = 1 := by norm_num
  exact (putnam1988A3_base_upper n).trans hprod

private lemma putnam1988A3_y_sq_rpow_eq_pseries (x : ℝ) (n : ℕ) :
    (((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) ^ x = putnam1988A3PSeries x n := by
  have hy_nonneg : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hy_nonneg]
  ring_nf
  rw [Real.inv_rpow (by positivity : 0 ≤ (1 : ℝ) + n)]
  rw [abs_of_pos (by positivity : 0 < (1 : ℝ) + n)]

private lemma putnam1988A3_pseries_summable_iff (x : ℝ) :
    Summable (putnam1988A3PSeries x) ↔ 1 < 2 * x := by
  constructor
  · intro hp
    have hp0 : Summable (fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (2 * x)) := hp
    simpa using (Real.summable_one_div_nat_add_rpow (1 : ℝ) (2 * x)).1 hp0
  · intro hx
    have hp0 : Summable (fun n : ℕ => (|((n : ℝ) + 1)| ^ (2 * x))⁻¹) := by
      simpa [one_div] using (Real.summable_one_div_nat_add_rpow (1 : ℝ) (2 * x)).2 hx
    exact hp0.congr (fun n => by simp [putnam1988A3PSeries, one_div])

private lemma putnam1988A3_term_summable_of_half_lt {x : ℝ} (hx : 1 / 2 < x) :
    Summable (putnam1988A3Term x) := by
  have hp : Summable (putnam1988A3PSeries x) :=
    (putnam1988A3_pseries_summable_iff x).2 (by linarith)
  have hconst_nonneg : 0 ≤ Real.pi / 12 := by positivity
  have hx_nonneg : 0 ≤ x := by linarith
  have hO : putnam1988A3Term x =O[atTop] fun n =>
      (Real.pi / 12) ^ x * putnam1988A3PSeries x n := by
    refine Asymptotics.isBigO_of_le atTop ?_
    intro n
    have hbpos : 0 ≤ putnam1988A3Base n := (putnam1988A3_base_pos n).le
    have hy2nonneg : 0 ≤ ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by positivity
    calc
      ‖putnam1988A3Term x n‖ = putnam1988A3Term x n := by
        simp [putnam1988A3Term, Real.norm_of_nonneg (Real.rpow_nonneg hbpos x)]
      _ ≤ (((Real.pi / 12) * (((1 : ℝ) / ((n : ℝ) + 1)) ^ 2)) ^ x) :=
        Real.rpow_le_rpow hbpos (putnam1988A3_base_upper n) hx_nonneg
      _ = (Real.pi / 12) ^ x * putnam1988A3PSeries x n := by
        rw [Real.mul_rpow hconst_nonneg hy2nonneg, putnam1988A3_y_sq_rpow_eq_pseries]
      _ = ‖(Real.pi / 12) ^ x * putnam1988A3PSeries x n‖ := by
        rw [Real.norm_of_nonneg]
        positivity
  exact summable_of_isBigO_nat (hp.mul_left ((Real.pi / 12) ^ x)) hO

private lemma putnam1988A3_pseries_summable_of_term_summable_of_pos {x : ℝ}
    (hx : 0 < x) (hsum : Summable (putnam1988A3Term x)) :
    Summable (putnam1988A3PSeries x) := by
  have hcos1_pos : 0 < Real.cos 1 := by
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hconst_pos : 0 < Real.cos 1 / 6 := by positivity
  have hconst_nonneg : 0 ≤ Real.cos 1 / 6 := hconst_pos.le
  have hconst_rpow_ne : (Real.cos 1 / 6) ^ x ≠ 0 :=
    (Real.rpow_pos_of_pos hconst_pos x).ne'
  have hsmall : Summable (fun n => (Real.cos 1 / 6) ^ x * putnam1988A3PSeries x n) := by
    refine hsum.of_nonneg_of_le ?_ ?_
    · intro n
      positivity
    · intro n
      have hbpos : 0 ≤ putnam1988A3Base n := (putnam1988A3_base_pos n).le
      have hy2nonneg : 0 ≤ ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by positivity
      calc
        (Real.cos 1 / 6) ^ x * putnam1988A3PSeries x n =
            (((Real.cos 1 / 6) * (((1 : ℝ) / ((n : ℝ) + 1)) ^ 2)) ^ x) := by
          rw [Real.mul_rpow hconst_nonneg hy2nonneg, putnam1988A3_y_sq_rpow_eq_pseries]
        _ ≤ putnam1988A3Base n ^ x :=
          Real.rpow_le_rpow (by positivity) (putnam1988A3_base_lower n) hx.le
        _ = putnam1988A3Term x n := rfl
  have hscaled := hsmall.mul_left (((Real.cos 1 / 6) ^ x)⁻¹)
  refine hscaled.congr ?_
  intro n
  field_simp [hconst_rpow_ne]

private lemma putnam1988A3_not_term_summable_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    ¬ Summable (putnam1988A3Term x) := by
  intro hsum
  have hsmall : ∀ᶠ n : ℕ in atTop, putnam1988A3Term x n < (1 / 2 : ℝ) :=
    hsum.tendsto_atTop_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hlarge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ putnam1988A3Term x n :=
    Filter.Eventually.of_forall fun n =>
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (putnam1988A3_base_pos n)
        (putnam1988A3_base_le_one n) hx
  rcases (hsmall.and hlarge).exists with ⟨n, hnsmall, hnlarge⟩
  linarith

private lemma putnam1988A3_term_summable_iff (x : ℝ) :
    Summable (putnam1988A3Term x) ↔ 1 / 2 < x := by
  constructor
  · intro hsum
    by_contra hnot
    have hxle : x ≤ 1 / 2 := le_of_not_gt hnot
    by_cases hxpos : 0 < x
    · have hp : Summable (putnam1988A3PSeries x) :=
        putnam1988A3_pseries_summable_of_term_summable_of_pos hxpos hsum
      have hp_exp : 1 < 2 * x := (putnam1988A3_pseries_summable_iff x).1 hp
      linarith
    · exact putnam1988A3_not_term_summable_of_nonpos (le_of_not_gt hxpos) hsum
  · exact putnam1988A3_term_summable_of_half_lt

private lemma putnam1988A3_sum_range_add_one_eq_Icc (f : ℕ → ℝ) (t : ℕ) :
    (∑ i ∈ Finset.range t, f (i + 1)) = ∑ n ∈ Finset.Icc 1 t, f n := by
  rw [Finset.range_eq_Ico]
  rw [Finset.sum_Ico_add' f 0 t 1]
  simp [Finset.Ico_add_one_right_eq_Icc]

private lemma putnam1988A3_exists_tendsto_Icc_iff_summable (x : ℝ)
    (hpos : ∀ n : ℕ, 0 ≤ putnam1988A3Term x n) :
    (∃ L : ℝ, Tendsto (fun t ↦ ∑ n ∈ Finset.Icc (1 : ℕ) t,
      (((1 : ℝ) / n / Real.sin ((1 : ℝ) / n) - 1) ^ x)) atTop (𝓝 L)) ↔
    Summable (putnam1988A3Term x) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    refine (hasSum_iff_tendsto_nat_of_nonneg hpos L).2 ?_
    convert hL using 1
    ext t
    simp only [putnam1988A3Term, putnam1988A3Base]
    rw [← putnam1988A3_sum_range_add_one_eq_Icc
      (fun n : ℕ => (((1 : ℝ) / n / Real.sin ((1 : ℝ) / n) - 1) ^ x)) t]
    simp [Nat.cast_add, Nat.cast_one]
  · intro hs
    refine ⟨∑' n, putnam1988A3Term x n, ?_⟩
    have h := hs.hasSum.tendsto_sum_nat
    convert h using 1
    ext t
    simp only [putnam1988A3Term, putnam1988A3Base]
    rw [← putnam1988A3_sum_range_add_one_eq_Icc
      (fun n : ℕ => (((1 : ℝ) / n / Real.sin ((1 : ℝ) / n) - 1) ^ x)) t]
    simp [Nat.cast_add, Nat.cast_one]
/--
Determine, with proof, the set of real numbers $x$ for which
\[
\sum_{n=1}^\infty \left( \frac{1}{n} \csc \frac{1}{n} - 1 \right)^x
\]
converges.
-/
theorem putnam_1988_a3
: {x : ℝ | ∃ L : ℝ, Tendsto (fun t ↦ ∑ n ∈ Finset.Icc (1 : ℕ) t, (((1 / n) / Real.sin (1 / n) - 1) ^ x)) atTop (𝓝 L)} = putnam_1988_a3_solution :=
by
  ext x
  have hpos : ∀ n : ℕ, 0 ≤ putnam1988A3Term x n := fun n =>
    Real.rpow_nonneg (putnam1988A3_base_pos n).le x
  simp only [putnam_1988_a3_solution, Set.mem_setOf_eq]
  rw [putnam1988A3_exists_tendsto_Icc_iff_summable x hpos]
  exact putnam1988A3_term_summable_iff x
