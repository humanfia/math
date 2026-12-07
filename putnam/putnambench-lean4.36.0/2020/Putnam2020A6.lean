import Mathlib

open Filter Topology Set

noncomputable abbrev putnam_2020_a6_solution : ℝ := Real.pi / 4

private noncomputable def putnam_2020_a6_F (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    ((((N : ℝ) + 1 / 2 - (n : ℝ)) /
        (((N : ℝ) + 1) * (((2 * n + 1 : ℕ) : ℝ)))) *
      Real.sin (((2 * n + 1 : ℕ) : ℝ) * x))

private noncomputable def putnam_2020_a6_dF (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    (((N : ℝ) + 1 / 2 - (n : ℝ)) / ((N : ℝ) + 1) *
      Real.cos (((2 * n + 1 : ℕ) : ℝ) * x))

private noncomputable def putnam_2020_a6_H (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    ((((2 * N + 1 : ℕ) : ℝ) - ((2 * n : ℕ) : ℝ)) *
      Real.cos (((2 * n + 1 : ℕ) : ℝ) * x))

private lemma putnam_2020_a6_sin_sq_sub_sin_sq (a b : ℝ) :
    Real.sin b ^ 2 - Real.sin a ^ 2 = Real.sin (b + a) * Real.sin (b - a) := by
  rw [Real.sin_add, Real.sin_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

private lemma putnam_2020_a6_sum_cos_odd_mul_sin (N : ℕ) (x : ℝ) :
    2 * (∑ n ∈ Finset.range (N + 1),
        Real.cos (((2 * n + 1 : ℕ) : ℝ) * x)) * Real.sin x =
      Real.sin (((2 * (N + 1) : ℕ) : ℝ) * x) := by
  induction N with
  | zero =>
      simp
      rw [Real.sin_two_mul]
      ring
  | succ N ih =>
      rw [Finset.sum_range_succ]
      rw [mul_add, add_mul]
      rw [ih]
      have hprod : 2 * Real.cos (((2 * (N + 1) + 1 : ℕ) : ℝ) * x) * Real.sin x =
          Real.sin (((2 * (N + 1) + 1 : ℕ) : ℝ) * x + x) -
            Real.sin (((2 * (N + 1) + 1 : ℕ) : ℝ) * x - x) := by
        rw [Real.sin_add, Real.sin_sub]
        ring
      rw [hprod]
      have hplus :
          ((2 * (N + 1) + 1 : ℕ) : ℝ) * x + x =
            ((2 * (N + 1 + 1) : ℕ) : ℝ) * x := by
        norm_num
        ring
      have hminus :
          ((2 * (N + 1) + 1 : ℕ) : ℝ) * x - x =
            ((2 * (N + 1) : ℕ) : ℝ) * x := by
        norm_num
        ring
      rw [hplus, hminus]
      ring

private lemma putnam_2020_a6_H_rec (N : ℕ) (x : ℝ) :
    putnam_2020_a6_H (N + 1) x =
      putnam_2020_a6_H N x +
        2 * (∑ n ∈ Finset.range (N + 1),
          Real.cos (((2 * n + 1 : ℕ) : ℝ) * x)) +
        Real.cos (((2 * (N + 1) + 1 : ℕ) : ℝ) * x) := by
  unfold putnam_2020_a6_H
  rw [Finset.sum_range_succ]
  have hsum :
      (∑ n ∈ Finset.range (N + 1),
        ((((2 * (N + 1) + 1 : ℕ) : ℝ) - ((2 * n : ℕ) : ℝ)) *
          Real.cos (((2 * n + 1 : ℕ) : ℝ) * x))) =
        (∑ n ∈ Finset.range (N + 1),
          ((((2 * N + 1 : ℕ) : ℝ) - ((2 * n : ℕ) : ℝ)) *
            Real.cos (((2 * n + 1 : ℕ) : ℝ) * x))) +
          2 * (∑ n ∈ Finset.range (N + 1),
            Real.cos (((2 * n + 1 : ℕ) : ℝ) * x)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    norm_num
    ring
  rw [hsum]
  have hlast :
      (((2 * (N + 1) + 1 : ℕ) : ℝ) - ((2 * (N + 1) : ℕ) : ℝ)) *
          Real.cos (((2 * (N + 1) + 1 : ℕ) : ℝ) * x) =
        Real.cos (((2 * (N + 1) + 1 : ℕ) : ℝ) * x) := by
    norm_num
  simp

private lemma putnam_2020_a6_H_mul_sin_sq (N : ℕ) (x : ℝ) :
    putnam_2020_a6_H N x * Real.sin x ^ 2 =
      Real.cos x * Real.sin (((N + 1 : ℕ) : ℝ) * x) ^ 2 := by
  induction N with
  | zero =>
      unfold putnam_2020_a6_H
      simp
  | succ N ih =>
      let C : ℝ := ∑ n ∈ Finset.range (N + 1),
        Real.cos (((2 * n + 1 : ℕ) : ℝ) * x)
      let B : ℝ := ((2 * (N + 1) + 1 : ℕ) : ℝ) * x
      let A : ℝ := ((N + 1 : ℕ) : ℝ) * x
      let A2 : ℝ := ((N + 1 + 1 : ℕ) : ℝ) * x
      have hdir : (2 * C + Real.cos B) * Real.sin x = Real.cos x * Real.sin B := by
        have hsum := putnam_2020_a6_sum_cos_odd_mul_sin N x
        change 2 * C * Real.sin x =
          Real.sin (((2 * (N + 1) : ℕ) : ℝ) * x) at hsum
        rw [add_mul, hsum]
        have hminus : B - x = ((2 * (N + 1) : ℕ) : ℝ) * x := by
          dsimp [B]
          norm_num
          ring
        have hsin : Real.sin (((2 * (N + 1) : ℕ) : ℝ) * x) =
            Real.sin B * Real.cos x - Real.cos B * Real.sin x := by
          rw [← hminus, Real.sin_sub]
        rw [hsin]
        ring
      have hsq := putnam_2020_a6_sin_sq_sub_sin_sq A A2
      have hterm : (2 * C + Real.cos B) * Real.sin x ^ 2 =
          Real.cos x * (Real.sin A2 ^ 2 - Real.sin A ^ 2) := by
        calc
          (2 * C + Real.cos B) * Real.sin x ^ 2 =
              ((2 * C + Real.cos B) * Real.sin x) * Real.sin x := by ring
          _ = (Real.cos x * Real.sin B) * Real.sin x := by rw [hdir]
          _ = Real.cos x * (Real.sin A2 ^ 2 - Real.sin A ^ 2) := by
            rw [hsq]
            have hsumang : A2 + A = B := by
              dsimp [A2, A, B]
              norm_num
              ring
            have hdiffang : A2 - A = x := by
              dsimp [A2, A]
              norm_num
              ring
            rw [hsumang, hdiffang]
            ring
      calc
        putnam_2020_a6_H (N + 1) x * Real.sin x ^ 2 =
            putnam_2020_a6_H N x * Real.sin x ^ 2 +
              (2 * C + Real.cos B) * Real.sin x ^ 2 := by
          rw [putnam_2020_a6_H_rec]
          dsimp [C, B]
          ring
        _ = Real.cos x * Real.sin A ^ 2 +
            Real.cos x * (Real.sin A2 ^ 2 - Real.sin A ^ 2) := by
          rw [ih, hterm]
        _ = Real.cos x * Real.sin A2 ^ 2 := by ring

private lemma putnam_2020_a6_dF_eq_H_div (N : ℕ) (x : ℝ) :
    putnam_2020_a6_dF N x =
      putnam_2020_a6_H N x / (2 * ((N + 1 : ℕ) : ℝ)) := by
  unfold putnam_2020_a6_dF putnam_2020_a6_H
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hN]
  norm_num
  ring

private lemma putnam_2020_a6_H_nonneg_on_center (N : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ putnam_2020_a6_H N x := by
  by_cases hs : Real.sin x = 0
  · have hx0 : x = 0 := by
      have hxlt1 : -Real.pi < x := by linarith [hx.1, Real.pi_pos]
      have hxlt2 : x < Real.pi := by linarith [hx.2, Real.pi_pos]
      exact (Real.sin_eq_zero_iff_of_lt_of_lt hxlt1 hxlt2).mp hs
    subst x
    unfold putnam_2020_a6_H
    apply Finset.sum_nonneg
    intro n hn
    have hcoef_nat : 2 * n ≤ 2 * N + 1 := by
      have hnle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      omega
    have hcoef_cast :
        (((2 * n : ℕ) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ)) := by
      exact_mod_cast hcoef_nat
    have hcoef :
        0 ≤ (((2 * N + 1 : ℕ) : ℝ) - ((2 * n : ℕ) : ℝ)) := by
      linarith
    simpa [hcoef] using hcoef
  · have hsinpos : 0 < Real.sin x ^ 2 := sq_pos_of_ne_zero hs
    have hmul : 0 ≤ putnam_2020_a6_H N x * Real.sin x ^ 2 := by
      rw [putnam_2020_a6_H_mul_sin_sq]
      exact mul_nonneg (le_of_lt (Real.cos_pos_of_mem_Ioo hx)) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_left hmul hsinpos

private lemma putnam_2020_a6_dF_nonneg_on_center (N : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ putnam_2020_a6_dF N x := by
  rw [putnam_2020_a6_dF_eq_H_div]
  exact div_nonneg (putnam_2020_a6_H_nonneg_on_center N hx) (by positivity)

private lemma putnam_2020_a6_F_hasDerivAt (N : ℕ) (x : ℝ) :
    HasDerivAt (putnam_2020_a6_F N) (putnam_2020_a6_dF N x) x := by
  unfold putnam_2020_a6_F putnam_2020_a6_dF
  apply HasDerivAt.fun_sum
  intro n hn
  let a : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  let c : ℝ := ((N : ℝ) + 1 / 2 - (n : ℝ)) / (((N : ℝ) + 1) * a)
  have hbase : HasDerivAt (fun y : ℝ => Real.sin (a * y)) (Real.cos (a * x) * a) x := by
    simpa [a, mul_comm] using ((hasDerivAt_id x).const_mul a).sin
  have h := hbase.const_mul c
  have ha : a ≠ 0 := by positivity
  convert h using 1
  simp [a, c]
  field_simp [ha]

private lemma putnam_2020_a6_F_mono_center (N : ℕ) :
    MonotoneOn (putnam_2020_a6_F N)
      (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · intro x hx
    exact (putnam_2020_a6_F_hasDerivAt N x).continuousAt.continuousWithinAt
  · intro x hx
    exact (putnam_2020_a6_F_hasDerivAt N x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(putnam_2020_a6_F_hasDerivAt N x).deriv]
    exact putnam_2020_a6_dF_nonneg_on_center N hx

private lemma putnam_2020_a6_F_add_int_mul_two_pi (N : ℕ) (x : ℝ) (m : ℤ) :
    putnam_2020_a6_F N (x + (m : ℝ) * (2 * Real.pi)) = putnam_2020_a6_F N x := by
  unfold putnam_2020_a6_F
  apply Finset.sum_congr rfl
  intro n hn
  have harg :
      ((2 * n + 1 : ℕ) : ℝ) * (x + (m : ℝ) * (2 * Real.pi)) =
        ((2 * n + 1 : ℕ) : ℝ) * x +
          ((m * (2 * n + 1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    norm_num
    ring
  rw [harg, Real.sin_add_int_mul_two_pi]

private lemma putnam_2020_a6_F_reflect (N : ℕ) (x : ℝ) :
    putnam_2020_a6_F N (Real.pi - x) = putnam_2020_a6_F N x := by
  unfold putnam_2020_a6_F
  apply Finset.sum_congr rfl
  intro n hn
  have harg :
      ((2 * n + 1 : ℕ) : ℝ) * (Real.pi - x) =
        ((2 * n + 1 : ℕ) : ℝ) * Real.pi -
          ((2 * n + 1 : ℕ) : ℝ) * x := by
    ring
  rw [harg, Real.sin_nat_mul_pi_sub]
  have hodd : Odd (2 * n + 1) := ⟨n, by ring⟩
  rw [Odd.neg_one_pow hodd]
  ring

private lemma putnam_2020_a6_F_le_pi_half (N : ℕ) (x : ℝ) :
    putnam_2020_a6_F N x ≤ putnam_2020_a6_F N (Real.pi / 2) := by
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by
    dsimp [p]
    positivity
  let t : ℝ := toIocMod hp (-(Real.pi / 2)) x
  have ht : t ∈ Set.Ioc (-(Real.pi / 2)) (-(Real.pi / 2) + p) := by
    simpa [t] using toIocMod_mem_Ioc hp (-(Real.pi / 2)) x
  have hperiod : putnam_2020_a6_F N x = putnam_2020_a6_F N t := by
    have htx :
        t + (toIocDiv hp (-(Real.pi / 2)) x : ℤ) • p = x := by
      simp [t]
    rw [← htx]
    simpa [p, zsmul_eq_mul] using
      putnam_2020_a6_F_add_int_mul_two_pi N t (toIocDiv hp (-(Real.pi / 2)) x)
  rw [hperiod]
  have hpi_mem : Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  by_cases htleft : t ≤ Real.pi / 2
  · have ht_mem : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨le_of_lt ht.1, htleft⟩
    exact putnam_2020_a6_F_mono_center N ht_mem hpi_mem htleft
  · have htright : Real.pi / 2 < t := lt_of_not_ge htleft
    let u : ℝ := Real.pi - t
    have htupper : t ≤ 3 * Real.pi / 2 := by
      dsimp [p] at ht
      linarith [ht.2]
    have hu_mem : u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor
      · dsimp [u]
        linarith
      · dsimp [u]
        linarith
    have htu : putnam_2020_a6_F N t = putnam_2020_a6_F N u := by
      dsimp [u]
      exact (putnam_2020_a6_F_reflect N t).symm
    calc
      putnam_2020_a6_F N t = putnam_2020_a6_F N u := htu
      _ ≤ putnam_2020_a6_F N (Real.pi / 2) :=
        putnam_2020_a6_F_mono_center N hu_mem hpi_mem hu_mem.2

private noncomputable def putnam_2020_a6_S (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range k, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)

private lemma putnam_2020_a6_sin_odd_pi_half (n : ℕ) :
    Real.sin (((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ n := by
  have harg :
      ((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi / 2 + (n : ℝ) * Real.pi := by
    norm_num
    ring
  rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]

private lemma putnam_2020_a6_F_pi_half_eq (N : ℕ) :
    putnam_2020_a6_F N (Real.pi / 2) =
      putnam_2020_a6_S (N + 1) -
        ∑ n ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ n / (2 * ((N + 1 : ℕ) : ℝ)) := by
  unfold putnam_2020_a6_F putnam_2020_a6_S
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [putnam_2020_a6_sin_odd_pi_half n]
  have hodd : (((2 * n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hodd, hN]
  norm_num
  ring

private lemma putnam_2020_a6_terms_antitone :
    Antitone (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 1)) := by
  intro a b hab
  apply one_div_le_one_div_of_le
  · positivity
  · have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    nlinarith

private lemma putnam_2020_a6_terms_antitone_inv :
    Antitone (fun n : ℕ => (2 * (n : ℝ) + 1)⁻¹) := by
  simpa [one_div] using putnam_2020_a6_terms_antitone

private lemma putnam_2020_a6_S_tendsto :
    Tendsto putnam_2020_a6_S atTop (𝓝 (Real.pi / 4)) := by
  exact Real.tendsto_sum_pi_div_four

private lemma putnam_2020_a6_S_tendsto_mul :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * (2 * (i : ℝ) + 1)⁻¹) atTop
      (𝓝 (Real.pi / 4)) := by
  simpa [div_eq_mul_inv] using Real.tendsto_sum_pi_div_four

private lemma putnam_2020_a6_F_pi_half_le (N : ℕ) :
    putnam_2020_a6_F N (Real.pi / 2) ≤ Real.pi / 4 := by
  rw [putnam_2020_a6_F_pi_half_eq]
  by_cases hEven : Even (N + 1)
  · obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hEven
    have hS : putnam_2020_a6_S (N + 1) ≤ Real.pi / 4 := by
      rw [hm]
      simpa [putnam_2020_a6_S, div_eq_mul_inv] using
        (Antitone.alternating_series_le_tendsto (f := fun n : ℕ => (2 * (n : ℝ) + 1)⁻¹)
          putnam_2020_a6_S_tendsto_mul putnam_2020_a6_terms_antitone_inv m)
    have hcorr :
        (∑ n ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ n / (2 * ((N + 1 : ℕ) : ℝ))) = 0 := by
      rw [← Finset.sum_div, neg_one_geom_sum, if_pos hEven, zero_div]
    rw [hcorr, sub_zero]
    exact hS
  · have hOdd : Odd (N + 1) := Nat.not_even_iff_odd.mp hEven
    have hNextEven : Even (N + 2) := by
      simpa [Nat.add_assoc] using hOdd.add_one
    obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hNextEven
    have hSnext : putnam_2020_a6_S (N + 2) ≤ Real.pi / 4 := by
      rw [hm]
      simpa [putnam_2020_a6_S, div_eq_mul_inv] using
        (Antitone.alternating_series_le_tendsto (f := fun n : ℕ => (2 * (n : ℝ) + 1)⁻¹)
          putnam_2020_a6_S_tendsto_mul putnam_2020_a6_terms_antitone_inv m)
    have hsucc :
        putnam_2020_a6_S (N + 2) =
          putnam_2020_a6_S (N + 1) - (1 : ℝ) / (2 * ((N + 1 : ℕ) : ℝ) + 1) := by
      unfold putnam_2020_a6_S
      rw [Finset.sum_range_succ]
      have hpow : (-1 : ℝ) ^ (N + 1) = -1 := Odd.neg_one_pow hOdd
      rw [hpow]
      ring
    rw [hsucc] at hSnext
    have hcorr :
        (∑ n ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ n / (2 * ((N + 1 : ℕ) : ℝ))) =
          (1 : ℝ) / (2 * ((N + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_div, neg_one_geom_sum, if_neg hEven, one_div]
    rw [hcorr]
    have hsmall :
        (1 : ℝ) / (2 * ((N + 1 : ℕ) : ℝ) + 1) ≤
          (1 : ℝ) / (2 * ((N + 1 : ℕ) : ℝ)) := by
      apply one_div_le_one_div_of_le
      · positivity
      · linarith
    linarith

private lemma putnam_2020_a6_correction_tendsto_zero :
    Tendsto
      (fun N : ℕ =>
        ∑ n ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ n / (2 * ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  apply squeeze_zero
    (f := fun N : ℕ =>
      |∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ n / (2 * ((N + 1 : ℕ) : ℝ))|)
    (g := fun N : ℕ => (1 : ℝ) / (2 * ((N + 1 : ℕ) : ℝ)))
    (fun N => abs_nonneg _) ?_ ?_
  · intro N
    change
      |∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ n / (2 * ((N + 1 : ℕ) : ℝ))| ≤
        (1 : ℝ) / (2 * ((N + 1 : ℕ) : ℝ))
    rw [← Finset.sum_div, neg_one_geom_sum]
    by_cases hEven : Even (N + 1)
    · rw [if_pos hEven, zero_div, abs_zero]
      positivity
    · rw [if_neg hEven]
      have hden_nonneg : 0 ≤ 2 * ((N + 1 : ℕ) : ℝ) := by positivity
      rw [abs_of_nonneg (div_nonneg zero_le_one hden_nonneg)]
  · have h :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).comp
        (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc]
      using h

private lemma putnam_2020_a6_F_pi_half_tendsto :
    Tendsto (fun N : ℕ => putnam_2020_a6_F N (Real.pi / 2))
      atTop (𝓝 (Real.pi / 4)) := by
  have hS :
      Tendsto (fun N : ℕ => putnam_2020_a6_S (N + 1))
        atTop (𝓝 (Real.pi / 4)) :=
    putnam_2020_a6_S_tendsto.comp (tendsto_add_atTop_nat 1)
  have hlim := hS.sub putnam_2020_a6_correction_tendsto_zero
  simpa [putnam_2020_a6_F_pi_half_eq] using hlim

private lemma putnam_2020_a6_F_le_solution (N : ℕ) (x : ℝ) :
    putnam_2020_a6_F N x ≤ Real.pi / 4 :=
  (putnam_2020_a6_F_le_pi_half N x).trans (putnam_2020_a6_F_pi_half_le N)

private lemma putnam_2020_a6_nat_map_range_Icc (K : ℕ) :
    Finset.map (Nat.castEmbedding : ℕ ↪ ℤ) (Finset.range (K + 1)) =
      Finset.Icc (0 : ℤ) (K : ℤ) := by
  ext z
  simp
  constructor
  · rintro ⟨n, hn, rfl⟩
    constructor
    · exact Int.natCast_nonneg n
    · exact_mod_cast hn
  · intro hz
    refine ⟨z.toNat, ?_, ?_⟩
    · have hzcast : (z.toNat : ℤ) ≤ (K : ℤ) := by
        simpa [Int.toNat_of_nonneg hz.1] using hz.2
      exact_mod_cast hzcast
    · exact Int.toNat_of_nonneg hz.1

private lemma putnam_2020_a6_int_sum_eq_F (K : ℕ) (x : ℝ) :
    (∑ n ∈ Finset.Icc (0 : ℤ) (K : ℤ),
      (((K : ℝ) + 1 / 2 - (n : ℝ)) /
          (((K : ℝ) + 1) * (2 * (n : ℝ) + 1)) *
        Real.sin ((2 * (n : ℝ) + 1) * x))) =
      putnam_2020_a6_F K x := by
  rw [← putnam_2020_a6_nat_map_range_Icc K]
  rw [Finset.sum_map]
  unfold putnam_2020_a6_F
  apply Finset.sum_congr rfl
  intro n hn
  norm_num

/--
For a positive integer $N$, let $f_N$ be the function defined by
\[
f_N(x) = \sum_{n=0}^N \frac{N+1/2-n}{(N+1)(2n+1)} \sin((2n+1)x).
\]
Determine the smallest constant $M$ such that $f_N(x) \leq M$ for all $N$ and all real $x$.
-/
theorem putnam_2020_a6
  (f : ℤ → (ℝ → ℝ))
  (hf : f = fun N : ℤ => fun x : ℝ =>
    ∑ n ∈ Finset.Icc 0 N, (N + 1/2 - n)/((N + 1)*(2*n + 1)) * Real.sin ((2*n + 1)*x))
  : putnam_2020_a6_solution = sSup {y | ∃ᵉ (N > 0) (x : ℝ), y = f N x} :=
by
  classical
  rw [putnam_2020_a6_solution]
  let S : Set ℝ := {y | ∃ᵉ (N > 0) (x : ℝ), y = f N x}
  change Real.pi / 4 = sSup S
  have hSup : sSup S = Real.pi / 4 := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?hne ?hupper ?hlower
    · refine ⟨f 1 0, ?_⟩
      exact ⟨(1 : ℤ), by norm_num, 0, rfl⟩
    · intro y hy
      rcases hy with ⟨N, hNpos, x, rfl⟩
      let K : ℕ := N.toNat
      have hNcast : (K : ℤ) = N := by
        exact Int.toNat_of_nonneg (le_of_lt hNpos)
      have hfx : f N x = putnam_2020_a6_F K x := by
        rw [hf]
        dsimp
        rw [← hNcast]
        exact putnam_2020_a6_int_sum_eq_F K x
      rw [hfx]
      exact putnam_2020_a6_F_le_solution K x
    · intro w hw
      have hev :
          ∀ᶠ N : ℕ in atTop, w < putnam_2020_a6_F N (Real.pi / 2) :=
        putnam_2020_a6_F_pi_half_tendsto.eventually (Ioi_mem_nhds hw)
      rw [eventually_atTop] at hev
      rcases hev with ⟨N0, hN0⟩
      let K : ℕ := N0 + 1
      have hKge : N0 ≤ K := by
        dsimp [K]
        omega
      have hlt : w < putnam_2020_a6_F K (Real.pi / 2) := hN0 K hKge
      refine ⟨putnam_2020_a6_F K (Real.pi / 2), ?_, hlt⟩
      refine ⟨(K : ℤ), ?_, Real.pi / 2, ?_⟩
      · have hKpos : 0 < K := by
          dsimp [K]
          omega
        exact_mod_cast hKpos
      · rw [hf]
        dsimp
        exact (putnam_2020_a6_int_sum_eq_F K (Real.pi / 2)).symm
  exact hSup.symm
