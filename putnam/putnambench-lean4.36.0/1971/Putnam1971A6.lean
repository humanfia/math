import Mathlib

open Set MvPolynomial
open Filter Topology
open scoped fwdDiff

private lemma putnam_1971_a6_deriv_const_mul_rpow (A r x : ℝ) :
    deriv (fun t : ℝ => A * t ^ r) x = A * r * x ^ (r - 1) := by
  rw [deriv_const_mul_field, Real.deriv_rpow_const]
  ring

private lemma putnam_1971_a6_shift_ne_zero {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x + k • (1 : ℝ) ≠ 0 := by
  have hk_nonneg : 0 ≤ k • (1 : ℝ) := by positivity
  exact ne_of_gt (add_pos_of_pos_of_nonneg hx hk_nonneg)

private lemma putnam_1971_a6_continuousAt_shift_const_mul_rpow
    (A r x : ℝ) (k : ℕ) (hpos : x + k • (1 : ℝ) ≠ 0) :
    ContinuousAt (fun y : ℝ => A * (y + k • (1 : ℝ)) ^ r) x := by
  have hlin : ContinuousAt (fun y : ℝ => y + k • (1 : ℝ)) x := by fun_prop
  simpa [Function.comp_def] using
    ((hlin.rpow_const (p := r) (Or.inl hpos)).const_mul A)

private lemma putnam_1971_a6_differentiableAt_shift_const_mul_rpow
    (A r x : ℝ) (k : ℕ) (hpos : x + k • (1 : ℝ) ≠ 0) :
    DifferentiableAt ℝ (fun y : ℝ => A * (y + k • (1 : ℝ)) ^ r) x := by
  have hlin : DifferentiableAt ℝ (fun y : ℝ => y + k • (1 : ℝ)) x := by fun_prop
  simpa [Function.comp_def] using
    (((Real.differentiableAt_rpow_const_of_ne r hpos).comp x hlin).const_mul A)

private lemma putnam_1971_a6_deriv_fwdDiff_iter_const_mul_rpow
    (A r : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) x =
      Δ_[1] ^[n] (fun t : ℝ => A * r * t ^ (r - 1)) x := by
  have hleft :
      (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) =
        fun y : ℝ =>
          ∑ k ∈ Finset.range (n + 1),
            ((-1) ^ (n - k) * ↑(n.choose k) : ℤ) •
              (A * (y + k • (1 : ℝ)) ^ r) := by
    funext y
    rw [fwdDiff_iter_eq_sum_shift]
  have hright :
      (Δ_[1] ^[n] (fun t : ℝ => A * r * t ^ (r - 1))) x =
        ∑ k ∈ Finset.range (n + 1),
          ((-1) ^ (n - k) * ↑(n.choose k) : ℤ) •
            (A * r * (x + k • (1 : ℝ)) ^ (r - 1)) := by
    rw [fwdDiff_iter_eq_sum_shift]
  rw [hleft, hright]
  rw [deriv_fun_sum]
  · refine Finset.sum_congr rfl ?_
    intro k hk
    have hpos : x + k • (1 : ℝ) ≠ 0 := putnam_1971_a6_shift_ne_zero hx k
    have hbase :
        DifferentiableAt ℝ (fun y : ℝ => A * (y + k • (1 : ℝ)) ^ r) x :=
      putnam_1971_a6_differentiableAt_shift_const_mul_rpow A r x k hpos
    rw [deriv_fun_const_smul _ hbase]
    have hder :
        deriv (fun y : ℝ => A * (y + k • (1 : ℝ)) ^ r) x =
          A * r * (x + k • (1 : ℝ)) ^ (r - 1) := by
      have hcomp :
          deriv (fun y : ℝ => A * (y + k • (1 : ℝ)) ^ r) x =
            A * (r * (x + k • (1 : ℝ)) ^ (r - 1)) := by
        have hlin : HasDerivAt (fun y : ℝ => y + k • (1 : ℝ)) 1 x := by
          simpa using (hasDerivAt_id x).add_const (k • (1 : ℝ))
        have hp := (Real.hasDerivAt_rpow_const (x := x + k • (1 : ℝ)) (p := r)
          (Or.inl hpos)).comp x hlin
        have hA := hp.const_mul A
        simpa [mul_assoc] using hA.deriv
      rw [hcomp]
      ring
    simpa using congrArg (fun v : ℝ => ((-1) ^ (n - k) * ↑(n.choose k) : ℤ) • v) hder
  · intro k hk
    have hpos : x + k • (1 : ℝ) ≠ 0 := putnam_1971_a6_shift_ne_zero hx k
    have hbase :
        DifferentiableAt ℝ (fun y : ℝ => A * (y + k • (1 : ℝ)) ^ r) x :=
      putnam_1971_a6_differentiableAt_shift_const_mul_rpow A r x k hpos
    simpa [Pi.smul_apply] using
      hbase.fun_const_smul ((-1) ^ (n - k) * ↑(n.choose k) : ℤ)

private lemma putnam_1971_a6_continuousOn_fwdDiff_iter_const_mul_rpow
    (A r : ℝ) (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) (Set.Icc a b) := by
  have hfun :
      (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) =
        fun y : ℝ =>
          ∑ k ∈ Finset.range (n + 1),
            ((-1) ^ (n - k) * ↑(n.choose k) : ℤ) •
              (A * (y + k • (1 : ℝ)) ^ r) := by
    funext y
    rw [fwdDiff_iter_eq_sum_shift]
  rw [hfun]
  refine continuousOn_finsetSum _ ?_
  intro k hk y hy
  have hypos : y + k • (1 : ℝ) ≠ 0 :=
    putnam_1971_a6_shift_ne_zero (lt_of_lt_of_le ha hy.1) k
  have hct : ContinuousAt
      (fun z : ℝ =>
        ((-1) ^ (n - k) * ↑(n.choose k) : ℤ) •
          (A * (z + k • (1 : ℝ)) ^ r)) y := by
    simpa [Pi.smul_apply] using
      ((putnam_1971_a6_continuousAt_shift_const_mul_rpow A r y k hypos).fun_const_smul
        ((-1) ^ (n - k) * ↑(n.choose k) : ℤ))
  exact hct.continuousWithinAt

private lemma putnam_1971_a6_differentiableOn_fwdDiff_iter_const_mul_rpow
    (A r : ℝ) (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    DifferentiableOn ℝ (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) (Set.Ioo a b) := by
  have hfun :
      (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) =
        fun y : ℝ =>
          ∑ k ∈ Finset.range (n + 1),
            ((-1) ^ (n - k) * ↑(n.choose k) : ℤ) •
              (A * (y + k • (1 : ℝ)) ^ r) := by
    funext y
    rw [fwdDiff_iter_eq_sum_shift]
  rw [hfun]
  refine DifferentiableOn.fun_sum ?_
  intro k hk y hy
  have hypos : y + k • (1 : ℝ) ≠ 0 :=
    putnam_1971_a6_shift_ne_zero (lt_trans ha hy.1) k
  have hbase :
      DifferentiableAt ℝ (fun z : ℝ => A * (z + k • (1 : ℝ)) ^ r) y :=
    putnam_1971_a6_differentiableAt_shift_const_mul_rpow A r y k hypos
  exact (hbase.const_smul ((-1) ^ (n - k) * ↑(n.choose k) : ℤ)).differentiableWithinAt

private lemma putnam_1971_a6_exists_fwdDiff_iter_const_mul_rpow_eq_iter_deriv :
    ∀ {n : ℕ}, 0 < n → ∀ (A r : ℝ) {x : ℝ}, 0 < x →
      ∃ y : ℝ, x < y ∧ y < x + n ∧
        Δ_[1] ^[n] (fun t : ℝ => A * t ^ r) x =
          (deriv^[n] (fun t : ℝ => A * t ^ r)) y := by
  intro n
  induction n with
  | zero =>
      intro hn
      exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
      intro _ A r x hx
      by_cases hn0 : n = 0
      · subst n
        have hx1 : x < x + 1 := by linarith
        have hcont :
            ContinuousOn (fun t : ℝ => A * t ^ r) (Set.Icc x (x + 1)) := by
          simpa [Function.iterate_zero] using
            (putnam_1971_a6_continuousOn_fwdDiff_iter_const_mul_rpow A r 0
              (a := x) (b := x + 1) hx)
        have hdiff :
            DifferentiableOn ℝ (fun t : ℝ => A * t ^ r) (Set.Ioo x (x + 1)) := by
          simpa [Function.iterate_zero] using
            (putnam_1971_a6_differentiableOn_fwdDiff_iter_const_mul_rpow A r 0
              (a := x) (b := x + 1) hx)
        obtain ⟨y, hy, hder⟩ :=
          exists_deriv_eq_slope (fun t : ℝ => A * t ^ r) hx1 hcont hdiff
        refine ⟨y, hy.1, by simpa using hy.2, ?_⟩
        have hder' :
            deriv (fun t : ℝ => A * t ^ r) y =
              A * (x + 1) ^ r - A * x ^ r := by
          have hden : x + 1 - x = (1 : ℝ) := by ring
          simpa [hden] using hder
        rw [Function.iterate_one, fwdDiff]
        simpa [one_nsmul] using hder'.symm
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        have hx1 : x < x + 1 := by linarith
        have hcont :
            ContinuousOn (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) (Set.Icc x (x + 1)) :=
          putnam_1971_a6_continuousOn_fwdDiff_iter_const_mul_rpow A r n
            (a := x) (b := x + 1) hx
        have hdiff :
            DifferentiableOn ℝ (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) (Set.Ioo x (x + 1)) :=
          putnam_1971_a6_differentiableOn_fwdDiff_iter_const_mul_rpow A r n
            (a := x) (b := x + 1) hx
        obtain ⟨z, hz, hzder⟩ :=
          exists_deriv_eq_slope (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) hx1 hcont hdiff
        have hzpos : 0 < z := lt_trans hx hz.1
        have hzder' :
            deriv (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) z =
              (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) (x + 1) -
                (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) x := by
          have hden : x + 1 - x = (1 : ℝ) := by ring
          simpa [hden] using hzder
        obtain ⟨y, hyz, hyn, hyEq⟩ :=
          ih hnpos (A * r) (r - 1) (x := z) hzpos
        refine ⟨y, lt_trans hz.1 hyz, ?_, ?_⟩
        · calc
            y < x + 1 + (n : ℝ) := by nlinarith [hz.2, hyn]
            _ = x + (n.succ : ℝ) := by
              rw [Nat.cast_succ]
              ring
        have hsucc :
            Δ_[1] ^[n.succ] (fun t : ℝ => A * t ^ r) x =
              (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) (x + 1) -
                (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) x := by
          rw [Function.iterate_succ_apply', fwdDiff]
        have hcomm :
            deriv (Δ_[1] ^[n] (fun t : ℝ => A * t ^ r)) z =
              Δ_[1] ^[n] (fun t : ℝ => A * r * t ^ (r - 1)) z :=
          putnam_1971_a6_deriv_fwdDiff_iter_const_mul_rpow A r n hzpos
        have hiter :
            (deriv^[n.succ] (fun t : ℝ => A * t ^ r)) y =
              (deriv^[n] (fun t : ℝ => A * r * t ^ (r - 1))) y := by
          rw [Function.iterate_succ_apply]
          have hderiv_eq :
              deriv (fun t : ℝ => A * t ^ r) =
                fun t : ℝ => A * r * t ^ (r - 1) := by
            funext t
            exact putnam_1971_a6_deriv_const_mul_rpow A r t
          rw [hderiv_eq]
        rw [hsucc, ← hzder', hcomm, hyEq, ← hiter]

private lemma putnam_1971_a6_exists_int_fwdDiff_iter_nat
    (f : ℝ → ℝ)
    (hf : ∀ n : ℕ, 0 < n → ∃ z : ℤ, f (n : ℝ) = z) :
    ∀ (N M : ℕ), 0 < M → ∃ z : ℤ, (Δ_[1] ^[N] f) (M : ℝ) = z := by
  intro N
  induction N with
  | zero =>
      intro M hM
      simpa [Function.iterate_zero] using hf M hM
  | succ N ih =>
      intro M hM
      obtain ⟨z1, hz1⟩ := ih (M + 1) (Nat.succ_pos M)
      obtain ⟨z0, hz0⟩ := ih M hM
      refine ⟨z1 - z0, ?_⟩
      have hsucc :
          (Δ_[1] ^[N.succ] f) (M : ℝ) =
            (Δ_[1] ^[N] f) ((M + 1 : ℕ) : ℝ) -
              (Δ_[1] ^[N] f) (M : ℝ) := by
        rw [Function.iterate_succ_apply', fwdDiff]
        norm_num [Nat.cast_add]
      rw [hsucc, hz1, hz0]
      norm_num

private lemma putnam_1971_a6_nonneg
    {c : ℝ}
    (hc : ∀ n : ℤ, n > 0 → ∃ m : ℤ, (n : ℝ)^c = m) :
    0 ≤ c := by
  by_contra hnot
  have hcneg : c < 0 := lt_of_not_ge hnot
  obtain ⟨m, hm⟩ := hc 2 (by norm_num)
  have hpos : 0 < (2 : ℝ)^c := Real.rpow_pos_of_pos (by norm_num) c
  have hlt1 : (2 : ℝ)^c < 1 := by
    rw [Real.rpow_lt_one_iff_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Or.inl ⟨by norm_num, hcneg⟩
  have hmpos : 0 < (m : ℝ) := by simpa [← hm] using hpos
  have hmlt : (m : ℝ) < 1 := by simpa [← hm] using hlt1
  have hmpos_int : 0 < m := Int.cast_pos.mp hmpos
  have hmone_int : (1 : ℤ) ≤ m := by omega
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hmone_int
  linarith

/--
Let $c$ be a real number such that $n^c$ is an integer for every positive integer $n$. Show that $c$ is a non-negative integer.
-/
theorem putnam_1971_a6
(c : ℝ)
(hc : ∀ n : ℤ, n > 0 → ∃ m : ℤ, (n : ℝ)^c = m)
: ∃ m : ℤ, m ≥ 0 ∧ c = m :=
by
  classical
  have hc_nonneg : 0 ≤ c := putnam_1971_a6_nonneg hc
  by_cases hcint : c ∈ Set.range (Int.cast : ℤ → ℝ)
  · rcases hcint with ⟨m, hm⟩
    refine ⟨m, ?_, hm.symm⟩
    have hm_nonneg_real : (0 : ℝ) ≤ m := by
      simpa [hm] using hc_nonneg
    exact_mod_cast hm_nonneg_real
  · let N : ℕ := Nat.floor c + 1
    have hNpos : 0 < N := by dsimp [N]; omega
    have hc_lt_N : c < (N : ℝ) := by
      dsimp [N]
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one c
    have hdiff_pos : 0 < (N : ℝ) - c := by linarith
    let coeff : ℝ := (descPochhammer ℝ N).eval c
    have hcoeff_ne : coeff ≠ 0 := by
      dsimp [coeff]
      rw [descPochhammer_eval_eq_prod_range]
      exact Finset.prod_ne_zero_iff.mpr (by
        intro j hj hzero
        have hc_eq_j : c = (j : ℝ) := by linarith
        apply hcint
        refine ⟨(j : ℤ), ?_⟩
        norm_num
        exact hc_eq_j.symm)
    have hc_nat : ∀ n : ℕ, 0 < n → ∃ z : ℤ, ((n : ℝ) ^ c) = z := by
      intro n hn
      obtain ⟨z, hz⟩ := hc (n : ℤ) (by exact_mod_cast hn)
      exact ⟨z, by simpa using hz⟩
    have htend :
        Filter.Tendsto (fun x : ℝ => coeff * x ^ (c - (N : ℝ))) Filter.atTop (𝓝 0) := by
      have hpow :
          Filter.Tendsto (fun x : ℝ => x ^ (-((N : ℝ) - c))) Filter.atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hdiff_pos
      have hpow' :
          Filter.Tendsto (fun x : ℝ => x ^ (c - (N : ℝ))) Filter.atTop (𝓝 0) := by
        convert hpow using 1
        ext x
        congr 1
        ring
      simpa using hpow'.const_mul coeff
    have hsmall_eventually :
        ∀ᶠ x : ℝ in Filter.atTop, |coeff * x ^ (c - (N : ℝ))| < 1 := by
      have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (by norm_num)
      filter_upwards [htend hball] with x hx
      simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hx
    rw [Filter.eventually_atTop] at hsmall_eventually
    rcases hsmall_eventually with ⟨R, hR⟩
    obtain ⟨K, hK⟩ := exists_nat_gt R
    let M : ℕ := K + 1
    have hMpos : 0 < M := by dsimp [M]; omega
    have hM_gt_R : R < (M : ℝ) := by
      dsimp [M]
      norm_num
      linarith
    obtain ⟨y, hyM, _hyMN, hdelta_formula_raw⟩ :=
      putnam_1971_a6_exists_fwdDiff_iter_const_mul_rpow_eq_iter_deriv hNpos 1 c
        (x := (M : ℝ)) (by exact_mod_cast hMpos)
    have hdelta_formula :
        Δ_[1] ^[N] (fun t : ℝ => t ^ c) (M : ℝ) =
          coeff * y ^ (c - (N : ℝ)) := by
      dsimp [coeff] at hdelta_formula_raw ⊢
      simpa [one_mul, Real.iter_deriv_rpow_const] using hdelta_formula_raw
    obtain ⟨z, hz⟩ :=
      putnam_1971_a6_exists_int_fwdDiff_iter_nat (fun t : ℝ => t ^ c) hc_nat N M hMpos
    have hzy :
        (z : ℝ) = coeff * y ^ (c - (N : ℝ)) := by
      rw [← hz, hdelta_formula]
    have hy_pos : 0 < y := lt_trans (by exact_mod_cast hMpos) hyM
    have hy_pow_pos : 0 < y ^ (c - (N : ℝ)) := Real.rpow_pos_of_pos hy_pos _
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hz_real_zero : (z : ℝ) = 0 := by exact_mod_cast hz0
      have hprod_zero : coeff * y ^ (c - (N : ℝ)) = 0 := by
        rw [← hzy, hz_real_zero]
      exact (mul_ne_zero hcoeff_ne (ne_of_gt hy_pow_pos)) hprod_zero
    have hsmall_z : |(z : ℝ)| < 1 := by
      rw [hzy]
      exact hR y (le_of_lt (lt_trans hM_gt_R hyM))
    have hzabs_int : (1 : ℤ) ≤ |z| := by
      have hzabs_pos : (0 : ℤ) < |z| := abs_pos.mpr hz_ne
      omega
    have hzabs_real : (1 : ℝ) ≤ |(z : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hzabs_int
    linarith
