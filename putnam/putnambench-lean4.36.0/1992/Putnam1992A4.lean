import Mathlib

open Topology Filter Nat Function

noncomputable abbrev putnam_1992_a4_solution : ℕ → ℝ :=
  fun k ↦ if Even k then (-1 : ℝ) ^ (k / 2) * (Nat.factorial k : ℝ) else 0

private lemma putnam_1992_a4_model_deriv_recurrence (k : ℕ) :
    let g : ℝ → ℝ := fun x ↦ 1 / (1 + x ^ 2)
    iteratedDeriv (k + 2) g 0 =
      -(((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * iteratedDeriv k g 0) := by
  let g : ℝ → ℝ := fun x ↦ 1 / (1 + x ^ 2)
  have hgdiff : ContDiff ℝ ⊤ g := by
    have hden : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by
      intro x
      positivity
    simpa [g, one_div] using
      ((contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (1 : ℝ))).fun_div
        (by fun_prop : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + x ^ 2)) hden)
  have hfun : (fun x : ℝ ↦ g x + x ^ 2 * g x) = fun _ : ℝ ↦ (1 : ℝ) := by
    funext x
    dsimp [g]
    have hden : 1 + x ^ 2 ≠ 0 := by
      positivity
    field_simp [hden]
  have hconst : iteratedDeriv (k + 2) (fun x : ℝ ↦ g x + x ^ 2 * g x) 0 = 0 := by
    rw [hfun]
    simp [iteratedDeriv_const]
  have hprod : iteratedDeriv (k + 2) (fun x : ℝ ↦ x ^ 2 * g x) 0 =
      (((k + 2).choose 2 : ℕ) : ℝ) * 2 * iteratedDeriv k g 0 := by
    rw [iteratedDeriv_fun_mul]
    · simp_rw [iteratedDeriv_fun_pow_zero]
      simp
    · fun_prop
    · exact hgdiff.contDiffAt.of_le (by simp)
  have hsum : iteratedDeriv (k + 2) (fun x : ℝ ↦ g x + x ^ 2 * g x) 0 =
      iteratedDeriv (k + 2) g 0 +
        (((k + 2).choose 2 : ℕ) : ℝ) * 2 * iteratedDeriv k g 0 := by
    rw [iteratedDeriv_fun_add]
    · rw [hprod]
    · exact hgdiff.contDiffAt.of_le (by simp)
    · exact ((contDiff_id.pow 2).mul hgdiff).contDiffAt.of_le (by simp)
  have hchoose : (((k + 2).choose 2 : ℕ) : ℝ) * 2 =
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_choose_two]
    field_simp
    norm_num
    ring
  rw [hsum] at hconst
  rw [hchoose] at hconst
  linarith

private lemma putnam_1992_a4_model_deriv (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ 1 / (1 + x ^ 2)) 0 = putnam_1992_a4_solution k := by
  refine Nat.strong_induction_on k ?_
  intro k ih
  match k with
  | 0 =>
      simp [putnam_1992_a4_solution, iteratedDeriv_zero]
  | 1 =>
      norm_num [putnam_1992_a4_solution, iteratedDeriv_one]
  | m + 2 =>
      have hrec := putnam_1992_a4_model_deriv_recurrence m
      have hm : iteratedDeriv m (fun x : ℝ ↦ 1 / (1 + x ^ 2)) 0 =
          putnam_1992_a4_solution m := ih m (by omega)
      rw [hrec, hm]
      by_cases heven : Even m
      · have h2 : Even (m + 2) := heven.add even_two
        have hdiv : (m + 2) / 2 = m / 2 + 1 := by
          omega
        have hfac : (Nat.factorial (m + 2) : ℝ) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
          norm_cast
          rw [show m + 2 = (m + 1) + 1 by omega]
          rw [Nat.factorial_succ]
          rw [Nat.factorial_succ]
          ring
        simp [putnam_1992_a4_solution, heven, h2, hdiv, hfac]
        ring
      · have h2 : ¬ Even (m + 2) := by
          intro h2
          have hm_even : Even m := by
            rw [Nat.even_add] at h2
            exact h2.mpr even_two
          exact heven hm_even
        simp [putnam_1992_a4_solution, heven, h2]

private lemma putnam_1992_a4_zero_iteratedDeriv_of_vanish_inv_nat
    {h : ℝ → ℝ} (hh : ContDiff ℝ ⊤ h)
    (hzero : ∀ n : ℕ, n > 0 → h (1 / (n : ℝ)) = 0) :
    ∀ k : ℕ, iteratedDeriv k h 0 = 0 := by
  classical
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih
  cases k with
  | zero =>
      rw [iteratedDeriv_zero]
      have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp : Tendsto (fun n : ℕ ↦ h (1 / ((n : ℝ) + 1))) atTop (𝓝 (h 0)) :=
        hh.continuous.continuousAt.tendsto.comp hseq
      have hconst : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      have heq : (fun n : ℕ ↦ h (1 / ((n : ℝ) + 1))) =ᶠ[atTop]
          fun _ : ℕ ↦ (0 : ℝ) := by
        exact Eventually.of_forall fun n ↦ by
          simpa [Nat.cast_add, Nat.cast_one] using hzero (n + 1) (Nat.succ_pos n)
      exact tendsto_nhds_unique_of_eventuallyEq hcomp hconst heq
  | succ m =>
      let xseq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
      have hxseq_tend : Tendsto xseq atTop (𝓝 0) := by
        dsimp [xseq]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      have hexists : ∀ n : ℕ,
          ∃ y : ℝ, y ∈ Set.Ioo 0 (xseq n) ∧ iteratedDeriv (m + 1) h y = 0 := by
        intro n
        let x : ℝ := xseq n
        have hxpos : 0 < x := by
          dsimp [x, xseq]
          positivity
        have hxzero : h x = 0 := by
          dsimp [x, xseq]
          simpa [Nat.cast_add, Nat.cast_one] using hzero (n + 1) (Nat.succ_pos n)
        obtain ⟨y, hy, hrem⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv (f := h) (x₀ := 0) (x := x)
            (n := m) hxpos.ne
            (by rw [Set.uIcc_of_le hxpos.le]; exact (hh.of_le (by simp)).contDiffOn)
        rw [Set.uIoo_of_lt hxpos] at hy
        rw [Set.uIcc_of_le hxpos.le] at hrem
        have htaylor : taylorWithinEval h m (Set.Icc 0 x) 0 x = 0 := by
          rw [taylor_within_apply]
          refine Finset.sum_eq_zero ?_
          intro j hj
          have hjlt : j < m + 1 := Finset.mem_range.mp hj
          have hwithin : iteratedDerivWithin j h (Set.Icc 0 x) 0 = iteratedDeriv j h 0 := by
            exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hxpos)
              (hh.contDiffAt.of_le (by simp)) ⟨le_rfl, hxpos.le⟩
          have hderiv : iteratedDerivWithin j h (Set.Icc 0 x) 0 = 0 := by
            rw [hwithin]
            exact ih j hjlt
          simp [hderiv]
        have hprod : iteratedDeriv (m + 1) h y * (x - 0) ^ (m + 1) / (m + 1)! = 0 := by
          simpa [hxzero, htaylor] using hrem.symm
        have hfact : ((m + 1)! : ℝ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (m + 1)
        have hxpow : (x - 0) ^ (m + 1) ≠ 0 := by
          exact pow_ne_zero _ (sub_ne_zero.mpr hxpos.ne')
        have hmul : iteratedDeriv (m + 1) h y * (x - 0) ^ (m + 1) = 0 := by
          have hcongr := congrArg (fun z : ℝ ↦ z * ((m + 1)! : ℝ)) hprod
          field_simp [hfact] at hcongr
          simpa [mul_assoc] using hcongr
        have hyzero : iteratedDeriv (m + 1) h y = 0 := by
          exact (mul_eq_zero.mp hmul).resolve_right hxpow
        exact ⟨y, hy, hyzero⟩
      choose y hy using hexists
      have hy_nonneg : ∀ n : ℕ, 0 ≤ y n := fun n ↦ (hy n).1.1.le
      have hy_le : ∀ n : ℕ, y n ≤ xseq n := fun n ↦ (hy n).1.2.le
      have hy_tendsto : Tendsto y atTop (𝓝 0) :=
        squeeze_zero hy_nonneg hy_le hxseq_tend
      have hcomp : Tendsto (fun n : ℕ ↦ iteratedDeriv (m + 1) h (y n)) atTop
          (𝓝 (iteratedDeriv (m + 1) h 0)) :=
        (hh.continuous_iteratedDeriv (m + 1) (by simp)).continuousAt.tendsto.comp hy_tendsto
      have hconst : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      have heq : (fun n : ℕ ↦ iteratedDeriv (m + 1) h (y n)) =ᶠ[atTop]
          fun _ : ℕ ↦ (0 : ℝ) := by
        exact Eventually.of_forall fun n ↦ (hy n).2
      exact tendsto_nhds_unique_of_eventuallyEq hcomp hconst heq

/--
Let $f$ be an infinitely differentiable real-valued function defined on the real numbers. If
\[
f\left( \frac{1}{n} \right) = \frac{n^2}{n^2 + 1}, \qquad n = 1, 2, 3, \dots,
\]
compute the values of the derivatives $f^{(k)}(0), k = 1, 2, 3, \dots$.
-/
theorem putnam_1992_a4
(f : ℝ → ℝ)
(hfdiff : ContDiff ℝ ⊤ f)
(hf : ∀ n : ℕ, n > 0 → f (1 / n) = n ^ 2 / (n ^ 2 + 1))
: (∀ k : ℕ, k > 0 → iteratedDeriv k f 0 = putnam_1992_a4_solution k) :=
by
  intro k _hk
  let g : ℝ → ℝ := fun x ↦ 1 / (1 + x ^ 2)
  have hgdiff : ContDiff ℝ ⊤ g := by
    have hden : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by
      intro x
      positivity
    simpa [g, one_div] using
      ((contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (1 : ℝ))).fun_div
        (by fun_prop : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + x ^ 2)) hden)
  let h : ℝ → ℝ := fun x ↦ f x - g x
  have hhdiff : ContDiff ℝ ⊤ h := by
    dsimp [h]
    exact hfdiff.sub hgdiff
  have hzeros : ∀ n : ℕ, n > 0 → h (1 / (n : ℝ)) = 0 := by
    intro n hn
    have hnR : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    have hgval : g (1 / (n : ℝ)) = (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1) := by
      dsimp [g]
      field_simp [hnR]
    dsimp [h]
    rw [hf n hn, hgval]
    ring
  have hderiv_zero := putnam_1992_a4_zero_iteratedDeriv_of_vanish_inv_nat hhdiff hzeros k
  have hsub : iteratedDeriv k h 0 = iteratedDeriv k f 0 - iteratedDeriv k g 0 := by
    dsimp [h]
    exact iteratedDeriv_fun_sub (hfdiff.contDiffAt.of_le (by simp))
      (hgdiff.contDiffAt.of_le (by simp))
  have heq : iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
    rw [hsub] at hderiv_zero
    exact sub_eq_zero.mp hderiv_zero
  have hgvalue : iteratedDeriv k g 0 = putnam_1992_a4_solution k := by
    simpa [g] using putnam_1992_a4_model_deriv k
  exact heq.trans hgvalue
