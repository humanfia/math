import Mathlib

open Nat Set MeasureTheory Topology Filter

private lemma putnam_1973_b4_interval_ineq
    (f : ℝ → ℝ)
    (hf_contdiff : ContDiff ℝ 1 f)
    (hf_deriv : ∀ x : ℝ, 0 < deriv f x ∧ deriv f x ≤ 1)
    (hf0 : f 0 = 0) :
    (∫ x in (0 : ℝ)..1, f x)^2 ≥ ∫ x in (0 : ℝ)..1, (f x)^3 := by
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hf_cont : Continuous f := hf_contdiff.continuous
  have hf_cont_on : ContinuousOn f (Icc (0 : ℝ) 1) := hf_cont.continuousOn
  have hf_diff : Differentiable ℝ f := hf_contdiff.differentiable (by norm_num)
  have hstrict : StrictMono f := strictMono_of_deriv_pos fun x => (hf_deriv x).1
  have hnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := by
    intro x hx
    rw [← hf0]
    exact hstrict.monotone hx.1
  have hf_int01 : IntegrableOn f (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one] using
      (hf_cont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1))
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    simpa [F, uIcc_of_le zero_le_one] using
      (intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hf_int01)
  have hF0 : F 0 = 0 := by simp [F]
  have hF_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (f x) x := by
    have hInt : IntervalIntegrable f volume (0 : ℝ) x := by
      have hsub : Icc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc le_rfl (le_of_lt hx.2)
      exact ContinuousOn.intervalIntegrable_of_Icc (le_of_lt hx.1)
        (hf_cont.continuousOn.mono hsub)
    have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
      hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)
    exact intervalIntegral.integral_hasDerivAt_right hInt hmeas hf_cont.continuousAt
  have hGmono : MonotoneOn (fun x => 2 * F x - f x ^ 2) (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) ?hcont ?hdiff ?hderiv
    · exact (continuousOn_const.mul hF_cont).sub (hf_cont_on.pow 2)
    · intro x hx
      have hxIoo : x ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
      have hFd : DifferentiableAt ℝ F x := (hF_deriv hxIoo).differentiableAt
      exact (((differentiableAt_const (2 : ℝ)).mul hFd).sub ((hf_diff x).pow 2)).differentiableWithinAt
    · intro x hx
      have hxIoo : x ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩
      have hder :
          deriv (fun x => 2 * F x - f x ^ 2) x =
            2 * f x - 2 * f x * deriv f x := by
        have hFd := hF_deriv hxIoo
        have hf_at := hf_diff x
        have hderiv_calc :
            HasDerivAt (fun x => 2 * F x - f x ^ 2)
              (2 * f x - 2 * f x * deriv f x) x := by
          convert ((hFd.const_mul (2 : ℝ)).sub (hf_at.hasDerivAt.pow 2)) using 1
          ring
        exact hderiv_calc.deriv
      rw [hder]
      have hfx : 0 ≤ f x := hnonneg x hxIcc
      have hle : deriv f x ≤ 1 := (hf_deriv x).2
      nlinarith
  have hsq : ∀ x ∈ Icc (0 : ℝ) 1, f x ^ 2 ≤ 2 * F x := by
    intro x hx
    have hGle := hGmono (by simp) hx hx.1
    simp [F, hf0] at hGle
    nlinarith
  have hpoint : ∀ x ∈ Icc (0 : ℝ) 1, f x ^ 3 ≤ 2 * f x * F x := by
    intro x hx
    have hfx : 0 ≤ f x := hnonneg x hx
    have hsqx : f x ^ 2 ≤ 2 * F x := hsq x hx
    have hmul := mul_le_mul_of_nonneg_left hsqx hfx
    nlinarith
  have hf3_int : IntervalIntegrable (fun x => f x ^ 3) volume (0 : ℝ) 1 := by
    exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hf_cont_on.pow 3)
  have h2fF_int : IntervalIntegrable (fun x => 2 * f x * F x) volume (0 : ℝ) 1 := by
    exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      ((continuousOn_const.mul hf_cont_on).mul hF_cont)
  have hle_int :
      ∫ x in (0 : ℝ)..1, f x ^ 3 ≤ ∫ x in (0 : ℝ)..1, 2 * f x * F x := by
    exact intervalIntegral.integral_mono_on zero_le_one hf3_int h2fF_int hpoint
  have hFTC :
      ∫ x in (0 : ℝ)..1, 2 * f x * F x = F 1 ^ 2 := by
    have hHcont : ContinuousOn (fun x => F x ^ 2) (Icc (0 : ℝ) 1) := hF_cont.pow 2
    have hHderiv :
        ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => F x ^ 2) (2 * f x * F x) x := by
      intro x hx
      have hFd := hF_deriv hx
      convert hFd.pow 2 using 1
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (a := (0 : ℝ)) (b := 1) (f := fun x => F x ^ 2)
      (f' := fun x => 2 * f x * F x) zero_le_one hHcont hHderiv h2fF_int
    simpa [hF0] using h
  calc
    ∫ x in (0 : ℝ)..1, f x ^ 3 ≤ ∫ x in (0 : ℝ)..1, 2 * f x * F x := hle_int
    _ = F 1 ^ 2 := hFTC
    _ = (∫ x in (0 : ℝ)..1, f x)^2 := by rfl

-- Note: Boosted domain to ℝ, which is fine because you can extend any such function f from [0,1] to ℝ satisfying the same properties. There may be multiple correct answers.
abbrev putnam_1973_b4_solution : ℝ → ℝ := fun x => x
-- (fun x => x)
/--
Suppose $f$ is a function on $[0,1]$ with continuous derivative satisfying $0 < f'(x) \leq 1$ and $f 0 = 0$. Prove that $\left[\int_0^1 f(x) dx\right]]^2 \geq \int_0^1 (f(x))^3 dx$, and find an example where equality holds.
-/
theorem putnam_1973_b4
(f : ℝ → ℝ)
(hprop : (ℝ → ℝ) → Prop)
(hprop_def : hprop = fun g => ContDiff ℝ 1 g ∧ (∀ x : ℝ, 0 < deriv g x ∧ deriv g x ≤ 1) ∧ g 0 = 0)
(hf : hprop f)
: (∫ x in Icc 0 1, f x)^2 ≥ ∫ x in Icc 0 1, (f x)^3 ∧ (hprop putnam_1973_b4_solution ∧ (∫ x in Icc 0 1, putnam_1973_b4_solution x)^2 = ∫ x in Icc 0 1, (putnam_1973_b4_solution x)^3) :=
by
  rw [hprop_def] at hf ⊢
  rcases hf with ⟨hf_contdiff, hf_deriv, hf0⟩
  constructor
  · have hinterval := putnam_1973_b4_interval_ineq f hf_contdiff hf_deriv hf0
    have hset_f :
        (∫ x in Icc (0 : ℝ) 1, f x) = ∫ x in (0 : ℝ)..1, f x := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hset_f3 :
        (∫ x in Icc (0 : ℝ) 1, (f x)^3) = ∫ x in (0 : ℝ)..1, (f x)^3 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [hset_f, hset_f3]
    exact hinterval
  · constructor
    · constructor
      · try simp only [putnam_1973_b4_solution]
        fun_prop
      · constructor
        · intro x
          change 0 < deriv (fun x : ℝ => x) x ∧ deriv (fun x : ℝ => x) x ≤ 1
          rw [deriv_id'']
          norm_num
        · rfl
    · dsimp [putnam_1973_b4_solution]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      norm_num
