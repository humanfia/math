import Mathlib

open MeasureTheory Set Filter
open scoped Topology ENNReal Interval

-- Note: uses (ℝ → ℝ) instead of (Set.Icc (0 : ℝ) 1 → ℝ)
noncomputable abbrev putnam_1980_a6_solution : ℝ := 1 / Real.exp 1
-- 1 / Real.exp 1

private lemma putnam_1980_a6_deriv_intervalIntegrable {f : ℝ → ℝ}
    (h : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable (deriv f) volume 0 1 := by
  have hcont : ContinuousOn (derivWithin f (Set.Icc (0 : ℝ) 1)) (Set.Icc 0 1) := by
    exact h.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by norm_num)
  have hintWithin :
      IntervalIntegrable (derivWithin f (Set.Icc (0 : ℝ) 1)) volume 0 1 := by
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  refine hintWithin.congr_ae ?_
  simp only [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

private lemma putnam_1980_a6_abs_deriv_sub_intervalIntegrable {f : ℝ → ℝ}
    (h : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun x => |deriv f x - f x|) volume 0 1 := by
  have hd : IntervalIntegrable (deriv f) volume 0 1 :=
    putnam_1980_a6_deriv_intervalIntegrable h
  have hf : IntervalIntegrable f volume 0 1 :=
    h.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  exact (hd.sub hf).abs

private lemma putnam_1980_a6_lower_bound {f : ℝ → ℝ}
    (hfC : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1) ∧ f 0 = 0 ∧ f 1 = 1) :
    (1 / Real.exp 1) ≤ (∫ x in Set.Ioo (0 : ℝ) 1, |deriv f x - f x|) := by
  let w : ℝ → ℝ := fun x => Real.exp (-x) * f x
  have hfcont : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1) := hfC.1
  have hwcont : ContDiffOn ℝ 1 w (Set.Icc (0 : ℝ) 1) := by
    dsimp [w]
    have hexp : ContDiffOn ℝ 1 (fun x : ℝ => Real.exp (-x)) (Set.Icc (0 : ℝ) 1) := by
      simpa using
        (((contDiff_const (c := (0 : ℝ))).sub contDiff_id).exp.contDiffOn
          (s := Set.Icc (0 : ℝ) 1))
    exact hexp.mul hfcont
  have hFTC : ∫ x in (0 : ℝ)..1, deriv w x = w 1 - w 0 :=
    intervalIntegral.integral_deriv_of_contDiffOn_Icc hwcont (by norm_num)
  have hpoint : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv w x| ≤ |deriv f x - f x| := by
    intro x hx
    have hfdiff : DifferentiableAt ℝ f x := by
      exact (hfcont.differentiableOn (by norm_num)).differentiableAt
        (Icc_mem_nhds hx.1 hx.2)
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1 : ℝ) x := by
      exact (hasDerivAt_id' x).neg
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1 : ℝ)) x :=
      hneg.exp
    have hmul :
        HasDerivAt w (Real.exp (-x) * (-1) * f x + Real.exp (-x) * deriv f x) x := by
      dsimp [w]
      exact hexp.mul hfdiff.hasDerivAt
    have hderivw : deriv w x = Real.exp (-x) * (deriv f x - f x) := by
      rw [hmul.deriv]
      ring
    rw [hderivw, abs_mul, abs_of_nonneg (Real.exp_nonneg (-x))]
    have hwle : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    simpa using mul_le_mul_of_nonneg_right hwle (abs_nonneg (deriv f x - f x))
  have hintw : IntervalIntegrable (fun x => |deriv w x|) volume 0 1 :=
    (putnam_1980_a6_deriv_intervalIntegrable hwcont).abs
  have hintf : IntervalIntegrable (fun x => |deriv f x - f x|) volume 0 1 :=
    putnam_1980_a6_abs_deriv_sub_intervalIntegrable hfcont
  have hmono :
      (∫ x in (0 : ℝ)..1, |deriv w x|) ≤
        ∫ x in (0 : ℝ)..1, |deriv f x - f x| :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hintw hintf hpoint
  have hleft : (1 / Real.exp 1) ≤ ∫ x in (0 : ℝ)..1, |deriv w x| := by
    have hw_eval : w 1 - w 0 = 1 / Real.exp 1 := by
      dsimp [w]
      rw [hfC.2.1, hfC.2.2]
      simp [Real.exp_neg]
    have habs : |∫ x in (0 : ℝ)..1, deriv w x| = 1 / Real.exp 1 := by
      rw [hFTC, hw_eval]
      exact abs_of_nonneg (by positivity)
    calc
      1 / Real.exp 1 = |∫ x in (0 : ℝ)..1, deriv w x| := habs.symm
      _ ≤ ∫ x in (0 : ℝ)..1, |deriv w x| :=
        intervalIntegral.abs_integral_le_integral_abs (show (0 : ℝ) ≤ 1 by norm_num)
  have hinterval : (1 / Real.exp 1) ≤ ∫ x in (0 : ℝ)..1, |deriv f x - f x| :=
    hleft.trans hmono
  rwa [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]

private noncomputable def putnam_1980_a6_familyCoeff (t : ℝ) : ℝ :=
  (1 / Real.exp 1) / (1 - Real.exp (-(t + 1)))

private noncomputable def putnam_1980_a6_family (t x : ℝ) : ℝ :=
  Real.exp x * putnam_1980_a6_familyCoeff t * (1 - Real.exp (-(t + 1) * x))

private noncomputable def putnam_1980_a6_values (n : ℕ) : ℝ :=
  ((1 / Real.exp 1) * (((n : ℝ) + 2) / ((n : ℝ) + 1))) *
    ((1 - Real.exp (-((n : ℝ) + 1))) / (1 - Real.exp (-((n : ℝ) + 2))))

private lemma putnam_1980_a6_exp_denom_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-(t + 1)) := by
  have hlt : Real.exp (-(t + 1)) < 1 := by
    calc
      Real.exp (-(t + 1)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  linarith

private lemma putnam_1980_a6_family_contDiff {t : ℝ} :
    ContDiffOn ℝ 1 (fun x : ℝ => putnam_1980_a6_family t x) (Set.Icc (0 : ℝ) 1) := by
  unfold putnam_1980_a6_family putnam_1980_a6_familyCoeff
  fun_prop

private lemma putnam_1980_a6_family_zero {t : ℝ} :
    putnam_1980_a6_family t 0 = 0 := by
  simp [putnam_1980_a6_family]

private lemma putnam_1980_a6_family_one {t : ℝ} (ht : 0 < t) :
    putnam_1980_a6_family t 1 = 1 := by
  have hden : 1 - Real.exp (-(t + 1)) ≠ 0 := (putnam_1980_a6_exp_denom_pos ht).ne'
  unfold putnam_1980_a6_family putnam_1980_a6_familyCoeff
  field_simp [hden, Real.exp_ne_zero]

private lemma putnam_1980_a6_family_hasDerivAt {t x : ℝ} :
    HasDerivAt (fun y : ℝ => putnam_1980_a6_family t y)
      (Real.exp x * putnam_1980_a6_familyCoeff t * (1 - Real.exp (-(t + 1) * x)) +
        Real.exp x * putnam_1980_a6_familyCoeff t *
          ((t + 1) * Real.exp (-(t + 1) * x))) x := by
  unfold putnam_1980_a6_family
  have hleft :
      HasDerivAt (fun y : ℝ => Real.exp y * putnam_1980_a6_familyCoeff t)
        (Real.exp x * putnam_1980_a6_familyCoeff t) x := by
    exact (Real.hasDerivAt_exp x).mul_const (putnam_1980_a6_familyCoeff t)
  have hlin : HasDerivAt (fun y : ℝ => -(t + 1) * y) (-(t + 1)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(t + 1))
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(t + 1) * y))
      (Real.exp (-(t + 1) * x) * (-(t + 1))) x :=
    hlin.exp
  have hright : HasDerivAt (fun y : ℝ => 1 - Real.exp (-(t + 1) * y))
      ((t + 1) * Real.exp (-(t + 1) * x)) x := by
    convert (hexp.const_sub 1) using 1
    ring
  convert hleft.mul hright using 1

private lemma putnam_1980_a6_family_deriv_sub {t x : ℝ} :
    deriv (fun y : ℝ => putnam_1980_a6_family t y) x - putnam_1980_a6_family t x =
      ((1 / Real.exp 1) * (t + 1) / (1 - Real.exp (-(t + 1)))) *
        Real.exp (-t * x) := by
  rw [putnam_1980_a6_family_hasDerivAt.deriv]
  unfold putnam_1980_a6_family putnam_1980_a6_familyCoeff
  ring_nf
  have hsplit : Real.exp (-(t * x) - x) = (Real.exp x)⁻¹ * Real.exp (-(t * x)) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    ring_nf
  rw [hsplit]
  field_simp [Real.exp_ne_zero]

private lemma putnam_1980_a6_integral_exp_neg_mul (t : ℝ) (ht : t ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.exp (-t * x) = (1 - Real.exp (-t)) / t := by
  have hcont : ContinuousOn (fun x : ℝ => (-1 / t) * Real.exp (-t * x)) (Set.Icc 0 1) := by
    fun_prop
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => (-1 / t) * Real.exp (-t * y)) (Real.exp (-t * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => -t * y) (-t) x := by
      simpa using (hasDerivAt_id x).const_mul (-t)
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-t * y))
        (Real.exp (-t * x) * (-t)) x :=
      hlin.exp
    have hmul := hexp.const_mul (-1 / t)
    convert hmul using 1
    field_simp [ht]
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (-t * x)) volume 0 1 := by
    exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-t * x)).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (E := ℝ)
    (a := (0 : ℝ)) (b := 1) (by norm_num) hcont hderiv hint
  rw [h]
  field_simp [ht]
  simp [Real.exp_zero]
  ring

private lemma putnam_1980_a6_family_integral {t : ℝ} (ht : 0 < t) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
        |deriv (fun y : ℝ => putnam_1980_a6_family t y) x -
          putnam_1980_a6_family t x|) =
      ((1 / Real.exp 1) * (t + 1) / (1 - Real.exp (-(t + 1)))) *
        ((1 - Real.exp (-t)) / t) := by
  have hden : 0 < 1 - Real.exp (-(t + 1)) := putnam_1980_a6_exp_denom_pos ht
  have hcoef_nonneg : 0 ≤ (1 / Real.exp 1) * (t + 1) /
      (1 - Real.exp (-(t + 1))) := by
    positivity
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  have hcongr :
      Set.EqOn
        (fun x : ℝ =>
          |deriv (fun y : ℝ => putnam_1980_a6_family t y) x -
            putnam_1980_a6_family t x|)
        (fun x : ℝ =>
          ((1 / Real.exp 1) * (t + 1) / (1 - Real.exp (-(t + 1)))) *
            Real.exp (-t * x))
        (Set.uIcc (0 : ℝ) 1) := by
    intro x hx
    change
      |deriv (fun y : ℝ => putnam_1980_a6_family t y) x -
          putnam_1980_a6_family t x| =
        ((1 / Real.exp 1) * (t + 1) / (1 - Real.exp (-(t + 1)))) *
          Real.exp (-t * x)
    rw [putnam_1980_a6_family_deriv_sub]
    exact abs_of_nonneg (by positivity)
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral.integral_const_mul]
  rw [putnam_1980_a6_integral_exp_neg_mul t ht.ne']

private lemma putnam_1980_a6_values_tendsto :
    Tendsto putnam_1980_a6_values atTop (nhds (1 / Real.exp 1)) := by
  have ht1_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    exact tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht2_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    exact tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ))
  have hexp1 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (nhds 0) := by
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht1_atTop)
  have hexp2 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 2))) atTop (nhds 0) := by
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht2_atTop)
  have hinv1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) atTop (nhds 0) := by
    exact tendsto_inv_atTop_zero.comp ht1_atTop
  have hratio1 :
      Tendsto (fun n : ℕ => ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    have hsum : Tendsto (fun n : ℕ => 1 + (((n : ℝ) + 1)⁻¹)) atTop
        (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv1
    convert hsum using 1
    · ext n
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]
      ring_nf
    · ring_nf
  have hnum : Tendsto (fun n : ℕ => 1 - Real.exp (-((n : ℝ) + 1))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hexp1
  have hden : Tendsto (fun n : ℕ => 1 - Real.exp (-((n : ℝ) + 2))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hexp2
  have hratio2 : Tendsto
      (fun n : ℕ => (1 - Real.exp (-((n : ℝ) + 1))) /
        (1 - Real.exp (-((n : ℝ) + 2)))) atTop (nhds 1) := by
    have := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    rw [div_one] at this
    exact this
  unfold putnam_1980_a6_values
  convert ((tendsto_const_nhds.mul hratio1).mul hratio2) using 1
  ring_nf

private lemma putnam_1980_a6_upper_bound (C : Set (ℝ → ℝ))
    (hC : C = {f : ℝ → ℝ |
      ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1})
    {u : ℝ}
    (hu : ∀ f ∈ C, u ≤ (∫ x in Set.Ioo 0 1, |deriv f x - f x|)) :
    u ≤ 1 / Real.exp 1 := by
  have hleV : ∀ n : ℕ, u ≤ putnam_1980_a6_values n := by
    intro n
    let t : ℝ := (n : ℝ) + 1
    have ht : 0 < t := by
      dsimp [t]
      positivity
    have hmem : (fun x : ℝ => putnam_1980_a6_family t x) ∈ C := by
      rw [hC]
      exact ⟨putnam_1980_a6_family_contDiff, putnam_1980_a6_family_zero,
        putnam_1980_a6_family_one ht⟩
    have h := hu (fun x : ℝ => putnam_1980_a6_family t x) hmem
    have hInt := putnam_1980_a6_family_integral ht
    rw [hInt] at h
    change u ≤ putnam_1980_a6_values n
    convert h using 1
    unfold putnam_1980_a6_values t
    ring_nf
  exact ge_of_tendsto' putnam_1980_a6_values_tendsto hleV

/--
Let $C$ be the class of all real valued continuously differentiable functions $f$ on the interval $0 \leq x \leq 1$ with $f(0)=0$ and $f(1)=1$. Determine the largest real number $u$ such that $u \leq \int_0^1|f'(x)-f(x)|\,dx$ for all $f$ in $C$.
-/
theorem putnam_1980_a6
    (C : Set (ℝ → ℝ))
    (hC : C = {f : ℝ → ℝ | ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1}) :
    IsGreatest
      {(u : ℝ) | ∀ f ∈ C, u ≤ (∫ x in Set.Ioo 0 1, |deriv f x - f x|)}
      putnam_1980_a6_solution :=
by
  constructor
  · intro f hf
    rw [hC] at hf
    simpa [putnam_1980_a6_solution] using putnam_1980_a6_lower_bound hf
  · intro u hu
    simpa [putnam_1980_a6_solution] using putnam_1980_a6_upper_bound C hC hu
