import Mathlib

open MeasureTheory Set intervalIntegral

noncomputable abbrev putnam_1989_a2_solution : ℝ → ℝ → ℝ :=
  fun a b : ℝ => (Real.exp (a ^ 2 * b ^ 2) - 1) / (a * b)

private lemma putnam_1989_a2_max_left {a b x y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : a * y ≤ b * x) :
    max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2) = b ^ 2 * x ^ 2 := by
  have hsq0 : (a * y) * (a * y) ≤ (b * x) * (b * x) :=
    mul_self_le_mul_self (mul_nonneg ha hy) h
  have hsq : a ^ 2 * y ^ 2 ≤ b ^ 2 * x ^ 2 := by
    nlinarith [hsq0]
  exact max_eq_left hsq

private lemma putnam_1989_a2_max_right {a b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : b * x ≤ a * y) :
    max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2) = a ^ 2 * y ^ 2 := by
  have hsq0 : (b * x) * (b * x) ≤ (a * y) * (a * y) :=
    mul_self_le_mul_self (mul_nonneg hb hx) h
  have hsq : b ^ 2 * x ^ 2 ≤ a ^ 2 * y ^ 2 := by
    nlinarith [hsq0]
  exact max_eq_right hsq

private lemma putnam_1989_a2_linear_left {a b x y : ℝ} (ha : 0 < a)
    (hy : y ≤ (b / a) * x) : a * y ≤ b * x := by
  have h := mul_le_mul_of_nonneg_left hy ha.le
  have hsimp : a * ((b / a) * x) = b * x := by
    field_simp [ha.ne']
  simpa [hsimp] using h

private lemma putnam_1989_a2_linear_right {a b x y : ℝ} (ha : 0 < a)
    (hy : (b / a) * x ≤ y) : b * x ≤ a * y := by
  have h := mul_le_mul_of_nonneg_left hy ha.le
  have hsimp : a * ((b / a) * x) = b * x := by
    field_simp [ha.ne']
  linarith

private lemma putnam_1989_a2_split_point_le {a b x : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hx : x ≤ a) : (b / a) * x ≤ b := by
  have hba : 0 ≤ b / a := div_nonneg hb ha.le
  calc
    (b / a) * x ≤ (b / a) * a := mul_le_mul_of_nonneg_left hx hba
    _ = b := by
      field_simp [ha.ne']

private lemma putnam_1989_a2_G_continuousOn (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun x : ℝ => ∫ y in (b / a) * x..b, Real.exp (a ^ 2 * y ^ 2))
      (Set.Icc 0 a) := by
  let f : ℝ → ℝ := fun y => Real.exp (a ^ 2 * y ^ 2)
  have hfcont : Continuous f := by
    fun_prop
  have hfint : IntegrableOn f (Set.uIcc (0 : ℝ) b) volume := by
    rw [Set.uIcc_of_le hb.le]
    exact hfcont.integrableOn_Icc
  have hprim : ContinuousOn (fun u => ∫ y in u..b, f y) (Set.uIcc (0 : ℝ) b) :=
    intervalIntegral.continuousOn_primitive_interval_left hfint
  have hmap : Set.MapsTo (fun x : ℝ => (b / a) * x) (Set.Icc 0 a)
      (Set.uIcc (0 : ℝ) b) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hxa : x ≤ a := hx.2
    have hs0 : 0 ≤ (b / a) * x := mul_nonneg (div_nonneg hb.le ha.le) hx0
    have hsb : (b / a) * x ≤ b := putnam_1989_a2_split_point_le ha hb.le hxa
    simpa [Set.uIcc_of_le hb.le] using And.intro hs0 hsb
  simpa [f, Function.comp_def] using hprim.comp
    (by fun_prop : ContinuousOn (fun x : ℝ => (b / a) * x) (Set.Icc 0 a)) hmap

private lemma putnam_1989_a2_expterm_deriv (a b x : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    HasDerivAt (fun x : ℝ => (Real.exp (b ^ 2 * x ^ 2) - 1) / (2 * a * b))
      ((b / a) * x * Real.exp (b ^ 2 * x ^ 2)) x := by
  have hpow : HasDerivAt (fun x : ℝ => b ^ 2 * x ^ 2) (2 * b ^ 2 * x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (b ^ 2)) using 1
    ring
  have hsub := hpow.exp.sub_const 1
  convert hsub.div_const (2 * a * b) using 1
  field_simp [ha, hb]

private lemma putnam_1989_a2_first_integral (a b : ℝ) (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, (b / a) * x * Real.exp (b ^ 2 * x ^ 2) =
      (Real.exp (a ^ 2 * b ^ 2) - 1) / (2 * a * b) := by
  by_cases hb : b = 0
  · subst hb
    simp
  have hderiv :
      ∀ x ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun x : ℝ => (Real.exp (b ^ 2 * x ^ 2) - 1) / (2 * a * b))
          ((b / a) * x * Real.exp (b ^ 2 * x ^ 2)) x := by
    intro x hx
    exact putnam_1989_a2_expterm_deriv a b x ha.ne' hb
  have hint : IntervalIntegrable (fun x : ℝ => (b / a) * x * Real.exp (b ^ 2 * x ^ 2))
      volume 0 a := by
    exact (by fun_prop : Continuous (fun x : ℝ => (b / a) * x * Real.exp (b ^ 2 * x ^ 2))).intervalIntegrable 0 a
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  calc
    ∫ x in (0 : ℝ)..a, (b / a) * x * Real.exp (b ^ 2 * x ^ 2)
        = (Real.exp (b ^ 2 * a ^ 2) - 1) / (2 * a * b) -
            (Real.exp (b ^ 2 * 0 ^ 2) - 1) / (2 * a * b) := hftc
    _ = (Real.exp (a ^ 2 * b ^ 2) - 1) / (2 * a * b) := by
      simp [Real.exp_zero]
      ring_nf

private lemma putnam_1989_a2_inner (a b x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    ∫ y in Set.Ioo (0 : ℝ) b, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2)) =
      (b / a) * x * Real.exp (b ^ 2 * x ^ 2) +
        ∫ y in (b / a) * x..b, Real.exp (a ^ 2 * y ^ 2) := by
  let s : ℝ := (b / a) * x
  have hs0 : 0 ≤ s := by
    exact mul_nonneg (div_nonneg hb.le ha.le) hx0
  have hsb : s ≤ b := putnam_1989_a2_split_point_le ha hb.le hxa
  have hcont_main : Continuous (fun y : ℝ => Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2))) := by
    fun_prop
  have hleft_int : IntervalIntegrable
      (fun y : ℝ => Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2))) volume 0 s :=
    hcont_main.intervalIntegrable 0 s
  have hright_int : IntervalIntegrable
      (fun y : ℝ => Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2))) volume s b :=
    hcont_main.intervalIntegrable s b
  have hsplit :
      ∫ y in (0 : ℝ)..b, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2)) =
        (∫ y in (0 : ℝ)..s, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2))) +
          (∫ y in s..b, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2))) := by
    simpa [s] using (intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int).symm
  have hleft :
      ∫ y in (0 : ℝ)..s, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2)) =
        ∫ y in (0 : ℝ)..s, Real.exp (b ^ 2 * x ^ 2) := by
    refine intervalIntegral.integral_congr ?_
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) s := by
      simpa [Set.uIcc_of_le hs0] using hy
    have hy0 : 0 ≤ y := hy'.1
    have hys : y ≤ s := hy'.2
    have hlin : a * y ≤ b * x := putnam_1989_a2_linear_left ha hys
    simp [putnam_1989_a2_max_left ha.le hy0 hlin]
  have hright :
      ∫ y in s..b, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2)) =
        ∫ y in s..b, Real.exp (a ^ 2 * y ^ 2) := by
    refine intervalIntegral.integral_congr ?_
    intro y hy
    have hy' : y ∈ Set.Icc s b := by
      simpa [Set.uIcc_of_le hsb] using hy
    have hys : s ≤ y := hy'.1
    have hy0 : 0 ≤ y := hs0.trans hys
    have hlin : b * x ≤ a * y := putnam_1989_a2_linear_right ha hys
    simp [putnam_1989_a2_max_right hb.le hx0 hlin]
  calc
    ∫ y in Set.Ioo (0 : ℝ) b, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2))
        = ∫ y in (0 : ℝ)..b, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2)) := by
          rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    _ = (∫ y in (0 : ℝ)..s, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2))) +
          (∫ y in s..b, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2))) := hsplit
    _ = (∫ y in (0 : ℝ)..s, Real.exp (b ^ 2 * x ^ 2)) +
          (∫ y in s..b, Real.exp (a ^ 2 * y ^ 2)) := by
          exact congrArg₂ (fun u v : ℝ => u + v) hleft hright
    _ = (b / a) * x * Real.exp (b ^ 2 * x ^ 2) +
          ∫ y in (b / a) * x..b, Real.exp (a ^ 2 * y ^ 2) := by
          have hconst :
              ∫ y in (0 : ℝ)..s, Real.exp (b ^ 2 * x ^ 2) =
                s * Real.exp (b ^ 2 * x ^ 2) := by
            simp [intervalIntegral.integral_const, smul_eq_mul]
          rw [hconst]

private lemma putnam_1989_a2_second_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..a, (∫ y in (b / a) * x..b, Real.exp (a ^ 2 * y ^ 2)) =
      (Real.exp (a ^ 2 * b ^ 2) - 1) / (2 * a * b) := by
  let f : ℝ → ℝ := fun y => Real.exp (a ^ 2 * y ^ 2)
  let G : ℝ → ℝ := fun x => ∫ y in (b / a) * x..b, f y
  let K : ℝ → ℝ := fun x => x * G x + (Real.exp (b ^ 2 * x ^ 2) - 1) / (2 * a * b)
  have hfcont : Continuous f := by
    fun_prop
  have hGcont : ContinuousOn G (Set.Icc 0 a) := by
    simpa [G, f] using putnam_1989_a2_G_continuousOn a b ha hb
  have hKcont : ContinuousOn K (Set.Icc 0 a) := by
    have hEcont : ContinuousOn
        (fun x : ℝ => (Real.exp (b ^ 2 * x ^ 2) - 1) / (2 * a * b)) (Set.Icc 0 a) := by
      fun_prop
    exact (continuousOn_id.mul hGcont).add hEcont
  have hKderiv : ∀ x ∈ Set.Ioo (0 : ℝ) a, HasDerivAt K (G x) x := by
    intro x hx
    let s : ℝ := (b / a) * x
    have hfint : IntervalIntegrable f volume s b := hfcont.intervalIntegrable s b
    have hleft := intervalIntegral.integral_hasDerivAt_left hfint
      (hfcont.stronglyMeasurableAtFilter volume (nhds s)) hfcont.continuousAt
    have hsderiv : HasDerivAt (fun x : ℝ => (b / a) * x) (b / a) x := by
      simpa using (hasDerivAt_id x).const_mul (b / a)
    have hG : HasDerivAt G (-(b / a) * f s) x := by
      dsimp [G]
      convert hleft.comp x hsderiv using 1 <;> first | rfl | ring
    have hid : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
    have hprod := hid.mul hG
    have hE := putnam_1989_a2_expterm_deriv a b x ha.ne' hb.ne'
    dsimp [K]
    convert hprod.add hE using 1
    simp [G, f, s]
    have harg : a ^ 2 * ((b / a) * x) ^ 2 = b ^ 2 * x ^ 2 := by
      field_simp [ha.ne']
    rw [harg]
    ring
  have hGint : IntervalIntegrable G volume 0 a :=
    hGcont.intervalIntegrable_of_Icc ha.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hKcont hKderiv hGint
  have hs_a : (b / a) * a = b := by
    field_simp [ha.ne']
  have harg : b ^ 2 * a ^ 2 = a ^ 2 * b ^ 2 := by
    ring
  calc
    ∫ x in (0 : ℝ)..a, (∫ y in (b / a) * x..b, Real.exp (a ^ 2 * y ^ 2))
        = K a - K 0 := hftc
    _ = (Real.exp (a ^ 2 * b ^ 2) - 1) / (2 * a * b) := by
      simp [K, G, f, hs_a, harg, Real.exp_zero]
/--
Evaluate $\int_0^a \int_0^b e^{\max\{b^2x^2,a^2y^2\}}\,dy\,dx$ where $a$ and $b$ are positive.
-/
theorem putnam_1989_a2
(a b : ℝ)
(abpos : a > 0 ∧ b > 0)
: ∫ x in Set.Ioo 0 a, ∫ y in Set.Ioo 0 b, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2)) = putnam_1989_a2_solution a b :=
by
  rcases abpos with ⟨ha, hb⟩
  let inner : ℝ → ℝ :=
    fun x => ∫ y in Set.Ioo (0 : ℝ) b, Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2))
  let P : ℝ → ℝ := fun x => (b / a) * x * Real.exp (b ^ 2 * x ^ 2)
  let G : ℝ → ℝ := fun x => ∫ y in (b / a) * x..b, Real.exp (a ^ 2 * y ^ 2)
  have hto_interval :
      ∫ x in Set.Ioo (0 : ℝ) a, inner x = ∫ x in (0 : ℝ)..a, inner x := by
    rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
  have hsplit_outer :
      ∫ x in (0 : ℝ)..a, inner x = ∫ x in (0 : ℝ)..a, P x + G x := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) a := by
      simpa [Set.uIcc_of_le ha.le] using hx
    simpa [inner, P, G] using putnam_1989_a2_inner a b x ha hb hx'.1 hx'.2
  have hPint : IntervalIntegrable P volume 0 a := by
    exact (by fun_prop : Continuous P).intervalIntegrable 0 a
  have hGcont : ContinuousOn G (Set.Icc 0 a) := by
    simpa [G] using putnam_1989_a2_G_continuousOn a b ha hb
  have hGint : IntervalIntegrable G volume 0 a :=
    hGcont.intervalIntegrable_of_Icc ha.le
  have hadd :
      ∫ x in (0 : ℝ)..a, P x + G x =
        (∫ x in (0 : ℝ)..a, P x) + (∫ x in (0 : ℝ)..a, G x) := by
    exact intervalIntegral.integral_add hPint hGint
  calc
    ∫ x in Set.Ioo (0 : ℝ) a, ∫ y in Set.Ioo (0 : ℝ) b,
        Real.exp (max (b ^ 2 * x ^ 2) (a ^ 2 * y ^ 2))
        = ∫ x in Set.Ioo (0 : ℝ) a, inner x := rfl
    _ = ∫ x in (0 : ℝ)..a, inner x := hto_interval
    _ = ∫ x in (0 : ℝ)..a, P x + G x := hsplit_outer
    _ = (∫ x in (0 : ℝ)..a, P x) + (∫ x in (0 : ℝ)..a, G x) := hadd
    _ = putnam_1989_a2_solution a b := by
      rw [putnam_1989_a2_first_integral a b ha, putnam_1989_a2_second_integral a b ha hb]
      simp [putnam_1989_a2_solution]
      field_simp [ha.ne', hb.ne']
      ring
