import Mathlib

open MeasureTheory Set
open scoped Interval

noncomputable section

private abbrev putnam_1993_a5_p (x : ℝ) : ℝ := x ^ 3 - 3 * x + 1

private abbrev putnam_1993_a5_f (x : ℝ) : ℝ :=
  (((x ^ 2 - x) / putnam_1993_a5_p x) ^ 2)

private abbrev putnam_1993_a5_h (x : ℝ) : ℝ :=
  putnam_1993_a5_f x +
    x ^ 2 / (putnam_1993_a5_p x) ^ 2 +
    (x - 1) ^ 2 / (putnam_1993_a5_p x) ^ 2

private abbrev putnam_1993_a5_F (x : ℝ) : ℝ :=
  (-x ^ 2 + x) / putnam_1993_a5_p x

private abbrev putnam_1993_a5_T (x : ℝ) : ℝ := 1 / (1 - x)

private abbrev putnam_1993_a5_Tderiv (x : ℝ) : ℝ := 1 / (1 - x) ^ 2

private abbrev putnam_1993_a5_S (x : ℝ) : ℝ := 1 - 1 / x

private abbrev putnam_1993_a5_Sderiv (x : ℝ) : ℝ := 1 / x ^ 2

private lemma putnam_1993_a5_integral_Ioo_eq_interval
    (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ x in Set.Ioo a b, g x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le (f := g) hab]
  exact setIntegral_congr_set (Ioo_ae_eq_Ioc : Set.Ioo a b =ᵐ[volume] Set.Ioc a b)

private lemma putnam_1993_a5_p_ne_left_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (-100 : ℝ) (-10)) :
    putnam_1993_a5_p x ≠ 0 := by
  have hxle : x + 10 ≤ 0 := by linarith [hx.2]
  have hq_nonneg : 0 ≤ x ^ 2 - 10 * x + 100 := by
    nlinarith [sq_nonneg (x - 5)]
  have hprod := mul_nonpos_of_nonpos_of_nonneg hxle hq_nonneg
  have hcube : x ^ 3 + 1000 ≤ 0 := by
    nlinarith [hprod]
  have hlin : -3 * x + 1 ≤ 301 := by linarith [hx.1]
  have hpneg : putnam_1993_a5_p x < 0 := by
    unfold putnam_1993_a5_p
    nlinarith
  exact ne_of_lt hpneg

private lemma putnam_1993_a5_p_ne_left {x : ℝ}
    (hx : x ∈ uIcc (-100 : ℝ) (-10)) :
    putnam_1993_a5_p x ≠ 0 := by
  have hx' : x ∈ Set.Icc (-100 : ℝ) (-10) := by
    simpa [uIcc_of_le (by norm_num : (-100 : ℝ) ≤ -10)] using hx
  exact putnam_1993_a5_p_ne_left_Icc hx'

private lemma putnam_1993_a5_one_sub_ne_left {x : ℝ}
    (hx : x ∈ uIcc (-100 : ℝ) (-10)) :
    1 - x ≠ 0 := by
  have hx' : x ∈ Set.Icc (-100 : ℝ) (-10) := by
    simpa [uIcc_of_le (by norm_num : (-100 : ℝ) ≤ -10)] using hx
  have hpos : 0 < 1 - x := by linarith [hx'.2]
  exact hpos.ne'

private lemma putnam_1993_a5_x_ne_left {x : ℝ}
    (hx : x ∈ uIcc (-100 : ℝ) (-10)) :
    x ≠ 0 := by
  have hx' : x ∈ Set.Icc (-100 : ℝ) (-10) := by
    simpa [uIcc_of_le (by norm_num : (-100 : ℝ) ≤ -10)] using hx
  exact ne_of_lt (by linarith [hx'.2] : x < 0)

private lemma putnam_1993_a5_f_continuousOn {s : Set ℝ}
    (hp : ∀ x ∈ s, putnam_1993_a5_p x ≠ 0) :
    ContinuousOn putnam_1993_a5_f s := by
  unfold putnam_1993_a5_f
  have hn : ContinuousOn (fun x : ℝ => x ^ 2 - x) s := by fun_prop
  have hd : ContinuousOn putnam_1993_a5_p s := by
    unfold putnam_1993_a5_p
    fun_prop
  exact (hn.div hd hp).pow 2

private lemma putnam_1993_a5_T_hasDerivAt {x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt putnam_1993_a5_T (putnam_1993_a5_Tderiv x) x := by
  unfold putnam_1993_a5_T putnam_1993_a5_Tderiv
  have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub (hasDerivAt_id x)
  have hinv := hlin.inv hx
  convert hinv using 1
  · funext y
    simp [one_div]
  · ring_nf

private lemma putnam_1993_a5_S_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt putnam_1993_a5_S (putnam_1993_a5_Sderiv x) x := by
  unfold putnam_1993_a5_S putnam_1993_a5_Sderiv
  have hinv := (hasDerivAt_id x).inv hx
  convert (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub hinv using 1
  · funext y
    simp [one_div]
  · simp only [id_eq]
    ring_nf

private lemma putnam_1993_a5_Tderiv_continuousOn :
    ContinuousOn putnam_1993_a5_Tderiv (uIcc (-100 : ℝ) (-10)) := by
  unfold putnam_1993_a5_Tderiv
  refine continuousOn_const.div ?_ ?_
  · exact ((continuousOn_const.sub continuousOn_id).pow 2)
  · intro x hx
    exact pow_ne_zero 2 (putnam_1993_a5_one_sub_ne_left hx)

private lemma putnam_1993_a5_Sderiv_continuousOn :
    ContinuousOn putnam_1993_a5_Sderiv (uIcc (-100 : ℝ) (-10)) := by
  unfold putnam_1993_a5_Sderiv
  refine continuousOn_const.div ?_ ?_
  · exact continuousOn_id.pow 2
  · intro x hx
    exact pow_ne_zero 2 (putnam_1993_a5_x_ne_left hx)

private lemma putnam_1993_a5_f_continuousOn_T_image :
    ContinuousOn putnam_1993_a5_f
      (putnam_1993_a5_T '' uIcc (-100 : ℝ) (-10)) := by
  refine putnam_1993_a5_f_continuousOn ?_
  rintro y ⟨x, hx, rfl⟩
  have h1 := putnam_1993_a5_one_sub_ne_left hx
  have hpT : putnam_1993_a5_p (putnam_1993_a5_T x) =
      -putnam_1993_a5_p x / (1 - x) ^ 3 := by
    unfold putnam_1993_a5_p putnam_1993_a5_T
    field_simp [h1]
    ring
  rw [hpT]
  exact div_ne_zero (neg_ne_zero.mpr (putnam_1993_a5_p_ne_left hx))
    (pow_ne_zero 3 h1)

private lemma putnam_1993_a5_f_continuousOn_S_image :
    ContinuousOn putnam_1993_a5_f
      (putnam_1993_a5_S '' uIcc (-100 : ℝ) (-10)) := by
  refine putnam_1993_a5_f_continuousOn ?_
  rintro y ⟨x, hx, rfl⟩
  have hx0 := putnam_1993_a5_x_ne_left hx
  have hpS : putnam_1993_a5_p (putnam_1993_a5_S x) =
      -putnam_1993_a5_p x / x ^ 3 := by
    unfold putnam_1993_a5_p putnam_1993_a5_S
    field_simp [hx0]
    ring
  rw [hpS]
  exact div_ne_zero (neg_ne_zero.mpr (putnam_1993_a5_p_ne_left hx))
    (pow_ne_zero 3 hx0)

private lemma putnam_1993_a5_T_integrand {x : ℝ} (hx : 1 - x ≠ 0) :
    putnam_1993_a5_f (putnam_1993_a5_T x) * putnam_1993_a5_Tderiv x =
      x ^ 2 / (putnam_1993_a5_p x) ^ 2 := by
  have hpT : putnam_1993_a5_p (putnam_1993_a5_T x) =
      -putnam_1993_a5_p x / (1 - x) ^ 3 := by
    unfold putnam_1993_a5_p putnam_1993_a5_T
    field_simp [hx]
    ring
  unfold putnam_1993_a5_f putnam_1993_a5_T putnam_1993_a5_Tderiv
  rw [hpT]
  field_simp [hx]
  ring

private lemma putnam_1993_a5_S_integrand {x : ℝ} (hx : x ≠ 0) :
    putnam_1993_a5_f (putnam_1993_a5_S x) * putnam_1993_a5_Sderiv x =
      (x - 1) ^ 2 / (putnam_1993_a5_p x) ^ 2 := by
  have hpS : putnam_1993_a5_p (putnam_1993_a5_S x) =
      -putnam_1993_a5_p x / x ^ 3 := by
    unfold putnam_1993_a5_p putnam_1993_a5_S
    field_simp [hx]
    ring
  unfold putnam_1993_a5_f putnam_1993_a5_S putnam_1993_a5_Sderiv
  rw [hpS]
  field_simp [hx]
  ring

private lemma putnam_1993_a5_second_interval :
    (∫ x in (1 / 101 : ℝ)..(1 / 11), putnam_1993_a5_f x) =
      ∫ x in (-100 : ℝ)..(-10), x ^ 2 / (putnam_1993_a5_p x) ^ 2 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := (-100 : ℝ)) (b := (-10 : ℝ))
    (f := putnam_1993_a5_T) (f' := putnam_1993_a5_Tderiv)
    (g := putnam_1993_a5_f)
    (fun x hx => putnam_1993_a5_T_hasDerivAt (putnam_1993_a5_one_sub_ne_left hx))
    putnam_1993_a5_Tderiv_continuousOn
    putnam_1993_a5_f_continuousOn_T_image
  have hsub' :
      (∫ x in (-100 : ℝ)..(-10),
          (putnam_1993_a5_f ∘ putnam_1993_a5_T) x * putnam_1993_a5_Tderiv x) =
        ∫ x in (1 / 101 : ℝ)..(1 / 11), putnam_1993_a5_f x := by
    norm_num [putnam_1993_a5_T] at hsub
    simpa [putnam_1993_a5_T] using hsub
  rw [← hsub']
  exact intervalIntegral.integral_congr fun x hx =>
    putnam_1993_a5_T_integrand (putnam_1993_a5_one_sub_ne_left hx)

private lemma putnam_1993_a5_third_interval :
    (∫ x in (101 / 100 : ℝ)..(11 / 10), putnam_1993_a5_f x) =
      ∫ x in (-100 : ℝ)..(-10), (x - 1) ^ 2 / (putnam_1993_a5_p x) ^ 2 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := (-100 : ℝ)) (b := (-10 : ℝ))
    (f := putnam_1993_a5_S) (f' := putnam_1993_a5_Sderiv)
    (g := putnam_1993_a5_f)
    (fun x hx => putnam_1993_a5_S_hasDerivAt (putnam_1993_a5_x_ne_left hx))
    putnam_1993_a5_Sderiv_continuousOn
    putnam_1993_a5_f_continuousOn_S_image
  have hsub' :
      (∫ x in (-100 : ℝ)..(-10),
          (putnam_1993_a5_f ∘ putnam_1993_a5_S) x * putnam_1993_a5_Sderiv x) =
        ∫ x in (101 / 100 : ℝ)..(11 / 10), putnam_1993_a5_f x := by
    norm_num [putnam_1993_a5_S] at hsub
    simpa [putnam_1993_a5_S] using hsub
  rw [← hsub']
  exact intervalIntegral.integral_congr fun x hx =>
    putnam_1993_a5_S_integrand (putnam_1993_a5_x_ne_left hx)

private lemma putnam_1993_a5_F_hasDerivAt {x : ℝ}
    (hp : putnam_1993_a5_p x ≠ 0) :
    HasDerivAt putnam_1993_a5_F (putnam_1993_a5_h x) x := by
  unfold putnam_1993_a5_F putnam_1993_a5_h putnam_1993_a5_f putnam_1993_a5_p
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hid.pow 2
  have hcube : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    simpa using hid.pow 3
  have hnum : HasDerivAt (fun y : ℝ => -y ^ 2 + y) (-2 * x + 1) x := by
    convert hsq.neg.add hid using 1
    ring
  have hlin3 : HasDerivAt (fun y : ℝ => 3 * y) 3 x := by
    simpa using hid.const_mul (3 : ℝ)
  have hden : HasDerivAt (fun y : ℝ => y ^ 3 - 3 * y + 1) (3 * x ^ 2 - 3) x := by
    convert (hcube.sub hlin3).add (hasDerivAt_const (x := x) (c := (1 : ℝ))) using 1
    ring
  convert hnum.div hden hp using 1
  field_simp [hp]
  ring

private lemma putnam_1993_a5_x_sq_over_p_sq_continuousOn_left :
    ContinuousOn
      (fun x : ℝ => x ^ 2 / (putnam_1993_a5_p x) ^ 2)
      (uIcc (-100 : ℝ) (-10)) := by
  have hpcont : ContinuousOn putnam_1993_a5_p (uIcc (-100 : ℝ) (-10)) := by
    unfold putnam_1993_a5_p
    fun_prop
  exact (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 2)
      (uIcc (-100 : ℝ) (-10))).div (hpcont.pow 2)
    (fun x hx => pow_ne_zero 2 (putnam_1993_a5_p_ne_left hx))

private lemma putnam_1993_a5_x_sub_one_sq_over_p_sq_continuousOn_left :
    ContinuousOn
      (fun x : ℝ => (x - 1) ^ 2 / (putnam_1993_a5_p x) ^ 2)
      (uIcc (-100 : ℝ) (-10)) := by
  have hpcont : ContinuousOn putnam_1993_a5_p (uIcc (-100 : ℝ) (-10)) := by
    unfold putnam_1993_a5_p
    fun_prop
  exact (by fun_prop : ContinuousOn (fun x : ℝ => (x - 1) ^ 2)
      (uIcc (-100 : ℝ) (-10))).div (hpcont.pow 2)
    (fun x hx => pow_ne_zero 2 (putnam_1993_a5_p_ne_left hx))

private lemma putnam_1993_a5_h_continuousOn_left :
    ContinuousOn putnam_1993_a5_h (uIcc (-100 : ℝ) (-10)) := by
  have hp : ∀ x ∈ uIcc (-100 : ℝ) (-10), putnam_1993_a5_p x ≠ 0 :=
    fun x hx => putnam_1993_a5_p_ne_left hx
  have hf : ContinuousOn putnam_1993_a5_f (uIcc (-100 : ℝ) (-10)) :=
    putnam_1993_a5_f_continuousOn hp
  exact (hf.add putnam_1993_a5_x_sq_over_p_sq_continuousOn_left).add
    putnam_1993_a5_x_sub_one_sq_over_p_sq_continuousOn_left

private lemma putnam_1993_a5_h_interval :
    (∫ x in (-100 : ℝ)..(-10), putnam_1993_a5_h x) =
      putnam_1993_a5_F (-10) - putnam_1993_a5_F (-100) := by
  have hderiv :
      ∀ x ∈ uIcc (-100 : ℝ) (-10),
        HasDerivAt putnam_1993_a5_F (putnam_1993_a5_h x) x := by
    intro x hx
    exact putnam_1993_a5_F_hasDerivAt (putnam_1993_a5_p_ne_left hx)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    putnam_1993_a5_h_continuousOn_left.intervalIntegrable

/--
Show that $\int_{-100}^{-10} (\frac{x^2-x}{x^3-3x+1})^2\,dx+\int_{\frac{1}{101}}^{\frac{1}{11}} (\frac{x^2-x}{x^3-3x+1})^2\,dx+\int_{\frac{101}{100}}^{\frac{11}{10}} (\frac{x^2-x}{x^3-3x+1})^2\,dx$ is a rational number.
-/
theorem putnam_1993_a5
: ¬Irrational ((∫ x in Set.Ioo (-100) (-10), (((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2)) + (∫ x in Set.Ioo (1 / 101) (1 / 11), (((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2)) + (∫ x in Set.Ioo (101 / 100) (11 / 10), (((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2))) :=
by
  change ¬Irrational
    ((∫ x in Set.Ioo (-100 : ℝ) (-10), putnam_1993_a5_f x) +
      (∫ x in Set.Ioo (1 / 101 : ℝ) (1 / 11), putnam_1993_a5_f x) +
      (∫ x in Set.Ioo (101 / 100 : ℝ) (11 / 10), putnam_1993_a5_f x))
  rw [putnam_1993_a5_integral_Ioo_eq_interval (-100 : ℝ) (-10)
      (by norm_num) putnam_1993_a5_f]
  rw [putnam_1993_a5_integral_Ioo_eq_interval (1 / 101 : ℝ) (1 / 11)
      (by norm_num) putnam_1993_a5_f]
  rw [putnam_1993_a5_integral_Ioo_eq_interval (101 / 100 : ℝ) (11 / 10)
      (by norm_num) putnam_1993_a5_f]
  rw [putnam_1993_a5_second_interval, putnam_1993_a5_third_interval]
  have hf_int : IntervalIntegrable putnam_1993_a5_f volume (-100 : ℝ) (-10) :=
    (putnam_1993_a5_f_continuousOn fun x hx => putnam_1993_a5_p_ne_left hx).intervalIntegrable
  have h2_int : IntervalIntegrable
      (fun x : ℝ => x ^ 2 / (putnam_1993_a5_p x) ^ 2) volume (-100 : ℝ) (-10) := by
    exact putnam_1993_a5_x_sq_over_p_sq_continuousOn_left.intervalIntegrable
  have h3_int : IntervalIntegrable
      (fun x : ℝ => (x - 1) ^ 2 / (putnam_1993_a5_p x) ^ 2) volume (-100 : ℝ) (-10) := by
    exact putnam_1993_a5_x_sub_one_sq_over_p_sq_continuousOn_left.intervalIntegrable
  have hsum :
      (∫ x in (-100 : ℝ)..(-10), putnam_1993_a5_f x) +
          (∫ x in (-100 : ℝ)..(-10), x ^ 2 / (putnam_1993_a5_p x) ^ 2) +
          (∫ x in (-100 : ℝ)..(-10), (x - 1) ^ 2 / (putnam_1993_a5_p x) ^ 2) =
        ∫ x in (-100 : ℝ)..(-10), putnam_1993_a5_h x := by
    rw [← intervalIntegral.integral_add hf_int h2_int]
    rw [← intervalIntegral.integral_add (hf_int.add h2_int) h3_int]
  rw [hsum, putnam_1993_a5_h_interval]
  have hrat : putnam_1993_a5_F (-10) - putnam_1993_a5_F (-100) =
      (((11131110 : ℚ) / 107634259 : ℚ) : ℝ) := by
    norm_num [putnam_1993_a5_F, putnam_1993_a5_p]
  rw [hrat]
  exact Rat.not_irrational ((11131110 : ℚ) / 107634259)
