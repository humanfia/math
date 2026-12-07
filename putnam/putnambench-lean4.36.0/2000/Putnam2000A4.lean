import Mathlib

open Topology Filter MeasureTheory Set
open scoped Interval

private lemma putnam_2000_a4_phase_plus_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2 + y) (2 * x + 1) x := by
  simpa [pow_two, two_mul, add_assoc, add_comm, add_left_comm] using
    (((hasDerivAt_id x).fun_mul (hasDerivAt_id x)).fun_add (hasDerivAt_id x))

private lemma putnam_2000_a4_phase_minus_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2 - y) (2 * x - 1) x := by
  simpa [pow_two, two_mul, add_assoc, add_comm, add_left_comm] using
    (((hasDerivAt_id x).fun_mul (hasDerivAt_id x)).fun_sub (hasDerivAt_id x))

private lemma putnam_2000_a4_lin_plus_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * y + 1) 2 x := by
  simpa using (((hasDerivAt_id x).const_mul (2 : ℝ)).add_const 1)

private lemma putnam_2000_a4_lin_minus_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x := by
  simpa using (((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1)

private lemma putnam_2000_a4_inv_lin_plus_deriv {x : ℝ} (hx : 2 * x + 1 ≠ 0) :
    HasDerivAt (fun y : ℝ => (2 * y + 1)⁻¹) (-2 / (2 * x + 1) ^ 2) x := by
  exact (putnam_2000_a4_lin_plus_deriv x).inv hx

private lemma putnam_2000_a4_inv_lin_minus_deriv {x : ℝ} (hx : 2 * x - 1 ≠ 0) :
    HasDerivAt (fun y : ℝ => (2 * y - 1)⁻¹) (-2 / (2 * x - 1) ^ 2) x := by
  exact (putnam_2000_a4_lin_minus_deriv x).inv hx

private lemma putnam_2000_a4_tail_dom_integrable :
    IntegrableOn (fun x : ℝ => 2 * x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) := by
  exact (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (by norm_num)).const_mul 2

private lemma putnam_2000_a4_phase_plus_tail_integrable :
    IntegrableOn (fun x : ℝ => (-2 / (2 * x + 1) ^ 2) * Real.sin (x ^ 2 + x))
      (Ioi (1 : ℝ)) := by
  refine Integrable.mono' putnam_2000_a4_tail_dom_integrable ?meas ?bound
  · have hcont :
        ContinuousOn
          (fun x : ℝ => (-2 / (2 * x + 1) ^ 2) * Real.sin (x ^ 2 + x))
          (Ioi (1 : ℝ)) := by
      refine ContinuousOn.fun_mul ?quot ?sin
      · refine ContinuousOn.div₀ ?num ?den ?h0
        · fun_prop
        · fun_prop
        · intro x hx
          have hx' : (1 : ℝ) < x := hx
          have hxpos : 0 < 2 * x + 1 := by nlinarith
          exact pow_ne_zero 2 hxpos.ne'
      · fun_prop
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (1 : ℝ) < x := hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx'
    have hdenpos : 0 < (2 * x + 1) ^ 2 := sq_pos_of_ne_zero (by nlinarith)
    have hxsqpos : 0 < x ^ 2 := sq_pos_of_ne_zero hxpos.ne'
    have hle_den : x ^ 2 ≤ (2 * x + 1) ^ 2 := by nlinarith [hxpos]
    change |(-2 / (2 * x + 1) ^ 2) * Real.sin (x ^ 2 + x)| ≤
      2 * x ^ (-2 : ℝ)
    have hxrp : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [Real.rpow_neg hxpos.le]
      norm_num
    rw [hxrp]
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hdenpos]
    calc
      2 / (2 * x + 1) ^ 2 * |Real.sin (x ^ 2 + x)|
          ≤ 2 / (2 * x + 1) ^ 2 * 1 := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = 2 / (2 * x + 1) ^ 2 := by ring
      _ ≤ 2 / x ^ 2 := by
            exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hxsqpos hle_den
      _ = 2 * (x ^ 2)⁻¹ := by field_simp [hxsqpos.ne']

private lemma putnam_2000_a4_phase_minus_tail_integrable :
    IntegrableOn (fun x : ℝ => (-2 / (2 * x - 1) ^ 2) * Real.sin (x ^ 2 - x))
      (Ioi (1 : ℝ)) := by
  refine Integrable.mono' putnam_2000_a4_tail_dom_integrable ?meas ?bound
  · have hcont :
        ContinuousOn
          (fun x : ℝ => (-2 / (2 * x - 1) ^ 2) * Real.sin (x ^ 2 - x))
          (Ioi (1 : ℝ)) := by
      refine ContinuousOn.fun_mul ?quot ?sin
      · refine ContinuousOn.div₀ ?num ?den ?h0
        · fun_prop
        · fun_prop
        · intro x hx
          have hx' : (1 : ℝ) < x := hx
          have hxpos : 0 < 2 * x - 1 := by nlinarith
          exact pow_ne_zero 2 hxpos.ne'
      · fun_prop
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (1 : ℝ) < x := hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx'
    have hdenpos : 0 < (2 * x - 1) ^ 2 := sq_pos_of_ne_zero (by nlinarith)
    have hxsqpos : 0 < x ^ 2 := sq_pos_of_ne_zero hxpos.ne'
    have hle_den : x ^ 2 ≤ (2 * x - 1) ^ 2 := by nlinarith [hx']
    change |(-2 / (2 * x - 1) ^ 2) * Real.sin (x ^ 2 - x)| ≤
      2 * x ^ (-2 : ℝ)
    have hxrp : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [Real.rpow_neg hxpos.le]
      norm_num
    rw [hxrp]
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hdenpos]
    calc
      2 / (2 * x - 1) ^ 2 * |Real.sin (x ^ 2 - x)|
          ≤ 2 / (2 * x - 1) ^ 2 * 1 := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = 2 / (2 * x - 1) ^ 2 := by ring
      _ ≤ 2 / x ^ 2 := by
            exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hxsqpos hle_den
      _ = 2 * (x ^ 2)⁻¹ := by field_simp [hxsqpos.ne']

private lemma putnam_2000_a4_phase_boundary_tendsto (c : ℝ) :
    Tendsto (fun B : ℝ => (2 * B + c)⁻¹ * Real.sin (B ^ 2 + c * B))
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun B : ℝ => 2 * B) atTop atTop := by
    simpa using (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hden : Tendsto (fun B : ℝ => 2 * B + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c hlin
  have hinv : Tendsto (fun B : ℝ => (2 * B + c)⁻¹) atTop (𝓝 0) :=
    hden.inv_tendsto_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun B => norm_nonneg _) (fun B => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp hinv)
  calc
    ‖(2 * B + c)⁻¹ * Real.sin (B ^ 2 + c * B)‖ =
        ‖(2 * B + c)⁻¹‖ * ‖Real.sin (B ^ 2 + c * B)‖ := by rw [norm_mul]
    _ ≤ ‖(2 * B + c)⁻¹‖ * 1 := by
          gcongr
          simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (B ^ 2 + c * B)
    _ = ‖(2 * B + c)⁻¹‖ := by ring

private lemma putnam_2000_a4_phase_plus_formula {B : ℝ} (hB : (1 : ℝ) ≤ B) :
    (∫ x in (1 : ℝ)..B, Real.cos (x ^ 2 + x)) =
      (2 * B + 1)⁻¹ * Real.sin (B ^ 2 + B) -
        (3 : ℝ)⁻¹ * Real.sin 2 -
        ∫ x in (1 : ℝ)..B, (-2 / (2 * x + 1) ^ 2) * Real.sin (x ^ 2 + x) := by
  let u : ℝ → ℝ := fun x => (2 * x + 1)⁻¹
  let v : ℝ → ℝ := fun x => Real.sin (x ^ 2 + x)
  let u' : ℝ → ℝ := fun x => -2 / (2 * x + 1) ^ 2
  let v' : ℝ → ℝ := fun x => Real.cos (x ^ 2 + x) * (2 * x + 1)
  have hu : ∀ x ∈ [[(1 : ℝ), B]], HasDerivAt u (u' x) x := by
    intro x hx
    have hxIcc : x ∈ Icc (1 : ℝ) B := by simpa [uIcc_of_le hB] using hx
    have hden : 2 * x + 1 ≠ 0 := by nlinarith [hxIcc.1]
    exact putnam_2000_a4_inv_lin_plus_deriv hden
  have hv : ∀ x ∈ [[(1 : ℝ), B]], HasDerivAt v (v' x) x := by
    intro x _hx
    exact (putnam_2000_a4_phase_plus_deriv x).sin
  have hu'int : IntervalIntegrable u' volume (1 : ℝ) B := by
    apply ContinuousOn.intervalIntegrable_of_Icc hB
    refine ContinuousOn.div₀ ?num ?den ?h0
    · fun_prop
    · fun_prop
    · intro x hx
      have hx1 : (1 : ℝ) ≤ x := hx.1
      have hpos : 0 < 2 * x + 1 := by nlinarith
      exact pow_ne_zero 2 hpos.ne'
  have hv'int : IntervalIntegrable v' volume (1 : ℝ) B := by
    exact (by fun_prop : Continuous v').intervalIntegrable _ _
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 : ℝ)) (b := B)
    (u := u) (v := v) (u' := u') (v' := v') hu hv hu'int hv'int
  calc
    (∫ x in (1 : ℝ)..B, Real.cos (x ^ 2 + x))
        = ∫ x in (1 : ℝ)..B, u x * v' x := by
            symm
            apply intervalIntegral.integral_congr
            intro x hx
            have hxIcc : x ∈ Icc (1 : ℝ) B := by simpa [uIcc_of_le hB] using hx
            have hden : 2 * x + 1 ≠ 0 := by nlinarith [hxIcc.1]
            dsimp [u, v']
            field_simp [hden]
    _ = u B * v B - u 1 * v 1 - ∫ x in (1 : ℝ)..B, u' x * v x := hparts
    _ = (2 * B + 1)⁻¹ * Real.sin (B ^ 2 + B) -
        (3 : ℝ)⁻¹ * Real.sin 2 -
        ∫ x in (1 : ℝ)..B, (-2 / (2 * x + 1) ^ 2) * Real.sin (x ^ 2 + x) := by
          simp [u, v, u']
          ring_nf

private lemma putnam_2000_a4_phase_minus_formula {B : ℝ} (hB : (1 : ℝ) ≤ B) :
    (∫ x in (1 : ℝ)..B, Real.cos (x ^ 2 - x)) =
      (2 * B - 1)⁻¹ * Real.sin (B ^ 2 - B) -
        ∫ x in (1 : ℝ)..B, (-2 / (2 * x - 1) ^ 2) * Real.sin (x ^ 2 - x) := by
  let u : ℝ → ℝ := fun x => (2 * x - 1)⁻¹
  let v : ℝ → ℝ := fun x => Real.sin (x ^ 2 - x)
  let u' : ℝ → ℝ := fun x => -2 / (2 * x - 1) ^ 2
  let v' : ℝ → ℝ := fun x => Real.cos (x ^ 2 - x) * (2 * x - 1)
  have hu : ∀ x ∈ [[(1 : ℝ), B]], HasDerivAt u (u' x) x := by
    intro x hx
    have hxIcc : x ∈ Icc (1 : ℝ) B := by simpa [uIcc_of_le hB] using hx
    have hden : 2 * x - 1 ≠ 0 := by nlinarith [hxIcc.1]
    exact putnam_2000_a4_inv_lin_minus_deriv hden
  have hv : ∀ x ∈ [[(1 : ℝ), B]], HasDerivAt v (v' x) x := by
    intro x _hx
    exact (putnam_2000_a4_phase_minus_deriv x).sin
  have hu'int : IntervalIntegrable u' volume (1 : ℝ) B := by
    apply ContinuousOn.intervalIntegrable_of_Icc hB
    refine ContinuousOn.div₀ ?num ?den ?h0
    · fun_prop
    · fun_prop
    · intro x hx
      have hx1 : (1 : ℝ) ≤ x := hx.1
      have hpos : 0 < 2 * x - 1 := by nlinarith
      exact pow_ne_zero 2 hpos.ne'
  have hv'int : IntervalIntegrable v' volume (1 : ℝ) B := by
    exact (by fun_prop : Continuous v').intervalIntegrable _ _
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 : ℝ)) (b := B)
    (u := u) (v := v) (u' := u') (v' := v') hu hv hu'int hv'int
  calc
    (∫ x in (1 : ℝ)..B, Real.cos (x ^ 2 - x))
        = ∫ x in (1 : ℝ)..B, u x * v' x := by
            symm
            apply intervalIntegral.integral_congr
            intro x hx
            have hxIcc : x ∈ Icc (1 : ℝ) B := by simpa [uIcc_of_le hB] using hx
            have hden : 2 * x - 1 ≠ 0 := by nlinarith [hxIcc.1]
            dsimp [u, v']
            field_simp [hden]
    _ = u B * v B - u 1 * v 1 - ∫ x in (1 : ℝ)..B, u' x * v x := hparts
    _ = (2 * B - 1)⁻¹ * Real.sin (B ^ 2 - B) -
        ∫ x in (1 : ℝ)..B, (-2 / (2 * x - 1) ^ 2) * Real.sin (x ^ 2 - x) := by
          simp [u, v, u']

private lemma putnam_2000_a4_phase_plus_tendsto :
    ∃ y : ℝ, Tendsto (fun B : ℝ => ∫ x in (0 : ℝ)..B, Real.cos (x ^ 2 + x))
      atTop (𝓝 y) := by
  let tail : ℝ → ℝ := fun x => (-2 / (2 * x + 1) ^ 2) * Real.sin (x ^ 2 + x)
  let L : ℝ := ∫ x in Ioi (1 : ℝ), tail x
  have htail_int : IntegrableOn tail (Ioi (1 : ℝ)) := by
    simpa [tail] using putnam_2000_a4_phase_plus_tail_integrable
  have htail : Tendsto (fun B : ℝ => ∫ x in (1 : ℝ)..B, tail x) atTop (𝓝 L) := by
    simpa [L] using intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) htail_int
      (Filter.tendsto_id : Tendsto (fun B : ℝ => B) atTop atTop)
  let c : ℝ := (3 : ℝ)⁻¹ * Real.sin 2
  have htail_expr :
      Tendsto
        (fun B : ℝ =>
          (2 * B + 1)⁻¹ * Real.sin (B ^ 2 + B) - c - ∫ x in (1 : ℝ)..B, tail x)
        atTop (𝓝 (0 - c - L)) := by
    have hboundary :
        Tendsto (fun B : ℝ => (2 * B + 1)⁻¹ * Real.sin (B ^ 2 + B)) atTop (𝓝 0) := by
      simpa using putnam_2000_a4_phase_boundary_tendsto (1 : ℝ)
    exact (hboundary.sub_const c).sub htail
  have hphase_tail :
      Tendsto (fun B : ℝ => ∫ x in (1 : ℝ)..B, Real.cos (x ^ 2 + x))
        atTop (𝓝 (0 - c - L)) := by
    refine htail_expr.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
    rw [putnam_2000_a4_phase_plus_formula hB]
  refine ⟨(∫ x in (0 : ℝ)..(1 : ℝ), Real.cos (x ^ 2 + x)) + (0 - c - L), ?_⟩
  have hsum :
      Tendsto
        (fun B : ℝ =>
          (∫ x in (0 : ℝ)..(1 : ℝ), Real.cos (x ^ 2 + x)) +
            ∫ x in (1 : ℝ)..B, Real.cos (x ^ 2 + x))
        atTop
        (𝓝 ((∫ x in (0 : ℝ)..(1 : ℝ), Real.cos (x ^ 2 + x)) + (0 - c - L))) := by
    exact tendsto_const_nhds.add hphase_tail
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with B _hB
  have h01 : IntervalIntegrable (fun x : ℝ => Real.cos (x ^ 2 + x)) volume (0 : ℝ) (1 : ℝ) :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (x ^ 2 + x))).intervalIntegrable _ _
  have h1B : IntervalIntegrable (fun x : ℝ => Real.cos (x ^ 2 + x)) volume (1 : ℝ) B :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (x ^ 2 + x))).intervalIntegrable _ _
  exact intervalIntegral.integral_add_adjacent_intervals h01 h1B

private lemma putnam_2000_a4_phase_minus_tendsto :
    ∃ y : ℝ, Tendsto (fun B : ℝ => ∫ x in (0 : ℝ)..B, Real.cos (x ^ 2 - x))
      atTop (𝓝 y) := by
  let tail : ℝ → ℝ := fun x => (-2 / (2 * x - 1) ^ 2) * Real.sin (x ^ 2 - x)
  let L : ℝ := ∫ x in Ioi (1 : ℝ), tail x
  have htail_int : IntegrableOn tail (Ioi (1 : ℝ)) := by
    simpa [tail] using putnam_2000_a4_phase_minus_tail_integrable
  have htail : Tendsto (fun B : ℝ => ∫ x in (1 : ℝ)..B, tail x) atTop (𝓝 L) := by
    simpa [L] using intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) htail_int
      (Filter.tendsto_id : Tendsto (fun B : ℝ => B) atTop atTop)
  have htail_expr :
      Tendsto
        (fun B : ℝ =>
          (2 * B - 1)⁻¹ * Real.sin (B ^ 2 - B) - ∫ x in (1 : ℝ)..B, tail x)
        atTop (𝓝 (0 - L)) := by
    have hboundary :
        Tendsto (fun B : ℝ => (2 * B - 1)⁻¹ * Real.sin (B ^ 2 - B)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using putnam_2000_a4_phase_boundary_tendsto (-1 : ℝ)
    exact hboundary.sub htail
  have hphase_tail :
      Tendsto (fun B : ℝ => ∫ x in (1 : ℝ)..B, Real.cos (x ^ 2 - x))
        atTop (𝓝 (0 - L)) := by
    refine htail_expr.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
    rw [putnam_2000_a4_phase_minus_formula hB]
  refine ⟨(∫ x in (0 : ℝ)..(1 : ℝ), Real.cos (x ^ 2 - x)) + (0 - L), ?_⟩
  have hsum :
      Tendsto
        (fun B : ℝ =>
          (∫ x in (0 : ℝ)..(1 : ℝ), Real.cos (x ^ 2 - x)) +
            ∫ x in (1 : ℝ)..B, Real.cos (x ^ 2 - x))
        atTop
        (𝓝 ((∫ x in (0 : ℝ)..(1 : ℝ), Real.cos (x ^ 2 - x)) + (0 - L))) := by
    exact tendsto_const_nhds.add hphase_tail
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with B _hB
  have h01 : IntervalIntegrable (fun x : ℝ => Real.cos (x ^ 2 - x)) volume (0 : ℝ) (1 : ℝ) :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (x ^ 2 - x))).intervalIntegrable _ _
  have h1B : IntervalIntegrable (fun x : ℝ => Real.cos (x ^ 2 - x)) volume (1 : ℝ) B :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (x ^ 2 - x))).intervalIntegrable _ _
  exact intervalIntegral.integral_add_adjacent_intervals h01 h1B

/--
Show that the improper integral $\lim_{B \to \infty} \int_0^B \sin(x)\sin(x^2)\,dx$ converges.
-/
theorem putnam_2000_a4
: ∃ y : ℝ, Tendsto (fun B : ℝ => ∫ x in Set.Ioo 0 B, Real.sin x * Real.sin (x ^ 2)) atTop (𝓝 y) :=
by
  rcases putnam_2000_a4_phase_minus_tendsto with ⟨ym, hym⟩
  rcases putnam_2000_a4_phase_plus_tendsto with ⟨yp, hyp⟩
  let y : ℝ := (1 / 2 : ℝ) * ym - (1 / 2 : ℝ) * yp
  have hlinear :
      Tendsto
        (fun B : ℝ =>
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..B, Real.cos (x ^ 2 - x)) -
            (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..B, Real.cos (x ^ 2 + x)))
        atTop (𝓝 y) := by
    exact (hym.const_mul (1 / 2 : ℝ)).sub (hyp.const_mul (1 / 2 : ℝ))
  have hinterval :
      Tendsto
        (fun B : ℝ => ∫ x in (0 : ℝ)..B, Real.sin x * Real.sin (x ^ 2))
        atTop (𝓝 y) := by
    refine hlinear.congr' ?_
    filter_upwards with B
    have hminus :
        IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ) * Real.cos (x ^ 2 - x))
          volume (0 : ℝ) B :=
      (by fun_prop : Continuous (fun x : ℝ => (1 / 2 : ℝ) * Real.cos (x ^ 2 - x)))
        |>.intervalIntegrable _ _
    have hplus :
        IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ) * Real.cos (x ^ 2 + x))
          volume (0 : ℝ) B :=
      (by fun_prop : Continuous (fun x : ℝ => (1 / 2 : ℝ) * Real.cos (x ^ 2 + x)))
        |>.intervalIntegrable _ _
    calc
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..B, Real.cos (x ^ 2 - x)) -
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..B, Real.cos (x ^ 2 + x))
          =
            ∫ x in (0 : ℝ)..B, (1 / 2 : ℝ) * Real.cos (x ^ 2 - x) -
              (1 / 2 : ℝ) * Real.cos (x ^ 2 + x) := by
              rw [intervalIntegral.integral_sub hminus hplus,
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = ∫ x in (0 : ℝ)..B, Real.sin x * Real.sin (x ^ 2) := by
            apply intervalIntegral.integral_congr
            intro x _hx
            dsimp
            rw [Real.cos_sub, Real.cos_add]
            ring
  refine ⟨y, ?_⟩
  refine hinterval.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
  rw [intervalIntegral.integral_of_le hB, integral_Ioc_eq_integral_Ioo]
