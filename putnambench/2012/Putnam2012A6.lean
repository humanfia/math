import Mathlib

open MeasureTheory

private lemma putnam_2012_a6_moving_deriv
    (g : ℝ → ℝ) (hg : Continuous g) (a x : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ u in t..t + a, g u) (g (x + a) - g x) x := by
  have hright0 :
      HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, g s) (g (x + a)) (x + a) := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable (0 : ℝ) (x + a))
      (hg.stronglyMeasurableAtFilter volume (nhds (x + a))) hg.continuousAt
  have hright :
      HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t + a, g s) (g (x + a)) x := by
    simpa [Function.comp_def, one_mul] using
      hright0.comp x ((hasDerivAt_id x).add_const a)
  have hleft : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, g s) (g x) x := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable (0 : ℝ) x)
      (hg.stronglyMeasurableAtFilter volume (nhds x)) hg.continuousAt
  have hsub := hright.sub hleft
  have hfun :
      (fun t : ℝ => ∫ u in t..t + a, g u) =
        (fun t : ℝ => ∫ s in (0 : ℝ)..t + a, g s) -
          (fun t : ℝ => ∫ s in (0 : ℝ)..t, g s) := by
    ext t
    exact (intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable (0 : ℝ) (t + a)) (hg.intervalIntegrable (0 : ℝ) t)).symm
  simpa [hfun]

private lemma putnam_2012_a6_constant_of_two_periods
    (g : ℝ → ℝ) (hg : Continuous g) {p q : ℝ}
    (hp : Function.Periodic g p) (hq : Function.Periodic g q)
    (hirr : Irrational (p / q)) :
    ∀ y z : ℝ, g z = g y := by
  have hdense : Dense (AddSubgroup.closure ({p, q} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hirr
  have hperiodS :
      ∀ t ∈ AddSubgroup.closure ({p, q} : Set ℝ), Function.Periodic g t := by
    intro t ht
    refine AddSubgroup.closure_induction (k := ({p, q} : Set ℝ)) ?mem ?zero ?add ?neg ht
    · intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact hp
      · exact hq
    · intro x
      simp
    · intro x y hx hy hpx hpy
      exact hpx.add_period hpy
    · intro x hx hpx
      exact hpx.neg
  intro y z
  let P : Set ℝ := {t | g (y + t) = g y}
  have hmem : ∀ t ∈ (AddSubgroup.closure ({p, q} : Set ℝ) : Set ℝ), t ∈ P := by
    intro t ht
    exact hperiodS t ht y
  have hclosed : IsClosed P := by
    have hcont : Continuous fun t : ℝ => g (y + t) :=
      hg.comp (continuous_const.add continuous_id)
    exact isClosed_eq hcont continuous_const
  have hz : z - y ∈ P := hdense.induction hmem hclosed (z - y)
  simpa [P, add_sub_cancel_right] using hz

private lemma putnam_2012_a6_continuous_eq_zero_of_integral_pos_lengths
    (g : ℝ → ℝ) (hg : Continuous g)
    (hzero : ∀ a L : ℝ, 0 < L → ∫ t in a..a + L, g t = 0) :
    ∀ y : ℝ, g y = 0 := by
  have hperiod : ∀ L : ℝ, 0 < L → Function.Periodic g L := by
    intro L hL a
    have hderiv :
        HasDerivAt (fun t : ℝ => ∫ u in t..t + L, g u) (g (a + L) - g a) a :=
      putnam_2012_a6_moving_deriv g hg L a
    have hconst : HasDerivAt (fun t : ℝ => ∫ u in t..t + L, g u) 0 a := by
      have hfun : (fun t : ℝ => ∫ u in t..t + L, g u) = fun _ : ℝ => 0 := by
        ext t
        exact hzero t L hL
      simpa [hfun] using (hasDerivAt_const a (0 : ℝ))
    have hd := hderiv.unique hconst
    linarith
  intro y
  have hconstg : ∀ z : ℝ, g z = g y := by
    intro z
    rcases lt_trichotomy z y with hzy | rfl | hyz
    · have hp := hperiod (y - z) (sub_pos.mpr hzy) z
      simpa using hp.symm
    · rfl
    · have hp := hperiod (z - y) (sub_pos.mpr hyz) y
      simpa using hp
  have hfun : g = fun _ : ℝ => g y := by
    ext z
    exact hconstg z
  have h1 := hzero y 1 zero_lt_one
  rw [hfun] at h1
  simpa using h1

private lemma putnam_2012_a6_rect_zero
    {f : (ℝ × ℝ) → ℝ}
    (hrect : ∀ x1 x2 y1 y2 : ℝ, x2 > x1 → y2 > y1
      → (x2 - x1) * (y2 - y1) = 1 → ∫ x in x1..x2, ∫ y in y1..y2, f (x, y) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) (x y : ℝ) :
    ∫ u in x..x + a, ∫ v in y..y + b, f (u, v) = 0 := by
  have hx : x + a > x := by linarith
  have hy : y + b > y := by linarith
  have hprod : ((x + a) - x) * ((y + b) - y) = 1 := by
    simpa using hab
  simpa using hrect x (x + a) y (y + b) hx hy hprod

private lemma putnam_2012_a6_rect_zero_xshift
    {f : (ℝ × ℝ) → ℝ}
    (hrect : ∀ x1 x2 y1 y2 : ℝ, x2 > x1 → y2 > y1
      → (x2 - x1) * (y2 - y1) = 1 → ∫ x in x1..x2, ∫ y in y1..y2, f (x, y) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    (d x y : ℝ) :
    ∫ u in x..x + a, ∫ v in y..y + b, f (u + d, v) = 0 := by
  have hchange := intervalIntegral.integral_comp_add_right
    (fun u : ℝ => ∫ v in y..y + b, f (u, v)) d (a := x) (b := x + a)
  have hzero := putnam_2012_a6_rect_zero hrect ha hb hab (x + d) y
  calc
    ∫ u in x..x + a, ∫ v in y..y + b, f (u + d, v)
        = ∫ u in x + d..x + a + d, ∫ v in y..y + b, f (u, v) := hchange
    _ = ∫ u in x + d..(x + d) + a, ∫ v in y..y + b, f (u, v) := by
      congr 1
      ring
    _ = 0 := hzero

private lemma putnam_2012_a6_rect_xshift_difference_zero
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    (hrect : ∀ x1 x2 y1 y2 : ℝ, x2 > x1 → y2 > y1
      → (x2 - x1) * (y2 - y1) = 1 → ∫ x in x1..x2, ∫ y in y1..y2, f (x, y) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    (d x y : ℝ) :
    ∫ u in x..x + a, ∫ v in y..y + b, f (u + d, v) - f (u, v) = 0 := by
  have hinner : ∀ u : ℝ,
      (∫ v in y..y + b, f (u + d, v) - f (u, v)) =
        (∫ v in y..y + b, f (u + d, v)) - (∫ v in y..y + b, f (u, v)) := by
    intro u
    have hA : Continuous fun v : ℝ => f (u + d, v) := by fun_prop
    have hB : Continuous fun v : ℝ => f (u, v) := by fun_prop
    rw [intervalIntegral.integral_sub
      (hA.intervalIntegrable y (y + b)) (hB.intervalIntegrable y (y + b))]
  calc
    ∫ u in x..x + a, ∫ v in y..y + b, f (u + d, v) - f (u, v)
      = ∫ u in x..x + a,
          ((∫ v in y..y + b, f (u + d, v)) - (∫ v in y..y + b, f (u, v))) := by
        apply intervalIntegral.integral_congr
        intro u _
        exact hinner u
    _ = (∫ u in x..x + a, ∫ v in y..y + b, f (u + d, v)) -
        (∫ u in x..x + a, ∫ v in y..y + b, f (u, v)) := by
      have hA : Continuous fun u : ℝ => ∫ v in y..y + b, f (u + d, v) := by fun_prop
      have hB : Continuous fun u : ℝ => ∫ v in y..y + b, f (u, v) := by fun_prop
      rw [intervalIntegral.integral_sub
        (hA.intervalIntegrable x (x + a)) (hB.intervalIntegrable x (x + a))]
    _ = 0 := by
      have hd := putnam_2012_a6_rect_zero_xshift hrect ha hb hab d x y
      have h0 := putnam_2012_a6_rect_zero_xshift hrect ha hb hab 0 x y
      have h0' : (∫ u in x..x + a, ∫ v in y..y + b, f (u, v)) = 0 := by
        simpa using h0
      rw [hd, h0']
      ring

private lemma putnam_2012_a6_mixed_difference_zero
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    (hrect : ∀ x1 x2 y1 y2 : ℝ, x2 > x1 → y2 > y1
      → (x2 - x1) * (y2 - y1) = 1 → ∫ x in x1..x2, ∫ y in y1..y2, f (x, y) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) (x y : ℝ) :
    f (x + a, y + b) - f (x, y + b) - f (x + a, y) + f (x, y) = 0 := by
  have hVcont : ∀ Y : ℝ, Continuous fun X : ℝ => ∫ v in Y..Y + b, f (X, v) := by
    intro Y
    fun_prop
  have hfirst :
      ∀ X Y : ℝ, (∫ v in Y..Y + b, f (X + a, v)) -
        (∫ v in Y..Y + b, f (X, v)) = 0 := by
    intro X Y
    let R : ℝ → ℝ := fun T => ∫ u in T..T + a, ∫ v in Y..Y + b, f (u, v)
    have hRzero : ∀ T, R T = 0 := by
      intro T
      exact putnam_2012_a6_rect_zero hrect ha hb hab T Y
    have hderiv :
        HasDerivAt R ((∫ v in Y..Y + b, f (X + a, v)) -
          (∫ v in Y..Y + b, f (X, v))) X := by
      dsimp [R]
      exact putnam_2012_a6_moving_deriv
        (fun U : ℝ => ∫ v in Y..Y + b, f (U, v)) (hVcont Y) a X
    have hconst : HasDerivAt R 0 X := by
      have hfun : R = fun _ : ℝ => 0 := by
        ext T
        exact hRzero T
      simpa [hfun] using (hasDerivAt_const X (0 : ℝ))
    exact hderiv.unique hconst
  have hGcont : Continuous fun V : ℝ => f (x + a, V) - f (x, V) := by
    fun_prop
  have hderivY :
      HasDerivAt (fun T : ℝ => ∫ v in T..T + b, (f (x + a, v) - f (x, v)))
        ((f (x + a, y + b) - f (x, y + b)) - (f (x + a, y) - f (x, y))) y := by
    exact putnam_2012_a6_moving_deriv
      (fun V : ℝ => f (x + a, V) - f (x, V)) hGcont b y
  have hzeroY :
      (fun T : ℝ => ∫ v in T..T + b, (f (x + a, v) - f (x, v))) =
        fun _ : ℝ => 0 := by
    ext T
    rw [intervalIntegral.integral_sub]
    · exact hfirst x T
    · exact (Continuous.intervalIntegrable (by fun_prop :
        Continuous fun v : ℝ => f (x + a, v)) T (T + b))
    · exact (Continuous.intervalIntegrable (by fun_prop :
        Continuous fun v : ℝ => f (x, v)) T (T + b))
  have hconstY :
      HasDerivAt (fun T : ℝ => ∫ v in T..T + b, (f (x + a, v) - f (x, v))) 0 y := by
    simpa [hzeroY] using (hasDerivAt_const y (0 : ℝ))
  have hd := hderivY.unique hconstY
  linarith

private lemma putnam_2012_a6_y_period_of_x_difference
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    (hrect : ∀ x1 x2 y1 y2 : ℝ, x2 > x1 → y2 > y1
      → (x2 - x1) * (y2 - y1) = 1 → ∫ x in x1..x2, ∫ y in y1..y2, f (x, y) = 0)
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Function.Periodic (fun y : ℝ => f (x + a, y) - f (x, y)) (1 / a) := by
  intro y
  have hb : 0 < 1 / a := one_div_pos.mpr ha
  have hab : a * (1 / a) = 1 := by field_simp [ne_of_gt ha]
  have h := putnam_2012_a6_mixed_difference_zero hf hrect ha hb hab x y
  linarith

private lemma putnam_2012_a6_second_difference_rect_integral_zero
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    (hrect : ∀ x1 x2 y1 y2 : ℝ, x2 > x1 → y2 > y1
      → (x2 - x1) * (y2 - y1) = 1 → ∫ x in x1..x2, ∫ y in y1..y2, f (x, y) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    (w z x y : ℝ) :
    ∫ u in x..x + a, ∫ v in y..y + b,
      ((f (u + z + w, v) - f (u + z, v)) - (f (u + w, v) - f (u, v))) = 0 := by
  have hinner : ∀ u : ℝ,
      (∫ v in y..y + b,
        ((f (u + z + w, v) - f (u + z, v)) - (f (u + w, v) - f (u, v)))) =
      ((∫ v in y..y + b, f (u + z + w, v)) - (∫ v in y..y + b, f (u + z, v))) -
        ((∫ v in y..y + b, f (u + w, v)) - (∫ v in y..y + b, f (u, v))) := by
    intro u
    have hA : Continuous fun v : ℝ => f (u + z + w, v) - f (u + z, v) := by fun_prop
    have hB : Continuous fun v : ℝ => f (u + w, v) - f (u, v) := by fun_prop
    rw [intervalIntegral.integral_sub
      (hA.intervalIntegrable y (y + b)) (hB.intervalIntegrable y (y + b))]
    have hA1 : Continuous fun v : ℝ => f (u + z + w, v) := by fun_prop
    have hA2 : Continuous fun v : ℝ => f (u + z, v) := by fun_prop
    have hB1 : Continuous fun v : ℝ => f (u + w, v) := by fun_prop
    have hB2 : Continuous fun v : ℝ => f (u, v) := by fun_prop
    rw [intervalIntegral.integral_sub
      (hA1.intervalIntegrable y (y + b)) (hA2.intervalIntegrable y (y + b))]
    rw [intervalIntegral.integral_sub
      (hB1.intervalIntegrable y (y + b)) (hB2.intervalIntegrable y (y + b))]
  calc
    ∫ u in x..x + a, ∫ v in y..y + b,
      ((f (u + z + w, v) - f (u + z, v)) - (f (u + w, v) - f (u, v)))
        = ∫ u in x..x + a,
          (((∫ v in y..y + b, f (u + z + w, v)) - (∫ v in y..y + b, f (u + z, v))) -
            ((∫ v in y..y + b, f (u + w, v)) - (∫ v in y..y + b, f (u, v)))) := by
          apply intervalIntegral.integral_congr
          intro u _
          exact hinner u
    _ = ((∫ u in x..x + a, ∫ v in y..y + b, f (u + z + w, v)) -
          (∫ u in x..x + a, ∫ v in y..y + b, f (u + z, v))) -
        ((∫ u in x..x + a, ∫ v in y..y + b, f (u + w, v)) -
          (∫ u in x..x + a, ∫ v in y..y + b, f (u, v))) := by
      have hA : Continuous fun u : ℝ =>
          (∫ v in y..y + b, f (u + z + w, v)) - (∫ v in y..y + b, f (u + z, v)) := by
        fun_prop
      have hB : Continuous fun u : ℝ =>
          (∫ v in y..y + b, f (u + w, v)) - (∫ v in y..y + b, f (u, v)) := by
        fun_prop
      rw [intervalIntegral.integral_sub
        (hA.intervalIntegrable x (x + a)) (hB.intervalIntegrable x (x + a))]
      have hA1 : Continuous fun u : ℝ => ∫ v in y..y + b, f (u + z + w, v) := by
        fun_prop
      have hA2 : Continuous fun u : ℝ => ∫ v in y..y + b, f (u + z, v) := by
        fun_prop
      have hB1 : Continuous fun u : ℝ => ∫ v in y..y + b, f (u + w, v) := by
        fun_prop
      have hB2 : Continuous fun u : ℝ => ∫ v in y..y + b, f (u, v) := by
        fun_prop
      rw [intervalIntegral.integral_sub
        (hA1.intervalIntegrable x (x + a)) (hA2.intervalIntegrable x (x + a))]
      rw [intervalIntegral.integral_sub
        (hB1.intervalIntegrable x (x + a)) (hB2.intervalIntegrable x (x + a))]
    _ = 0 := by
      have hz_w := putnam_2012_a6_rect_zero_xshift hrect ha hb hab (z + w) x y
      have hz_w' :
          (∫ u in x..x + a, ∫ v in y..y + b, f (u + z + w, v)) = 0 := by
        simpa [add_assoc] using hz_w
      have hz := putnam_2012_a6_rect_zero_xshift hrect ha hb hab z x y
      have hw := putnam_2012_a6_rect_zero_xshift hrect ha hb hab w x y
      have h0 := putnam_2012_a6_rect_zero_xshift hrect ha hb hab 0 x y
      have h0' : (∫ u in x..x + a, ∫ v in y..y + b, f (u, v)) = 0 := by
        simpa using h0
      rw [hz_w', hz, hw, h0']
      ring

private lemma putnam_2012_a6_second_difference_zero_of_irr
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    (hrect : ∀ x1 x2 y1 y2 : ℝ, x2 > x1 → y2 > y1
      → (x2 - x1) * (y2 - y1) = 1 → ∫ x in x1..x2, ∫ y in y1..y2, f (x, y) = 0)
    {w z : ℝ} (hw : 0 < w) (hz : 0 < z) (hirr : Irrational (z / w))
    (x y : ℝ) :
    (f (x + z + w, y) - f (x + z, y)) - (f (x + w, y) - f (x, y)) = 0 := by
  let Q : ℝ → ℝ → ℝ :=
    fun X Y => (f (X + z + w, Y) - f (X + z, Y)) - (f (X + w, Y) - f (X, Y))
  have hQcontY : ∀ X : ℝ, Continuous fun Y : ℝ => Q X Y := by
    intro X
    dsimp [Q]
    fun_prop
  have hperiodW : ∀ X : ℝ, Function.Periodic (fun Y : ℝ => Q X Y) (1 / w) := by
    intro X Y
    have h1 := putnam_2012_a6_y_period_of_x_difference hf hrect hw (X + z) Y
    have h2 := putnam_2012_a6_y_period_of_x_difference hf hrect hw X Y
    dsimp [Q]
    linarith
  have hperiodZ : ∀ X : ℝ, Function.Periodic (fun Y : ℝ => Q X Y) (1 / z) := by
    intro X Y
    have h1 := putnam_2012_a6_y_period_of_x_difference hf hrect hz (X + w) Y
    have h2 := putnam_2012_a6_y_period_of_x_difference hf hrect hz X Y
    dsimp [Q]
    ring_nf at h1 h2 ⊢
    linarith
  have hirrPeriods : Irrational ((1 / w) / (1 / z)) := by
    have hratio : (1 / w) / (1 / z) = z / w := by
      field_simp [ne_of_gt hw, ne_of_gt hz]
    rwa [hratio]
  have hconstY : ∀ X Y : ℝ, Q X Y = Q X y := by
    intro X Y
    exact putnam_2012_a6_constant_of_two_periods
      (fun T : ℝ => Q X T) (hQcontY X) (hperiodW X) (hperiodZ X) hirrPeriods y Y
  have hQcontX : Continuous fun X : ℝ => Q X y := by
    dsimp [Q]
    fun_prop
  have hzeroIntervals : ∀ A L : ℝ, 0 < L → ∫ X in A..A + L, Q X y = 0 := by
    intro A L hL
    let B : ℝ := 1 / L
    have hBpos : 0 < B := one_div_pos.mpr hL
    have hLB : L * B = 1 := by
      dsimp [B]
      field_simp [ne_of_gt hL]
    have hrectQ := putnam_2012_a6_second_difference_rect_integral_zero
      hf hrect hL hBpos hLB w z A y
    have hinnerConst : ∀ X : ℝ,
        (∫ V in y..y + B, Q X V) = B * Q X y := by
      intro X
      have hfun : (fun V : ℝ => Q X V) = fun _ : ℝ => Q X y := by
        ext V
        exact hconstY X V
      rw [hfun, intervalIntegral.integral_const]
      simp [B]
    have hrectQ' :
        (∫ X in A..A + L, ∫ V in y..y + B, Q X V) = 0 := by
      simpa [Q, B] using hrectQ
    have hreplace :
        (∫ X in A..A + L, ∫ V in y..y + B, Q X V) =
          ∫ X in A..A + L, B * Q X y := by
      apply intervalIntegral.integral_congr
      intro X _
      exact hinnerConst X
    rw [hreplace, intervalIntegral.integral_const_mul] at hrectQ'
    exact (mul_eq_zero.mp hrectQ').resolve_left (ne_of_gt hBpos)
  exact putnam_2012_a6_continuous_eq_zero_of_integral_pos_lengths
    (fun X : ℝ => Q X y) hQcontX hzeroIntervals x

private lemma putnam_2012_a6_horizontal_difference_zero
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    (hrect : ∀ x1 x2 y1 y2 : ℝ, x2 > x1 → y2 > y1
      → (x2 - x1) * (y2 - y1) = 1 → ∫ x in x1..x2, ∫ y in y1..y2, f (x, y) = 0)
    {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    f (x + w, y) - f (x, y) = 0 := by
  let z₂ : ℝ := w * Real.sqrt 2
  let z₃ : ℝ := w * Real.sqrt 3
  have hz₂pos : 0 < z₂ := by
    dsimp [z₂]
    positivity
  have hz₃pos : 0 < z₃ := by
    dsimp [z₃]
    positivity
  have hirr₂ : Irrational (z₂ / w) := by
    have hratio : z₂ / w = Real.sqrt 2 := by
      dsimp [z₂]
      field_simp [ne_of_gt hw]
    simpa [hratio] using (by norm_num : Irrational (Real.sqrt 2))
  have hirr₃ : Irrational (z₃ / w) := by
    have hratio : z₃ / w = Real.sqrt 3 := by
      dsimp [z₃]
      field_simp [ne_of_gt hw]
    simpa [hratio] using (by norm_num : Irrational (Real.sqrt 3))
  have hperiod₂ : ∀ Y : ℝ,
      Function.Periodic (fun X : ℝ => f (X + w, Y) - f (X, Y)) z₂ := by
    intro Y X
    have hQ := putnam_2012_a6_second_difference_zero_of_irr
      hf hrect hw hz₂pos hirr₂ X Y
    dsimp [z₂] at hQ ⊢
    linarith
  have hperiod₃ : ∀ Y : ℝ,
      Function.Periodic (fun X : ℝ => f (X + w, Y) - f (X, Y)) z₃ := by
    intro Y X
    have hQ := putnam_2012_a6_second_difference_zero_of_irr
      hf hrect hw hz₃pos hirr₃ X Y
    dsimp [z₃] at hQ ⊢
    linarith
  have hirr₂₃ : Irrational (z₂ / z₃) := by
    have hsqrt3ne : Real.sqrt 3 ≠ 0 :=
      ne_of_gt (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 3))
    have hratio : z₂ / z₃ = Real.sqrt 2 / Real.sqrt 3 := by
      dsimp [z₂, z₃]
      field_simp [ne_of_gt hw, hsqrt3ne]
    have hsqrt : Irrational (Real.sqrt 2 / Real.sqrt 3) := by
      have h := Real.sqrt_div (show (0 : ℝ) ≤ 2 by norm_num) (3 : ℝ)
      simpa [h] using (by norm_num : Irrational (Real.sqrt (2 / 3 : ℝ)))
    simpa [hratio] using hsqrt
  have hconstX : ∀ V X : ℝ, f (X + w, V) - f (X, V) = f (x + w, V) - f (x, V) := by
    intro V X
    exact putnam_2012_a6_constant_of_two_periods
      (fun T : ℝ => f (T + w, V) - f (T, V)) (by fun_prop)
      (hperiod₂ V) (hperiod₃ V) hirr₂₃ x X
  have hcontC : Continuous fun V : ℝ => f (x + w, V) - f (x, V) := by
    fun_prop
  have hzeroC :
      ∀ Y L : ℝ, 0 < L → ∫ V in Y..Y + L, (f (x + w, V) - f (x, V)) = 0 := by
    intro Y L hL
    let A : ℝ := 1 / L
    have hApos : 0 < A := one_div_pos.mpr hL
    have hAL : A * L = 1 := by
      dsimp [A]
      field_simp [ne_of_gt hL]
    have hrectDiff := putnam_2012_a6_rect_xshift_difference_zero
      hf hrect hApos hL hAL w 0 Y
    have hreplace :
        (∫ U in (0 : ℝ)..0 + A, ∫ V in Y..Y + L, f (U + w, V) - f (U, V)) =
          ∫ U in (0 : ℝ)..0 + A, ∫ V in Y..Y + L, (f (x + w, V) - f (x, V)) := by
      apply intervalIntegral.integral_congr
      intro U _
      apply intervalIntegral.integral_congr
      intro V _
      exact hconstX V U
    rw [hreplace] at hrectDiff
    have hconstOuter :
        (∫ U in (0 : ℝ)..0 + A, ∫ V in Y..Y + L, (f (x + w, V) - f (x, V))) =
          A * (∫ V in Y..Y + L, (f (x + w, V) - f (x, V))) := by
      rw [intervalIntegral.integral_const]
      simp [A]
    rw [hconstOuter] at hrectDiff
    exact (mul_eq_zero.mp hrectDiff).resolve_left (ne_of_gt hApos)
  exact putnam_2012_a6_continuous_eq_zero_of_integral_pos_lengths
    (fun V : ℝ => f (x + w, V) - f (x, V)) hcontC hzeroC y

private lemma putnam_2012_a6_condition_forces_zero
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    (hrect : ∀ x1 x2 y1 y2 : ℝ, x2 > x1 → y2 > y1
      → (x2 - x1) * (y2 - y1) = 1 → ∫ x in x1..x2, ∫ y in y1..y2, f (x, y) = 0) :
    ∀ x y : ℝ, f (x, y) = 0 := by
  have hxind : ∀ X Z Y : ℝ, f (Z, Y) = f (X, Y) := by
    intro X Z Y
    rcases lt_trichotomy X Z with hXZ | rfl | hZX
    · have h := putnam_2012_a6_horizontal_difference_zero
        hf hrect (sub_pos.mpr hXZ) X Y
      have h' : f (X + (Z - X), Y) = f (X, Y) := by linarith
      simpa [add_sub_cancel_left] using h'
    · rfl
    · have h := putnam_2012_a6_horizontal_difference_zero
        hf hrect (sub_pos.mpr hZX) Z Y
      have h' : f (Z + (X - Z), Y) = f (Z, Y) := by linarith
      simpa [add_sub_cancel_left] using h'.symm
  intro x y
  have hcontY : Continuous fun Y : ℝ => f (x, Y) := by
    fun_prop
  have hzeroY : ∀ Y L : ℝ, 0 < L → ∫ V in Y..Y + L, f (x, V) = 0 := by
    intro Y L hL
    let A : ℝ := 1 / L
    have hApos : 0 < A := one_div_pos.mpr hL
    have hAL : A * L = 1 := by
      dsimp [A]
      field_simp [ne_of_gt hL]
    have hrect0 := putnam_2012_a6_rect_zero hrect hApos hL hAL x Y
    have hreplace :
        (∫ U in x..x + A, ∫ V in Y..Y + L, f (U, V)) =
          ∫ U in x..x + A, ∫ V in Y..Y + L, f (x, V) := by
      apply intervalIntegral.integral_congr
      intro U _
      apply intervalIntegral.integral_congr
      intro V _
      exact hxind x U V
    rw [hreplace] at hrect0
    have hconstOuter :
        (∫ U in x..x + A, ∫ V in Y..Y + L, f (x, V)) =
          A * (∫ V in Y..Y + L, f (x, V)) := by
      rw [intervalIntegral.integral_const]
      simp [A]
    rw [hconstOuter] at hrect0
    exact (mul_eq_zero.mp hrect0).resolve_left (ne_of_gt hApos)
  exact putnam_2012_a6_continuous_eq_zero_of_integral_pos_lengths
    (fun V : ℝ => f (x, V)) hcontY hzeroY y

abbrev putnam_2012_a6_solution : Prop := True
-- True
/--
Let $f(x,y)$ be a continuous, real-valued function on $\mathbb{R}^2$. Suppose that, for every rectangular region $R$ of area $1$, the double integral of $f(x,y)$ over $R$ equals $0$.
Must $f(x,y)$ be identically $0$?
-/
theorem putnam_2012_a6
(p : ((ℝ × ℝ) → ℝ) → Prop)
(hp : ∀ f, p f ↔
    Continuous f ∧
    ∀ x1 x2 y1 y2 : ℝ, x2 > x1 → y2 > y1
      → (x2 - x1) * (y2 - y1) = 1 → ∫ x in x1..x2, ∫ y in y1..y2, f (x, y) = 0)
: ((∀ f x y, p f → f (x, y) = 0) ↔ putnam_2012_a6_solution) :=
by
  constructor
  · intro _
    trivial
  · intro _ f x y hf
    exact putnam_2012_a6_condition_forces_zero ((hp f).mp hf).1 ((hp f).mp hf).2 x y
