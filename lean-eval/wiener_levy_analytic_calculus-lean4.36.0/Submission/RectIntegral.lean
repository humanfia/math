import ChallengeDeps

open MeasureTheory Set
open scoped Interval Real Topology

namespace Submission.Wiener

noncomputable section

/-!
The functional-calculus argument uses finite unions of axis-parallel
rectangles.  Keeping their oriented boundary integral as a small local
definition makes the cancellation of common edges purely algebraic.
-/

/-- The positively oriented boundary integral of
`[a,b] × [c,d]`, written as four interval integrals. -/
def rectIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (a b c d : ℝ) : E :=
  (∫ x : ℝ in a..b, F (x + c * Complex.I)) -
    (∫ x : ℝ in a..b, F (x + d * Complex.I)) +
    Complex.I • (∫ y : ℝ in c..d, F (b + y * Complex.I)) -
    Complex.I • (∫ y : ℝ in c..d, F (a + y * Complex.I))

private theorem intervalIntegrable_rect_bottom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {a b c d : ℝ}
    (hF : ContinuousOn F ([[a, b]] ×ℂ [[c, d]])) :
    IntervalIntegrable (fun x : ℝ ↦ F (x + c * Complex.I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hF.comp (by fun_prop)
  intro x hx
  rw [Complex.mem_reProdIm]
  simpa using And.intro hx (left_mem_uIcc : c ∈ [[c, d]])

private theorem intervalIntegrable_rect_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {a b c d : ℝ}
    (hF : ContinuousOn F ([[a, b]] ×ℂ [[c, d]])) :
    IntervalIntegrable (fun x : ℝ ↦ F (x + d * Complex.I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hF.comp (by fun_prop)
  intro x hx
  rw [Complex.mem_reProdIm]
  simpa using And.intro hx (right_mem_uIcc : d ∈ [[c, d]])

private theorem intervalIntegrable_rect_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {a b c d : ℝ}
    (hF : ContinuousOn F ([[a, b]] ×ℂ [[c, d]])) :
    IntervalIntegrable (fun y : ℝ ↦ F (b + y * Complex.I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  apply hF.comp (by fun_prop)
  intro y hy
  rw [Complex.mem_reProdIm]
  simpa using And.intro (right_mem_uIcc : b ∈ [[a, b]]) hy

private theorem intervalIntegrable_rect_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {a b c d : ℝ}
    (hF : ContinuousOn F ([[a, b]] ×ℂ [[c, d]])) :
    IntervalIntegrable (fun y : ℝ ↦ F (a + y * Complex.I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  apply hF.comp (by fun_prop)
  intro y hy
  rw [Complex.mem_reProdIm]
  simpa using And.intro (left_mem_uIcc : a ∈ [[a, b]]) hy

private def RectIntervalIntegrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (a b c d : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ ↦ F (x + c * Complex.I)) volume a b ∧
    IntervalIntegrable (fun x : ℝ ↦ F (x + d * Complex.I)) volume a b ∧
    IntervalIntegrable (fun y : ℝ ↦ F (b + y * Complex.I)) volume c d ∧
    IntervalIntegrable (fun y : ℝ ↦ F (a + y * Complex.I)) volume c d

private theorem RectIntervalIntegrable.of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {a b c d : ℝ}
    (hF : ContinuousOn F ([[a, b]] ×ℂ [[c, d]])) :
    RectIntervalIntegrable F a b c d :=
  ⟨intervalIntegrable_rect_bottom hF, intervalIntegrable_rect_top hF,
    intervalIntegrable_rect_right hF, intervalIntegrable_rect_left hF⟩

private theorem rectIntegral_add_of_intervalIntegrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F G : ℂ → E) (a b c d : ℝ)
    (hF : RectIntervalIntegrable F a b c d)
    (hG : RectIntervalIntegrable G a b c d) :
    rectIntegral (fun z ↦ F z + G z) a b c d =
      rectIntegral F a b c d + rectIntegral G a b c d := by
  simp only [RectIntervalIntegrable] at hF hG
  simp only [rectIntegral]
  rw [intervalIntegral.integral_add hF.1 hG.1,
    intervalIntegral.integral_add hF.2.1 hG.2.1,
    intervalIntegral.integral_add hF.2.2.1 hG.2.2.1,
    intervalIntegral.integral_add hF.2.2.2 hG.2.2.2]
  module

theorem rectIntegral_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : ℂ) (F : ℂ → E) (a b c d : ℝ) :
    rectIntegral (fun z ↦ q • F z) a b c d =
      q • rectIntegral F a b c d := by
  simp only [rectIntegral, intervalIntegral.integral_smul]
  module

theorem rectIntegral_congr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : ℂ → E} {a b c d : ℝ}
    (hbottom : Set.EqOn (fun x : ℝ ↦ F (x + c * Complex.I))
      (fun x ↦ G (x + c * Complex.I)) [[a, b]])
    (htop : Set.EqOn (fun x : ℝ ↦ F (x + d * Complex.I))
      (fun x ↦ G (x + d * Complex.I)) [[a, b]])
    (hright : Set.EqOn (fun y : ℝ ↦ F (b + y * Complex.I))
      (fun y ↦ G (b + y * Complex.I)) [[c, d]])
    (hleft : Set.EqOn (fun y : ℝ ↦ F (a + y * Complex.I))
      (fun y ↦ G (a + y * Complex.I)) [[c, d]]) :
    rectIntegral F a b c d = rectIntegral G a b c d := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_congr hbottom,
    intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright,
    intervalIntegral.integral_congr hleft]

theorem rectIntegral_split_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (a b e c d : ℝ)
    (hbottom₁ : IntervalIntegrable (fun x : ℝ ↦ F (x + c * Complex.I))
      volume a b)
    (hbottom₂ : IntervalIntegrable (fun x : ℝ ↦ F (x + c * Complex.I))
      volume b e)
    (htop₁ : IntervalIntegrable (fun x : ℝ ↦ F (x + d * Complex.I))
      volume a b)
    (htop₂ : IntervalIntegrable (fun x : ℝ ↦ F (x + d * Complex.I))
      volume b e) :
    rectIntegral F a e c d =
      rectIntegral F a b c d + rectIntegral F b e c d := by
  have hbottom :=
    intervalIntegral.integral_add_adjacent_intervals hbottom₁ hbottom₂
  have htop :=
    intervalIntegral.integral_add_adjacent_intervals htop₁ htop₂
  simp only [rectIntegral]
  rw [← hbottom, ← htop]
  abel

theorem rectIntegral_split_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (a b c d e : ℝ)
    (hright₁ : IntervalIntegrable (fun y : ℝ ↦ F (b + y * Complex.I))
      volume c d)
    (hright₂ : IntervalIntegrable (fun y : ℝ ↦ F (b + y * Complex.I))
      volume d e)
    (hleft₁ : IntervalIntegrable (fun y : ℝ ↦ F (a + y * Complex.I))
      volume c d)
    (hleft₂ : IntervalIntegrable (fun y : ℝ ↦ F (a + y * Complex.I))
      volume d e) :
    rectIntegral F a b c e =
      rectIntegral F a b c d + rectIntegral F a b d e := by
  have hright :=
    intervalIntegral.integral_add_adjacent_intervals hright₁ hright₂
  have hleft :=
    intervalIntegral.integral_add_adjacent_intervals hleft₁ hleft₂
  simp only [rectIntegral]
  rw [← hright, ← hleft]
  let Bc : E := ∫ x : ℝ in a..b, F (x + c * Complex.I)
  let Bd : E := ∫ x : ℝ in a..b, F (x + d * Complex.I)
  let Be : E := ∫ x : ℝ in a..b, F (x + e * Complex.I)
  let Rc : E := ∫ y : ℝ in c..d, F (b + y * Complex.I)
  let Rd : E := ∫ y : ℝ in d..e, F (b + y * Complex.I)
  let Lc : E := ∫ y : ℝ in c..d, F (a + y * Complex.I)
  let Ld : E := ∫ y : ℝ in d..e, F (a + y * Complex.I)
  change Bc - Be + Complex.I • (Rc + Rd) - Complex.I • (Lc + Ld) =
    (Bc - Bd + Complex.I • Rc - Complex.I • Lc) +
      (Bd - Be + Complex.I • Rd - Complex.I • Ld)
  module

/-- Goursat's rectangle theorem in the coordinate form used below. -/
theorem rectIntegral_eq_zero_of_differentiableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (a b c d : ℝ)
    (hF : DifferentiableOn ℂ F ([[a, b]] ×ℂ [[c, d]])) :
    rectIntegral F a b c d = 0 := by
  simpa [rectIntegral] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F (a + c * Complex.I) (b + d * Complex.I) (by simpa using hF)

/-- Refining both coordinate intervals at two points gives a `3 × 3`
decomposition.  No ordering assumptions are needed for this algebraic
identity. -/
theorem rectIntegral_refine_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (a u v b c p q d : ℝ)
    (hbottom : Continuous fun x : ℝ ↦ F (x + c * Complex.I))
    (htop : Continuous fun x : ℝ ↦ F (x + d * Complex.I))
    (hleft : Continuous fun y : ℝ ↦ F (a + y * Complex.I))
    (hu : Continuous fun y : ℝ ↦ F (u + y * Complex.I))
    (hv : Continuous fun y : ℝ ↦ F (v + y * Complex.I))
    (hright : Continuous fun y : ℝ ↦ F (b + y * Complex.I)) :
    rectIntegral F a b c d =
      (rectIntegral F a u c p + rectIntegral F a u p q + rectIntegral F a u q d) +
      (rectIntegral F u v c p + rectIntegral F u v p q + rectIntegral F u v q d) +
      (rectIntegral F v b c p + rectIntegral F v b p q + rectIntegral F v b q d) := by
  rw [rectIntegral_split_re F a u b c d
      (hbottom.intervalIntegrable a u) (hbottom.intervalIntegrable u b)
      (htop.intervalIntegrable a u) (htop.intervalIntegrable u b),
    rectIntegral_split_re F u v b c d
      (hbottom.intervalIntegrable u v) (hbottom.intervalIntegrable v b)
      (htop.intervalIntegrable u v) (htop.intervalIntegrable v b)]
  rw [rectIntegral_split_im F a u c p d
      (hu.intervalIntegrable c p) (hu.intervalIntegrable p d)
      (hleft.intervalIntegrable c p) (hleft.intervalIntegrable p d),
    rectIntegral_split_im F a u p q d
      (hu.intervalIntegrable p q) (hu.intervalIntegrable q d)
      (hleft.intervalIntegrable p q) (hleft.intervalIntegrable q d)]
  rw [rectIntegral_split_im F u v c p d
      (hv.intervalIntegrable c p) (hv.intervalIntegrable p d)
      (hu.intervalIntegrable c p) (hu.intervalIntegrable p d),
    rectIntegral_split_im F u v p q d
      (hv.intervalIntegrable p q) (hv.intervalIntegrable q d)
      (hu.intervalIntegrable p q) (hu.intervalIntegrable q d)]
  rw [rectIntegral_split_im F v b c p d
      (hright.intervalIntegrable c p) (hright.intervalIntegrable p d)
      (hv.intervalIntegrable c p) (hv.intervalIntegrable p d),
    rectIntegral_split_im F v b p q d
      (hright.intervalIntegrable p q) (hright.intervalIntegrable q d)
      (hv.intervalIntegrable p q) (hv.intervalIntegrable q d)]
  abel

theorem rectIntegral_inv_sub_eq_zero (w : ℂ) (a b c d : ℝ)
    (hw : w ∉ [[a, b]] ×ℂ [[c, d]]) :
    rectIntegral (fun z : ℂ ↦ (z - w)⁻¹) a b c d = 0 := by
  apply rectIntegral_eq_zero_of_differentiableOn
  intro z hz
  exact ((differentiableAt_id.sub_const w).inv
    (sub_ne_zero.mpr fun hzw ↦ hw (hzw ▸ hz))).differentiableWithinAt

private theorem inv_horizontal_difference (u r : ℝ) (hr : r ≠ 0) :
    (((u : ℂ) - r * Complex.I)⁻¹ - ((u : ℂ) + r * Complex.I)⁻¹) =
      (2 * (r : ℂ) * Complex.I) * (((r ^ 2 + u ^ 2 : ℝ) : ℂ)⁻¹) := by
  have hminus : (u : ℂ) - r * Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hr (by linarith)
  have hplus : (u : ℂ) + r * Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hr (by linarith)
  have hden : r ^ 2 + u ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hr]
  have hden' : (((r ^ 2 + u ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc
      Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  field_simp [hminus, hplus, hden']
  ring_nf
  rw [hI3]
  push_cast
  ring

private theorem inv_vertical_difference (u r : ℝ) (hr : r ≠ 0) :
    Complex.I *
        (((r : ℂ) + u * Complex.I)⁻¹ - ((-(r : ℝ) : ℂ) + u * Complex.I)⁻¹) =
      (2 * (r : ℂ) * Complex.I) * (((r ^ 2 + u ^ 2 : ℝ) : ℂ)⁻¹) := by
  have hright : (r : ℂ) + u * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    exact hr (by linarith)
  have hleft : (-(r : ℝ) : ℂ) + u * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    exact hr (by linarith)
  have hden : r ^ 2 + u ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hr]
  have hden' : (((r ^ 2 + u ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  have hright' : (r : ℂ) + Complex.I * u ≠ 0 := by
    simpa only [mul_comm] using hright
  have hleft' : -(r : ℂ) + Complex.I * u ≠ 0 := by
    simpa only [Complex.ofReal_neg, mul_comm] using hleft
  field_simp [hright, hleft, hright', hleft', hden']
  ring_nf
  rw [Complex.I_sq]
  push_cast
  ring

private theorem integral_cauchy_kernel (r : ℝ) (hr : 0 < r) :
    (∫ u : ℝ in -r..r, (r ^ 2 + u ^ 2)⁻¹) = r⁻¹ * (Real.pi / 2) := by
  rw [integral_inv_sq_add_sq hr.ne']
  simp [hr.ne', Real.arctan_one, Real.arctan_neg]
  ring

private theorem integral_translated_cauchy_kernel (t r : ℝ) (hr : 0 < r) :
    (∫ x : ℝ in t - r..t + r, (r ^ 2 + (x - t) ^ 2)⁻¹) =
      r⁻¹ * (Real.pi / 2) := by
  calc
    _ = ∫ u : ℝ in -r..r, (r ^ 2 + u ^ 2)⁻¹ := by
      simpa only [sub_sub_cancel_left, add_sub_cancel_left] using
        (intervalIntegral.integral_comp_sub_right
          (a := t - r) (b := t + r)
          (fun u : ℝ ↦ (r ^ 2 + u ^ 2)⁻¹) t)
    _ = r⁻¹ * (Real.pi / 2) := integral_cauchy_kernel r hr

private theorem integral_complex_cauchy_kernel (t r : ℝ) (hr : 0 < r) :
    (∫ x : ℝ in t - r..t + r,
        (2 * (r : ℂ) * Complex.I) *
          (((r ^ 2 + (x - t) ^ 2 : ℝ) : ℂ)⁻¹)) =
      Real.pi * Complex.I := by
  rw [intervalIntegral.integral_const_mul]
  have hinv (x : ℝ) :
      (((r ^ 2 + (x - t) ^ 2 : ℝ) : ℂ)⁻¹) =
        (((r ^ 2 + (x - t) ^ 2)⁻¹ : ℝ) : ℂ) :=
    (map_inv₀ Complex.ofRealHom _).symm
  simp_rw [hinv, intervalIntegral.integral_ofReal]
  rw [integral_translated_cauchy_kernel t r hr]
  push_cast
  field_simp [hr.ne']

private theorem continuous_inv_horizontal (w : ℂ) (t : ℝ)
    (ht : t ≠ w.im) :
    Continuous fun x : ℝ ↦ (x + t * Complex.I - w)⁻¹ := by
  apply Continuous.inv₀ (by fun_prop)
  intro x hx
  have him := congrArg Complex.im hx
  simp at him
  exact ht (by linarith)

private theorem continuous_inv_vertical (w : ℂ) (t : ℝ)
    (ht : t ≠ w.re) :
    Continuous fun y : ℝ ↦ (t + y * Complex.I - w)⁻¹ := by
  apply Continuous.inv₀ (by fun_prop)
  intro y hy
  have hre := congrArg Complex.re hy
  simp at hre
  exact ht (by linarith)

/-- The integral of the Cauchy kernel over the boundary of a square centered
at its pole is `2πi`. -/
theorem rectIntegral_inv_sub_centered (w : ℂ) (r : ℝ) (hr : 0 < r) :
    rectIntegral (fun z : ℂ ↦ (z - w)⁻¹)
        (w.re - r) (w.re + r) (w.im - r) (w.im + r) =
      2 * Real.pi * Complex.I := by
  have hbottom : IntervalIntegrable
      (fun x : ℝ ↦ (x + (w.im - r) * Complex.I - w)⁻¹)
      volume (w.re - r) (w.re + r) := by
    simpa only [Complex.ofReal_sub] using
      (continuous_inv_horizontal w (w.im - r) (by linarith)).intervalIntegrable
        (μ := volume) (w.re - r) (w.re + r)
  have htop : IntervalIntegrable
      (fun x : ℝ ↦ (x + (w.im + r) * Complex.I - w)⁻¹)
      volume (w.re - r) (w.re + r) := by
    simpa only [Complex.ofReal_add] using
      (continuous_inv_horizontal w (w.im + r) (by linarith)).intervalIntegrable
        (μ := volume) (w.re - r) (w.re + r)
  have hright : IntervalIntegrable
      (fun y : ℝ ↦ (w.re + r + y * Complex.I - w)⁻¹)
      volume (w.im - r) (w.im + r) := by
    simpa only [Complex.ofReal_add] using
      (continuous_inv_vertical w (w.re + r) (by linarith)).intervalIntegrable
        (μ := volume) (w.im - r) (w.im + r)
  have hleft : IntervalIntegrable
      (fun y : ℝ ↦ (w.re - r + y * Complex.I - w)⁻¹)
      volume (w.im - r) (w.im + r) := by
    simpa only [Complex.ofReal_sub] using
      (continuous_inv_vertical w (w.re - r) (by linarith)).intervalIntegrable
        (μ := volume) (w.im - r) (w.im + r)
  have hvertical :
      Complex.I •
          (∫ y : ℝ in w.im - r..w.im + r,
            (w.re + r + y * Complex.I - w)⁻¹) -
        Complex.I •
          (∫ y : ℝ in w.im - r..w.im + r,
            (w.re - r + y * Complex.I - w)⁻¹) =
        ∫ y : ℝ in w.im - r..w.im + r,
          Complex.I •
            ((w.re + r + y * Complex.I - w)⁻¹ -
              (w.re - r + y * Complex.I - w)⁻¹) := by
    rw [← smul_sub, ← intervalIntegral.integral_sub hright hleft,
      ← intervalIntegral.integral_smul]
  simp only [rectIntegral, Complex.ofReal_sub, Complex.ofReal_add]
  rw [← intervalIntegral.integral_sub hbottom htop]
  conv_lhs =>
    rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
  rw [hvertical]
  have hh :
      (∫ x : ℝ in w.re - r..w.re + r,
        ((x + (w.im - r) * Complex.I - w)⁻¹ -
          (x + (w.im + r) * Complex.I - w)⁻¹)) =
        Real.pi * Complex.I := by
    calc
      _ = ∫ x : ℝ in w.re - r..w.re + r,
          (2 * (r : ℂ) * Complex.I) *
            (((r ^ 2 + (x - w.re) ^ 2 : ℝ) : ℂ)⁻¹) := by
        apply intervalIntegral.integral_congr
        intro x _
        have hminus :
            x + (w.im - r) * Complex.I - w =
              ((x - w.re : ℝ) : ℂ) - r * Complex.I := by
          apply Complex.ext <;> simp
        have hplus :
            x + (w.im + r) * Complex.I - w =
              ((x - w.re : ℝ) : ℂ) + r * Complex.I := by
          apply Complex.ext <;> simp
        simpa only [hminus, hplus] using
          inv_horizontal_difference (x - w.re) r hr.ne'
      _ = Real.pi * Complex.I :=
        integral_complex_cauchy_kernel w.re r hr
  have hv :
      (∫ y : ℝ in w.im - r..w.im + r,
        Complex.I •
          ((w.re + r + y * Complex.I - w)⁻¹ -
            (w.re - r + y * Complex.I - w)⁻¹)) =
        Real.pi * Complex.I := by
    calc
      _ = ∫ y : ℝ in w.im - r..w.im + r,
          (2 * (r : ℂ) * Complex.I) *
            (((r ^ 2 + (y - w.im) ^ 2 : ℝ) : ℂ)⁻¹) := by
        apply intervalIntegral.integral_congr
        intro y _
        simp only [smul_eq_mul]
        have hright :
            w.re + r + y * Complex.I - w =
              (r : ℂ) + (y - w.im) * Complex.I := by
          apply Complex.ext <;> simp
        have hleft :
            w.re - r + y * Complex.I - w =
              (-(r : ℝ) : ℂ) + (y - w.im) * Complex.I := by
          apply Complex.ext <;> simp
        rw [hright, hleft]
        simpa only [Complex.ofReal_sub] using
          inv_vertical_difference (y - w.im) r hr.ne'
      _ = Real.pi * Complex.I :=
        integral_complex_cauchy_kernel w.im r hr
  rw [hh, hv]
  ring

/-- The integral of the Cauchy kernel around any axis-parallel rectangle
containing its pole in the interior is `2πi`. -/
theorem rectIntegral_inv_sub_of_mem_Ioo (w : ℂ) (a b c d : ℝ)
    (hwa : a < w.re) (hwb : w.re < b) (hwc : c < w.im) (hwd : w.im < d) :
    rectIntegral (fun z : ℂ ↦ (z - w)⁻¹) a b c d =
      2 * Real.pi * Complex.I := by
  let r : ℝ :=
    min (min (w.re - a) (b - w.re)) (min (w.im - c) (d - w.im)) / 2
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have har : a ≤ w.re - r := by
    dsimp [r]
    have hmin :
        min (min (w.re - a) (b - w.re)) (min (w.im - c) (d - w.im)) ≤
          w.re - a :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hrb : w.re + r ≤ b := by
    dsimp [r]
    have hmin :
        min (min (w.re - a) (b - w.re)) (min (w.im - c) (d - w.im)) ≤
          b - w.re :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hcr : c ≤ w.im - r := by
    dsimp [r]
    have hmin :
        min (min (w.re - a) (b - w.re)) (min (w.im - c) (d - w.im)) ≤
          w.im - c :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrd : w.im + r ≤ d := by
    dsimp [r]
    have hmin :
        min (min (w.re - a) (b - w.re)) (min (w.im - c) (d - w.im)) ≤
          d - w.im :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hleft (e f : ℝ) :
      w ∉ [[a, w.re - r]] ×ℂ [[e, f]] := by
    intro hw
    rw [Complex.mem_reProdIm, uIcc_of_le har] at hw
    linarith [hw.1.2]
  have hright (e f : ℝ) :
      w ∉ [[w.re + r, b]] ×ℂ [[e, f]] := by
    intro hw
    rw [Complex.mem_reProdIm, uIcc_of_le hrb] at hw
    linarith [hw.1.1]
  have hbottom :
      w ∉ [[w.re - r, w.re + r]] ×ℂ [[c, w.im - r]] := by
    intro hw
    rw [Complex.mem_reProdIm, uIcc_of_le hcr] at hw
    linarith [hw.2.2]
  have htop :
      w ∉ [[w.re - r, w.re + r]] ×ℂ [[w.im + r, d]] := by
    intro hw
    rw [Complex.mem_reProdIm, uIcc_of_le hrd] at hw
    linarith [hw.2.1]
  rw [rectIntegral_refine_three (fun z : ℂ ↦ (z - w)⁻¹)
    a (w.re - r) (w.re + r) b c (w.im - r) (w.im + r) d
    (continuous_inv_horizontal w c (ne_of_lt hwc))
    (continuous_inv_horizontal w d (ne_of_gt hwd))
    (continuous_inv_vertical w a (ne_of_lt hwa))
    (continuous_inv_vertical w (w.re - r) (by linarith))
    (continuous_inv_vertical w (w.re + r) (by linarith))
    (continuous_inv_vertical w b (ne_of_gt hwb))]
  rw [rectIntegral_inv_sub_eq_zero w a (w.re - r) c (w.im - r)
      (hleft _ _),
    rectIntegral_inv_sub_eq_zero w a (w.re - r) (w.im - r) (w.im + r)
      (hleft _ _),
    rectIntegral_inv_sub_eq_zero w a (w.re - r) (w.im + r) d
      (hleft _ _),
    rectIntegral_inv_sub_eq_zero w (w.re - r) (w.re + r) c (w.im - r)
      hbottom,
    rectIntegral_inv_sub_centered w r hr,
    rectIntegral_inv_sub_eq_zero w (w.re - r) (w.re + r) (w.im + r) d
      htop,
    rectIntegral_inv_sub_eq_zero w (w.re + r) b c (w.im - r)
      (hright _ _),
    rectIntegral_inv_sub_eq_zero w (w.re + r) b (w.im - r) (w.im + r)
      (hright _ _),
    rectIntegral_inv_sub_eq_zero w (w.re + r) b (w.im + r) d
      (hright _ _)]
  abel

private theorem rectIntervalIntegrable_const_mul_inv (q : ℂ) (w : ℂ)
    (a b c d : ℝ) (hc : c ≠ w.im) (hd : d ≠ w.im)
    (ha : a ≠ w.re) (hb : b ≠ w.re) :
    RectIntervalIntegrable
      (fun z : ℂ ↦ q * (z - w)⁻¹) a b c d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((continuous_inv_horizontal w c hc).const_mul q).intervalIntegrable
      (μ := volume) _ _
  · exact ((continuous_inv_horizontal w d hd).const_mul q).intervalIntegrable
      (μ := volume) _ _
  · exact ((continuous_inv_vertical w b hb).const_mul q).intervalIntegrable
      (μ := volume) _ _
  · exact ((continuous_inv_vertical w a ha).const_mul q).intervalIntegrable
      (μ := volume) _ _

/-- Cauchy's integral formula for an axis-parallel rectangle. -/
theorem rectIntegral_cauchy (φ : ℂ → ℂ) (w : ℂ) (a b c d : ℝ)
    (hwa : a < w.re) (hwb : w.re < b) (hwc : c < w.im) (hwd : w.im < d)
    (hφ : DifferentiableOn ℂ φ ([[a, b]] ×ℂ [[c, d]])) :
    rectIntegral (fun z : ℂ ↦ φ z * (z - w)⁻¹) a b c d =
      (2 * Real.pi * Complex.I) * φ w := by
  have hrect_nhds : ([[a, b]] ×ℂ [[c, d]]) ∈ 𝓝 w := by
    apply Filter.mem_of_superset
      ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (by
        rw [Complex.mem_reProdIm]
        exact ⟨⟨hwa, hwb⟩, ⟨hwc, hwd⟩⟩))
    intro z hz
    rw [Complex.mem_reProdIm] at hz ⊢
    constructor
    · rw [uIcc_of_le (hwa.trans hwb).le]
      exact ⟨hz.1.1.le, hz.1.2.le⟩
    · rw [uIcc_of_le (hwc.trans hwd).le]
      exact ⟨hz.2.1.le, hz.2.2.le⟩
  have hds : DifferentiableOn ℂ (dslope φ w) ([[a, b]] ×ℂ [[c, d]]) :=
    (Complex.differentiableOn_dslope hrect_nhds).2 hφ
  have hdecomp (z : ℂ) (hzw : z ≠ w) :
      φ z * (z - w)⁻¹ = dslope φ w z + φ w * (z - w)⁻¹ := by
    rw [dslope_of_ne φ hzw, slope, vsub_eq_sub, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzw]
    ring
  have heq :
      rectIntegral (fun z : ℂ ↦ φ z * (z - w)⁻¹) a b c d =
        rectIntegral
          (fun z : ℂ ↦ dslope φ w z + φ w * (z - w)⁻¹) a b c d := by
    apply rectIntegral_congr
    · intro x _
      apply hdecomp
      intro hx
      have him := congrArg Complex.im hx
      simp at him
      linarith
    · intro x _
      apply hdecomp
      intro hx
      have him := congrArg Complex.im hx
      simp at him
      linarith
    · intro y _
      apply hdecomp
      intro hy
      have hre := congrArg Complex.re hy
      simp at hre
      linarith
    · intro y _
      apply hdecomp
      intro hy
      have hre := congrArg Complex.re hy
      simp at hre
      linarith
  rw [heq, rectIntegral_add_of_intervalIntegrable]
  · rw [rectIntegral_eq_zero_of_differentiableOn _ _ _ _ _ hds,
      show (fun z : ℂ ↦ φ w * (z - w)⁻¹) =
          fun z ↦ φ w • (z - w)⁻¹ by funext z; rw [smul_eq_mul],
      rectIntegral_smul,
      rectIntegral_inv_sub_of_mem_Ioo w a b c d hwa hwb hwc hwd]
    simp only [zero_add, smul_eq_mul]
    ring
  · exact RectIntervalIntegrable.of_continuousOn hds.continuousOn
  · exact rectIntervalIntegrable_const_mul_inv (φ w) w a b c d
      (ne_of_lt hwc) (ne_of_gt hwd) (ne_of_lt hwa) (ne_of_gt hwb)

end

end Submission.Wiener
