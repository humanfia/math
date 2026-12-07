import Submission.ProductionMorseSaddleFullChartWinding

/-!
# Building a `FullChartWindingLoop` from explicit polar data

`FullChartWindingLoop` is stated in terms of the *canonical* angle
`chartAngle`, the imaginary part of the canonical logarithm lift produced by
the covering map `Complex.exp`.  Every concrete construction of a chart
reading, however, produces the reading in polar form: a continuous radius and
a continuous angle whose increments one controls piecewise.

This file bridges the two, once and for all:

* `chartComplex_definiteCircleParam` — the complex coordinate of a polar chart
  parameter is `r · exp (i θ)`;
* `chartLogLift_eq_polar` — *any* continuous polar presentation of a
  nonvanishing chart loop differs from the canonical logarithm lift by a
  constant, by uniqueness of path lifting through `Complex.exp`
  (`IsCoveringMap.eq_liftPath_iff'`);
* `chartAngle_sub_ang_const` — hence the canonical angle differs from the given
  angle by a constant, so the two have the *same increments*;
* `FullChartWindingLoop.ofPolar` — the constructor: a continuous radius `rad`
  and angle `ang` with `0 < rad u < M.radius`,
  `M.localPoint (definiteCircleParam (rad u) (ang u)) = z u`, `rad 0 = rad 1`
  and `ang 1 = ang 0 + 2 π` give a `FullChartWindingLoop M z`.

This is the converse of `FullChartWindingLoop.toFullChartPolarLoop` and is what
any piecewise construction of the saddle band chart reading needs: it removes
the canonical logarithm from the obligation and replaces it by an arbitrary
continuous angle with total increment `2 π`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## The complex coordinate of a polar chart parameter -/

theorem chartComplex_definiteCircleParam (r a : ℝ) :
    chartComplex (definiteCircleParam r a) =
      (r : ℂ) * Complex.exp ((a : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp only [chartComplex_re, definiteCircleParam_apply_zero, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  · simp only [chartComplex_im, definiteCircleParam_apply_one, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

theorem exp_polar_eq_chartComplex {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Complex.exp ((Real.log r : ℂ) + (a : ℂ) * Complex.I) =
      chartComplex (definiteCircleParam r a) := by
  rw [Complex.exp_add, chartComplex_definiteCircleParam]
  congr 1
  rw [← Complex.ofReal_exp, Real.exp_log hr]

/-! ## Uniqueness of the logarithm lift -/

/-- **Any continuous polar presentation is the canonical logarithm lift up to a
constant.**  Both are continuous lifts of the same curve of the punctured plane
through the covering map `Complex.exp`, so they agree once they agree at `0`. -/
theorem chartLogLift_eq_polar (g : C(I, EuclideanSpace ℝ (Fin 2)))
    (hg : ∀ u : I, g u ≠ 0) (rad ang : C(I, ℝ)) (hrad : ∀ u : I, 0 < rad u)
    (hpolar : ∀ u : I, definiteCircleParam (rad u) (ang u) = g u) (u : I) :
    chartLogLift g hg u =
      (Real.log (rad u) : ℂ) + (ang u : ℂ) * Complex.I +
        (Complex.log (chartComplex (g 0)) -
          ((Real.log (rad 0) : ℂ) + (ang 0 : ℂ) * Complex.I)) := by
  set c : ℂ := Complex.log (chartComplex (g 0)) -
    ((Real.log (rad 0) : ℂ) + (ang 0 : ℂ) * Complex.I) with hc
  have hgc : chartComplex (g 0) ≠ 0 := chartComplex_ne_zero (hg 0)
  have hexpc : Complex.exp c = 1 := by
    rw [hc, Complex.exp_sub, exp_polar_eq_chartComplex (hrad 0) (ang 0),
      hpolar 0, Complex.exp_log hgc, div_self hgc]
  have hcont : Continuous fun w : I =>
      (Real.log (rad w) : ℂ) + (ang w : ℂ) * Complex.I + c := by
    have hlog : Continuous fun w : I => Real.log (rad w) := by
      rw [continuous_iff_continuousAt]
      intro w
      exact (Real.continuousAt_log (hrad w).ne').comp rad.continuous.continuousAt
    have h1 : Continuous fun w : I => (Real.log (rad w) : ℂ) :=
      Complex.continuous_ofReal.comp hlog
    have h2 : Continuous fun w : I => (ang w : ℂ) :=
      Complex.continuous_ofReal.comp ang.continuous
    exact (h1.add (h2.mul continuous_const)).add continuous_const
  set Γ : C(I, ℂ) := ⟨fun w => (Real.log (rad w) : ℂ) + (ang w : ℂ) * Complex.I + c,
    hcont⟩ with hΓ
  have hlifts : (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ :
      {z : ℂ // z ≠ 0})) ∘ Γ = puncturedChartCurve g hg := by
    funext w
    apply Subtype.ext
    show Complex.exp ((Real.log (rad w) : ℂ) + (ang w : ℂ) * Complex.I + c) =
      chartComplex (g w)
    rw [Complex.exp_add, hexpc, mul_one,
      exp_polar_eq_chartComplex (hrad w) (ang w), hpolar w]
  have hzero : Γ 0 = Complex.log (chartComplex (g 0)) := by
    show (Real.log (rad 0) : ℂ) + (ang 0 : ℂ) * Complex.I + c = _
    rw [hc]
    ring
  have hEq : Γ = chartLogLift g hg := by
    unfold chartLogLift
    exact (Complex.isCoveringMap_exp.eq_liftPath_iff' _).mpr ⟨hlifts, hzero⟩
  exact (congrArg (fun f : C(I, ℂ) => f u) hEq).symm

/-- **The canonical chart angle has the same increments as any continuous
angle.** -/
theorem chartAngle_eq_ang_add_const (g : C(I, EuclideanSpace ℝ (Fin 2)))
    (hg : ∀ u : I, g u ≠ 0) (rad ang : C(I, ℝ)) (hrad : ∀ u : I, 0 < rad u)
    (hpolar : ∀ u : I, definiteCircleParam (rad u) (ang u) = g u) (u : I) :
    chartAngle g hg u =
      ang u + (Complex.log (chartComplex (g 0))).im - ang 0 := by
  show (chartLogLift g hg u).im = _
  rw [chartLogLift_eq_polar g hg rad ang hrad hpolar u]
  simp [Complex.add_im, Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **Increment form.**  The canonical angle and the given angle turn by the
same amount between any two parameters. -/
theorem chartAngle_sub_chartAngle (g : C(I, EuclideanSpace ℝ (Fin 2)))
    (hg : ∀ u : I, g u ≠ 0) (rad ang : C(I, ℝ)) (hrad : ∀ u : I, 0 < rad u)
    (hpolar : ∀ u : I, definiteCircleParam (rad u) (ang u) = g u) (u v : I) :
    chartAngle g hg u - chartAngle g hg v = ang u - ang v := by
  rw [chartAngle_eq_ang_add_const g hg rad ang hrad hpolar u,
    chartAngle_eq_ang_add_const g hg rad ang hrad hpolar v]
  ring

/-! ## The constructor -/

variable {n : ℕ}
variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}

/-- The chart parameter loop of an explicit polar presentation. -/
def polarChartMap (rad ang : C(I, ℝ)) : C(I, EuclideanSpace ℝ (Fin 2)) where
  toFun u := definiteCircleParam (rad u) (ang u)
  continuous_toFun := by
    unfold definiteCircleParam pairToMorseParam
    fun_prop

@[simp] theorem polarChartMap_apply (rad ang : C(I, ℝ)) (u : I) :
    polarChartMap rad ang u = definiteCircleParam (rad u) (ang u) := rfl

/-- **A once-around polar presentation is a full-chart winding loop.**

This is the converse of `FullChartWindingLoop.toFullChartPolarLoop`: the
canonical angle of the polar chart map differs from `ang` by a constant, so the
single turn of `ang` *is* the single turn of the canonical angle. -/
def FullChartWindingLoop.ofPolar {M : StandardMorseEventAt (n := n) C center}
    {z : C(I, EuclideanSpace ℝ (Fin (n + 2)))} (rad ang : C(I, ℝ))
    (hpos : ∀ u : I, 0 < rad u) (hlt : ∀ u : I, rad u < M.radius)
    (hchart : ∀ u : I, M.localPoint (definiteCircleParam (rad u) (ang u)) = z u)
    (hradcl : rad 0 = rad 1) (hangturn : ang 1 = ang 0 + 2 * Real.pi) :
    FullChartWindingLoop M z where
  chartMap := polarChartMap rad ang
  ne_zero u := definiteCircleParam_ne_zero (hpos u).ne'
  norm_lt u := by
    show ‖definiteCircleParam (rad u) (ang u)‖ < M.radius
    rw [norm_definiteCircleParam (hpos u).le]
    exact hlt u
  chart u := hchart u
  closed := by
    show definiteCircleParam (rad 0) (ang 0) = definiteCircleParam (rad 1) (ang 1)
    rw [hangturn, definiteCircleParam_add_two_pi, hradcl]
  turn := by
    have hsub := chartAngle_sub_chartAngle (polarChartMap rad ang)
      (fun u => definiteCircleParam_ne_zero (hpos u).ne') rad ang hpos
      (fun u => rfl) 1 0
    rw [hangturn] at hsub
    linarith [hsub]

end Submission
