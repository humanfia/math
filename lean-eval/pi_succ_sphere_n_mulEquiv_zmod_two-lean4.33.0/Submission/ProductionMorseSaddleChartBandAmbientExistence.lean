import Submission.ProductionMorseSaddleChartBandExistence

/-!
# The saddle band boundary as a once-around polar loop of the chart

`ProductionMorseSaddleChartBandExistence` reduced the whole saddle side to one
*ambient* statement: the ambient band boundary loop of a geometric flow band
marking is freely homotopic, through spatially regular ambient points, to the
chart circle `T.definiteCircleCurve ρ hρ hρrad`.

It also supplied `exists_regularHomotopy_of_chartHomotopy`, which turns a
homotopy carried out *inside the chart*, through the punctured disc of radius
`T.radius`, into the required ambient homotopy.  What that leaves is a purely
plane-topological task: exhibit the homotopy in the punctured disc.

This file performs that plane topology once and for all.  A loop of the
punctured disc which is presented in *polar form* — a continuous radius
`rad : C(I, ℝ)` with `0 < rad u < T.radius` and a continuous angle
`ang : C(I, ℝ)` whose total increment is exactly one turn — is homotopic to
the chart circle by the explicit affine interpolation

`(w, u) ↦ definiteCircleParam ((1 - w) * rad u + w * ρ)
    ((1 - w) * ang u + w * (2 π u))`,

which never vanishes (its radius is a convex combination of positive numbers),
never leaves the disc (its radius is a convex combination of numbers below
`T.radius`), is closed in `u` because the angle increment is `2 π`, and lands
on `definiteCircleParam ρ (2 π u)` at `w = 1`.

Hence `exists_regularHomotopy_of_chartPolarLoop`: a `ChartPolarLoop` datum on
the ambient band boundary loop already produces the ambient free homotopy.

That already leaves `ProductionMorseSaddleChartBandPolarInputs` — *no* homotopy,
*no* ambient regularity, *no* frame: on the side the branch topology selects, a
geometric flow band marking whose ambient band boundary loop, read in the event
chart, is a once-around polar loop.  Its capstone is
`productionMorseSaddleSupplies_of_chartBandPolar`.

## Removing the polar presentation as well

`Complex.exp` is a covering map onto the punctured plane, so *every*
nonvanishing chart loop has a polar presentation: `chartLogLift` lifts it,
`chartRadius` is its norm, `chartAngle` is the imaginary part of the lift, and
`definiteCircleParam_chartRadius_chartAngle` says the three fit together.  By
`exists_chartAngle_turn` the angle increment of a closed such loop is always a
whole number of turns.

Hence the sharpest residual reached here,
`ProductionMorseSaddleChartBandPlaneWindingInputs`, whose datum is a
`ChartWindingLoop`: the band boundary lies in the event chart, misses the saddle
center, and its canonical angle increases by exactly `2 π`.  Nothing has to be
constructed beyond the placement of the band boundary in the chart and the
value of one integer.  Its capstone is
`productionMorseSaddleSupplies_of_chartBandPlaneWinding`.

## Chain of reductions provided here

`ProductionMorseSaddleChartBandPlaneWindingInputs a`
  → `ProductionMorseSaddleChartBandPolarInputs a`
  → `ProductionMorseSaddleChartBandAmbientInputs a`
  → `ProductionMorseSaddleSupplies a`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## Convex combinations stay in an open interval -/

theorem convexComb_lt_of_lt {x y d w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hx : x < d) (hy : y < d) : (1 - w) * x + w * y < d := by
  have h1 : (1 - w) * x ≤ (1 - w) * max x y :=
    mul_le_mul_of_nonneg_left (le_max_left x y) (by linarith)
  have h2 : w * y ≤ w * max x y :=
    mul_le_mul_of_nonneg_left (le_max_right x y) hw0
  calc (1 - w) * x + w * y ≤ (1 - w) * max x y + w * max x y := by linarith
    _ = max x y := by ring
    _ < d := max_lt hx hy

theorem lt_convexComb_of_lt {x y c w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hx : c < x) (hy : c < y) : c < (1 - w) * x + w * y := by
  have h1 : (1 - w) * min x y ≤ (1 - w) * x :=
    mul_le_mul_of_nonneg_left (min_le_left x y) (by linarith)
  have h2 : w * min x y ≤ w * y :=
    mul_le_mul_of_nonneg_left (min_le_right x y) hw0
  calc c < min x y := lt_min hx hy
    _ = (1 - w) * min x y + w * min x y := by ring
    _ ≤ (1 - w) * x + w * y := by linarith

/-! ## One full turn does not move a parameter circle point -/

theorem definiteCircleParam_add_two_pi (a theta : ℝ) :
    definiteCircleParam a (theta + 2 * Real.pi) = definiteCircleParam a theta := by
  unfold definiteCircleParam
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ## Polar loops of an event chart -/

variable {n : ℕ}

/-- **A once-around polar loop of an event chart.**  A presentation of an
ambient curve `z` as the chart image of an explicit polar loop of the punctured
disc of radius `T.radius`, whose angle increases by exactly one full turn.

Nothing about frames, homotopies, regularity or `SO` classes occurs: this is a
pair of real-valued functions on the unit interval. -/
structure ChartPolarLoop {C : FramedLevelCobordism n}
    {center : EuclideanSpace ℝ (Fin (n + 2))}
    {M : StandardMorseEventAt (n := n) C center} (T : M.EmbeddedShrink)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) where
  /-- The chart radius of the loop. -/
  rad : C(I, ℝ)
  /-- The chart angle of the loop. -/
  ang : C(I, ℝ)
  rad_pos : ∀ u : I, 0 < rad u
  rad_lt : ∀ u : I, rad u < T.radius
  /-- The curve is the chart image of the polar loop. -/
  chart : ∀ u : I, M.localPoint (definiteCircleParam (rad u) (ang u)) = z u
  rad_closed : rad 1 = rad 0
  /-- The loop goes exactly once around the puncture. -/
  ang_turn : ang 1 = ang 0 + 2 * Real.pi

/-- The explicit chart homotopy from a polar loop to the chart circle: affine
interpolation of both the radius and the angle. -/
def chartPolarHomotopyMap (rad ang : C(I, ℝ)) (rho : ℝ) :
    C(I × I, EuclideanSpace ℝ (Fin 2)) where
  toFun q :=
    definiteCircleParam
      ((1 - (q.1 : ℝ)) * rad q.2 + (q.1 : ℝ) * rho)
      ((1 - (q.1 : ℝ)) * ang q.2 + (q.1 : ℝ) * (2 * Real.pi * (q.2 : ℝ)))
  continuous_toFun := by
    unfold definiteCircleParam pairToMorseParam
    fun_prop

@[simp] theorem chartPolarHomotopyMap_apply (rad ang : C(I, ℝ)) (rho : ℝ)
    (q : I × I) :
    chartPolarHomotopyMap rad ang rho q =
      definiteCircleParam
        ((1 - (q.1 : ℝ)) * rad q.2 + (q.1 : ℝ) * rho)
        ((1 - (q.1 : ℝ)) * ang q.2 + (q.1 : ℝ) * (2 * Real.pi * (q.2 : ℝ))) :=
  rfl

/-- **A polar loop of the chart is a regular ambient homotopy.**  This is the
plane topology of the remaining saddle residual, performed once: a loop of the
punctured chart disc presented in polar form with total angle increment `2 π`
is freely homotopic to the chart circle, hence — by
`exists_regularHomotopy_of_chartHomotopy` — the ambient curve it represents is
freely homotopic to `T.definiteCircleCurve` through spatially regular ambient
points. -/
theorem exists_regularHomotopy_of_chartPolarLoop
    {a : ℕ} {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt (n := a + 2) C center} (T : M.EmbeddedShrink)
    {rho : ℝ} (hrho : 0 < rho) (hrhorad : rho < T.radius)
    {z : C(I, EuclideanSpace ℝ (Fin (a + 2 + 2)))}
    (P : ChartPolarLoop T z) :
    ∃ H : ContinuousMap.Homotopy z (T.definiteCircleCurve rho hrho hrhorad),
      (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
        ∀ w : I, H (w, 0) = H (w, 1) := by
  have hpos : ∀ q : I × I,
      0 < (1 - (q.1 : ℝ)) * P.rad q.2 + (q.1 : ℝ) * rho := fun q =>
    lt_convexComb_of_lt q.1.2.1 q.1.2.2 (P.rad_pos q.2) hrho
  have hlt : ∀ q : I × I,
      (1 - (q.1 : ℝ)) * P.rad q.2 + (q.1 : ℝ) * rho < T.radius := fun q =>
    convexComb_lt_of_lt q.1.2.1 q.1.2.2 (P.rad_lt q.2) hrhorad
  refine exists_regularHomotopy_of_chartHomotopy T hrho hrhorad z
    (chartPolarHomotopyMap P.rad P.ang rho) (fun q => ?_) (fun q => ?_)
    (fun u => ?_) (fun u => ?_) (fun w => ?_)
  · rw [chartPolarHomotopyMap_apply, norm_definiteCircleParam (hpos q).le]
    exact hlt q
  · rw [chartPolarHomotopyMap_apply]
    exact definiteCircleParam_ne_zero (hpos q).ne'
  · have hq : chartPolarHomotopyMap P.rad P.ang rho (0, u) =
        definiteCircleParam (P.rad u) (P.ang u) := by
      rw [chartPolarHomotopyMap_apply]
      norm_num
    rw [hq]
    exact P.chart u
  · rw [chartPolarHomotopyMap_apply]
    norm_num
  · rw [chartPolarHomotopyMap_apply, chartPolarHomotopyMap_apply]
    have hr : ((1 : I) : ℝ) = 1 := rfl
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    simp only [hr, h0, mul_zero, mul_one, P.rad_closed, P.ang_turn]
    rw [show (1 - (w : ℝ)) * (P.ang 0 + 2 * Real.pi) + (w : ℝ) * (2 * Real.pi) =
        ((1 - (w : ℝ)) * P.ang 0 + (w : ℝ) * 0) + 2 * Real.pi from by ring,
      definiteCircleParam_add_two_pi, mul_zero]

/-! ## The canonical angle lift of a nonvanishing chart loop

A polar presentation never has to be produced by hand: every nonvanishing loop
of the chart plane has one, obtained by lifting it through the covering map
`Complex.exp`.  What is genuinely at stake in a `ChartPolarLoop` is therefore
only the *total angle increment*, i.e. the winding number of the loop about the
saddle center.
-/

/-- The complex coordinate of a chart parameter. -/
def chartComplex (u : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨u 0, u 1⟩

@[simp] theorem chartComplex_re (u : EuclideanSpace ℝ (Fin 2)) :
    (chartComplex u).re = u 0 := rfl

@[simp] theorem chartComplex_im (u : EuclideanSpace ℝ (Fin 2)) :
    (chartComplex u).im = u 1 := rfl

theorem norm_chartComplex (u : EuclideanSpace ℝ (Fin 2)) :
    ‖chartComplex u‖ = ‖u‖ := by
  rw [Complex.norm_def, EuclideanSpace.norm_eq]
  congr 1
  simp [Complex.normSq, chartComplex, Fin.sum_univ_two, sq_abs]
  ring

theorem continuous_chartComplex : Continuous chartComplex := by
  have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have heq : chartComplex =
      fun u : EuclideanSpace ℝ (Fin 2) =>
        (u 0 : ℂ) + (u 1 : ℂ) * Complex.I := by
    funext u
    apply Complex.ext <;> simp [chartComplex]
  rw [heq]
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

theorem chartComplex_ne_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    chartComplex u ≠ 0 := by
  intro h
  apply hu
  have hn := norm_chartComplex u
  rw [h, norm_zero] at hn
  exact norm_eq_zero.mp hn.symm

/-- A nonvanishing chart loop, read as a curve of the punctured complex
plane. -/
def puncturedChartCurve (g : C(I, EuclideanSpace ℝ (Fin 2)))
    (hg : ∀ u : I, g u ≠ 0) : C(I, {z : ℂ // z ≠ 0}) where
  toFun u := ⟨chartComplex (g u), chartComplex_ne_zero (hg u)⟩
  continuous_toFun :=
    Continuous.subtype_mk (continuous_chartComplex.comp g.continuous) _

/-- **The canonical logarithm lift.**  `Complex.exp` is a covering map onto the
punctured plane, so every nonvanishing chart loop lifts. -/
def chartLogLift (g : C(I, EuclideanSpace ℝ (Fin 2)))
    (hg : ∀ u : I, g u ≠ 0) : C(I, ℂ) :=
  Complex.isCoveringMap_exp.liftPath (puncturedChartCurve g hg)
    (Complex.log (chartComplex (g 0)))
    (Subtype.ext (Complex.exp_log (chartComplex_ne_zero (hg 0))).symm)

theorem exp_chartLogLift (g : C(I, EuclideanSpace ℝ (Fin 2)))
    (hg : ∀ u : I, g u ≠ 0) (u : I) :
    Complex.exp (chartLogLift g hg u) = chartComplex (g u) :=
  congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftPath_lifts
      (puncturedChartCurve g hg) _ _) u)

/-- The canonical chart angle of a nonvanishing chart loop. -/
def chartAngle (g : C(I, EuclideanSpace ℝ (Fin 2)))
    (hg : ∀ u : I, g u ≠ 0) : C(I, ℝ) where
  toFun u := (chartLogLift g hg u).im
  continuous_toFun := Complex.continuous_im.comp (chartLogLift g hg).continuous

/-- The chart radius of a chart loop is its norm. -/
def chartRadius (g : C(I, EuclideanSpace ℝ (Fin 2))) : C(I, ℝ) where
  toFun u := ‖g u‖
  continuous_toFun := g.continuous.norm

@[simp] theorem chartRadius_apply (g : C(I, EuclideanSpace ℝ (Fin 2)))
    (u : I) : chartRadius g u = ‖g u‖ := rfl

theorem chartRadius_pos (g : C(I, EuclideanSpace ℝ (Fin 2)))
    (hg : ∀ u : I, g u ≠ 0) (u : I) : 0 < chartRadius g u :=
  norm_pos_iff.mpr (hg u)

/-- **The canonical polar presentation.**  Every nonvanishing chart loop is its
own norm times the unit vector at its canonical angle. -/
theorem definiteCircleParam_chartRadius_chartAngle
    (g : C(I, EuclideanSpace ℝ (Fin 2))) (hg : ∀ u : I, g u ≠ 0) (u : I) :
    definiteCircleParam (chartRadius g u) (chartAngle g hg u) = g u := by
  have hexp := exp_chartLogLift g hg u
  have hnorm : ‖g u‖ = Real.exp (chartLogLift g hg u).re := by
    rw [← norm_chartComplex, ← hexp, Complex.norm_exp]
  have e0 : definiteCircleParam (chartRadius g u) (chartAngle g hg u) 0 =
      g u 0 := by
    rw [definiteCircleParam_apply_zero]
    show ‖g u‖ * Real.cos (chartLogLift g hg u).im = g u 0
    rw [hnorm, ← Complex.exp_re, hexp]
    exact chartComplex_re (g u)
  have e1 : definiteCircleParam (chartRadius g u) (chartAngle g hg u) 1 =
      g u 1 := by
    rw [definiteCircleParam_apply_one]
    show ‖g u‖ * Real.sin (chartLogLift g hg u).im = g u 1
    rw [hnorm, ← Complex.exp_im, hexp]
    exact chartComplex_im (g u)
  ext i
  fin_cases i
  · exact e0
  · exact e1

/-- **The angle increment of a nonvanishing chart loop is a whole number of
turns.**  This is the winding number of the loop about the saddle center. -/
theorem exists_chartAngle_turn (g : C(I, EuclideanSpace ℝ (Fin 2)))
    (hg : ∀ u : I, g u ≠ 0) (hcl : g 0 = g 1) :
    ∃ k : ℤ, chartAngle g hg 1 = chartAngle g hg 0 + 2 * Real.pi * k := by
  have h : Complex.exp (chartLogLift g hg 1) =
      Complex.exp (chartLogLift g hg 0) := by
    rw [exp_chartLogLift, exp_chartLogLift, hcl]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, ?_⟩
  have hI : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
      ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  show (chartLogLift g hg 1).im = (chartLogLift g hg 0).im + 2 * Real.pi * k
  rw [hk, hI, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]

/-! ## The chart winding datum -/

variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}

/-- **A once-around nonvanishing chart loop.**  An ambient curve read in the
event chart as a loop that misses the saddle center, stays inside the embedded
radius, and whose canonical angle increases by exactly one full turn.

This is `ChartPolarLoop` with the polar presentation removed: only the
placement of the curve in the chart and its winding number remain. -/
structure ChartWindingLoop {M : StandardMorseEventAt (n := n) C center}
    (T : M.EmbeddedShrink)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) where
  /-- The chart reading of the curve. -/
  chartMap : C(I, EuclideanSpace ℝ (Fin 2))
  ne_zero : ∀ u : I, chartMap u ≠ 0
  norm_lt : ∀ u : I, ‖chartMap u‖ < T.radius
  /-- The curve is the chart image of its chart reading. -/
  chart : ∀ u : I, M.localPoint (chartMap u) = z u
  closed : chartMap 0 = chartMap 1
  /-- The chart reading winds exactly once around the saddle center. -/
  turn : chartAngle chartMap ne_zero 1 =
    chartAngle chartMap ne_zero 0 + 2 * Real.pi

/-- A once-around chart loop is a polar loop: take the canonical lift. -/
def ChartWindingLoop.toChartPolarLoop
    {M : StandardMorseEventAt (n := n) C center} {T : M.EmbeddedShrink}
    {z : C(I, EuclideanSpace ℝ (Fin (n + 2)))} (W : ChartWindingLoop T z) :
    ChartPolarLoop T z where
  rad := chartRadius W.chartMap
  ang := chartAngle W.chartMap W.ne_zero
  rad_pos u := chartRadius_pos W.chartMap W.ne_zero u
  rad_lt u := W.norm_lt u
  chart u := by
    rw [definiteCircleParam_chartRadius_chartAngle]
    exact W.chart u
  rad_closed := by
    show ‖W.chartMap 1‖ = ‖W.chartMap 0‖
    rw [W.closed]
  ang_turn := W.turn

/-! ## The remaining saddle residual, in polar chart form -/

/-- **The saddle residual with the ambient homotopy removed.**  Per embedded
saddle chart, cutting radius, level scale, tamed fields on the two adjacent
regular slices and a compact-core time field whose safe interval already
contains the level scale: on whichever side the branch topology selects, a
*geometric* flow band marking whose ambient band boundary loop is the chart
image of a once-around polar loop of the punctured chart disc.

The ambient band boundary loop is the closed circuit of four actual orbit arcs
— the chart-interior arcs of the two before orbits and the two chart-interior
arcs of the after orbit — joined by the four actual critical-slab flow lines
through the marked cuts.  The residual is therefore exactly: this circuit lies
in the event chart, misses the saddle center, and winds once around it.

Compared with `ProductionMorseSaddleChartBandAmbientInputs` the free homotopy
and its regularity clause have both disappeared: what is asked for is a pair of
real functions on `I`. -/
abbrev ProductionMorseSaddleChartBandPolarInputs (a : ℕ) :=
  ∀ {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (r : ℝ) (_hr : 0 < r)
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) r))
    (_hsafe : s ^ 2 ≤ R.safeTime),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      ∃ F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos),
        Nonempty (ChartPolarLoop T F.ambientBandCurve)) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg),
        Nonempty (ChartPolarLoop T F.ambientBandCurve))

/-- **The polar residual implies the ambient one.** -/
theorem productionMorseSaddleChartBandAmbientInputs_of_chartBandPolar
    {a : ℕ} (KB : ProductionMorseSaddleChartBandPolarInputs a) :
    ProductionMorseSaddleChartBandAmbientInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
    r hr R hsafe
  obtain ⟨hmerge, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos r hr R hsafe
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨F, ⟨P⟩⟩ := hmerge hne heq
    obtain ⟨H, hreg, hcl⟩ :=
      exists_regularHomotopy_of_chartPolarLoop T hρ hρrad P
    exact ⟨F, H, hreg, hcl⟩
  · obtain ⟨F, ⟨P⟩⟩ := hsplit hne heq
    obtain ⟨H, hreg, hcl⟩ :=
      exists_regularHomotopy_of_chartPolarLoop T hρ hρrad P
    exact ⟨F, H, hreg, hcl⟩

/-- **The whole saddle side from one polar chart loop.**  The pairing family,
the chart-circle `SO(2)` angle ledger and the exterior transports are all
already discharged; what remains is that the boundary of the saddle band, read
in the event chart, is a once-around loop of the punctured disc. -/
theorem productionMorseSaddleSupplies_of_chartBandPolar
    {a : ℕ} (KB : ProductionMorseSaddleChartBandPolarInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_chartBandAmbient
    (productionMorseSaddleChartBandAmbientInputs_of_chartBandPolar KB)

/-! ## The remaining saddle residual, in chart winding form -/

/-- **The saddle residual as a winding statement.**  Per embedded saddle chart,
cutting radius, level scale, tamed fields on the two adjacent regular slices
and a compact-core time field whose safe interval already contains the level
scale: on whichever side the branch topology selects, a *geometric* flow band
marking whose ambient band boundary loop lies in the event chart, misses the
saddle center, and winds exactly once around it.

This is the sharpest form of the residual reached here.  Compared with
`ProductionMorseSaddleChartBandPolarInputs` the polar presentation has become
automatic — every nonvanishing chart loop has one, by lifting through the
covering map `Complex.exp` — so what is asked for is only the *placement* of the
band boundary in the chart together with the single scalar identity
`chartAngle … 1 = chartAngle … 0 + 2 π`.

The ambient band boundary loop is the closed circuit of four actual orbit arcs
— the chart-interior arcs of the two before orbits and the two chart-interior
arcs of the after orbit — joined by the four actual critical-slab flow lines
through the marked cuts.  So the residual is literally: this circuit is a loop
of the punctured event chart of winding number one. -/
abbrev ProductionMorseSaddleChartBandPlaneWindingInputs (a : ℕ) :=
  ∀ {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (r : ℝ) (_hr : 0 < r)
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) r))
    (_hsafe : s ^ 2 ≤ R.safeTime),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      ∃ F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos),
        Nonempty (ChartWindingLoop T F.ambientBandCurve)) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg),
        Nonempty (ChartWindingLoop T F.ambientBandCurve))

/-- **The winding residual implies the polar one.** -/
theorem productionMorseSaddleChartBandPolarInputs_of_chartBandPlaneWinding
    {a : ℕ} (KB : ProductionMorseSaddleChartBandPlaneWindingInputs a) :
    ProductionMorseSaddleChartBandPolarInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
    r hr R hsafe
  obtain ⟨hmerge, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos r hr R hsafe
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨F, ⟨W⟩⟩ := hmerge hne heq
    exact ⟨F, ⟨W.toChartPolarLoop⟩⟩
  · obtain ⟨F, ⟨W⟩⟩ := hsplit hne heq
    exact ⟨F, ⟨W.toChartPolarLoop⟩⟩

/-- **The whole saddle side from one chart winding datum.**  Everything else on
the saddle frontier is discharged: the pairing family, the chart-circle `SO(2)`
angle ledger, the exterior transports, the reduction of the frame ledger to an
ambient homotopy, and the plane topology of the punctured chart disc.  What
remains is the single geometric statement that the boundary of the saddle band
is a loop of the punctured event chart of winding number one. -/
theorem productionMorseSaddleSupplies_of_chartBandPlaneWinding
    {a : ℕ} (KB : ProductionMorseSaddleChartBandPlaneWindingInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_chartBandPolar
    (productionMorseSaddleChartBandPolarInputs_of_chartBandPlaneWinding KB)

end Submission
