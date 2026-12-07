import Submission.ProductionMorseSaddleChartBandWindingExistence

/-!
# The chart winding datum at the full event radius

`ProductionMorseSaddleChartBandAmbientExistence` reduces the ambient free
homotopy of the saddle band boundary to a `ChartWindingLoop`: the boundary read
inside the *embedded* chart of radius `T.radius`, missing the centre, winding
once.  `ProductionMorseSaddleChartBandWindingExistence` then shows that this is
unsatisfiable at the point of use: `chartWindingLoop_forces_core_chart_point`
places a compact-core point inside the chart parameter ball of radius
`T.radius`, while `hchart` puts that whole ball strictly inside the excised
ball of radius `r` and the core outside it
(`not_chartWindingLoop_of_chart_inside_ball`).

The obstruction is entirely about the radius.  The band boundary does lie in
the chart — the complete-cover hypothesis `hcover` places every zero-fiber
point within distance `2 * r` of the centre in the image of the chart
parameter ball of radius `M.radius` — it simply does not lie in the *shrunken*
ball of radius `T.radius`, which is where the injectivity of the chart is
guaranteed.  Winding, however, needs no injectivity: it needs continuity of
`M.param`, which the production event supplies on the whole radius through
`StandardMorseEventAt.FullRadiusSmooth`
(`ValueSeparatedSignedMorsePackage.chronologicalEventFullRadiusSmooth`).

This file therefore redoes the chart-homotopy chain at radius `M.radius`:

* `exists_regularHomotopy_of_fullChartHomotopy` — the analogue of
  `exists_regularHomotopy_of_chartHomotopy`, with `T.param_differentiableAt`
  replaced by `FullRadiusSmooth.differentiableAt`;
* `FullChartPolarLoop` and `exists_regularHomotopy_of_fullChartPolarLoop` — the
  affine polar interpolation, whose radius stays below `M.radius` because both
  endpoints do;
* `FullChartWindingLoop` and `FullChartWindingLoop.toFullChartPolarLoop` — the
  canonical polar presentation through the covering map `Complex.exp`, so that
  only the placement of the loop in the full chart and the single scalar
  identity `chartAngle … 1 = chartAngle … 0 + 2 π` remain.

Nothing here is refutable by the `T.radius` argument: the compact-core point
which `chartWindingLoop_forces_core_chart_point` exhibits is a chart point of
parameter norm `< M.radius`, and `hcover` says precisely that such points
exist.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## Regular ambient homotopies from full-radius chart homotopies -/

/-- **A punctured full-chart homotopy is a regular ambient homotopy.**  This is
`exists_regularHomotopy_of_chartHomotopy` carried out on the whole event radius
`M.radius` rather than on the embedded radius `T.radius`; the only input which
changes is the source of the differentiability of `M.param`, which is now
`StandardMorseEventAt.FullRadiusSmooth`. -/
theorem exists_regularHomotopy_of_fullChartHomotopy
    {a : ℕ} {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center} (Hs : M.FullRadiusSmooth)
    (T : M.EmbeddedShrink)
    {ρ : ℝ} (hρ : 0 < ρ) (hρrad : ρ < T.radius)
    (z : C(I, EuclideanSpace ℝ (Fin (a + 2 + 2))))
    (h : C(I × I, EuclideanSpace ℝ (Fin 2)))
    (hnorm : ∀ q, ‖h q‖ < M.radius)
    (hne : ∀ q, h q ≠ 0)
    (hzero : ∀ u : I, M.localPoint (h (0, u)) = z u)
    (hone : ∀ u : I,
      h (1, u) = definiteCircleParam ρ (2 * Real.pi * (u : ℝ)))
    (hclosed : ∀ w : I, h (w, 0) = h (w, 1)) :
    ∃ H : ContinuousMap.Homotopy z (T.definiteCircleCurve ρ hρ hρrad),
      (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
        ∀ w : I, H (w, 0) = H (w, 1) := by
  have hcont : Continuous fun q : I × I => M.localPoint (h q) := by
    rw [continuous_iff_continuousAt]
    intro q
    exact (Hs.differentiableAt _ (hnorm q)).continuousAt.comp
      h.continuous.continuousAt
  refine ⟨{ toFun := fun q => M.localPoint (h q)
            continuous_toFun := hcont
            map_zero_left := hzero
            map_one_left := fun u => ?_ }, fun q => ?_, fun w => ?_⟩
  · show M.localPoint (h (1, u)) = M.definiteCircle ρ (2 * Real.pi * (u : ℝ))
    rw [hone u]
    rfl
  · exact M.localPoint_spatialDeriv_surjective_of_ne_zero (h q) (hnorm q) (hne q)
  · show M.localPoint (h (w, 0)) = M.localPoint (h (w, 1))
    rw [hclosed w]

/-! ## Polar loops of the full chart -/

variable {n : ℕ}

/-- **A once-around polar loop of the full event chart.**  As `ChartPolarLoop`,
but the radius is only asked to stay below the *event* radius `M.radius`. -/
structure FullChartPolarLoop {C : FramedLevelCobordism n}
    {center : EuclideanSpace ℝ (Fin (n + 2))}
    (M : StandardMorseEventAt (n := n) C center)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) where
  /-- The chart radius of the loop. -/
  rad : C(I, ℝ)
  /-- The chart angle of the loop. -/
  ang : C(I, ℝ)
  rad_pos : ∀ u : I, 0 < rad u
  rad_lt : ∀ u : I, rad u < M.radius
  /-- The curve is the chart image of the polar loop. -/
  chart : ∀ u : I, M.localPoint (definiteCircleParam (rad u) (ang u)) = z u
  rad_closed : rad 1 = rad 0
  /-- The loop goes exactly once around the puncture. -/
  ang_turn : ang 1 = ang 0 + 2 * Real.pi

/-- **A polar loop of the full chart is a regular ambient homotopy.** -/
theorem exists_regularHomotopy_of_fullChartPolarLoop
    {a : ℕ} {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt (n := a + 2) C center} (Hs : M.FullRadiusSmooth)
    (T : M.EmbeddedShrink)
    {rho : ℝ} (hrho : 0 < rho) (hrhorad : rho < T.radius)
    {z : C(I, EuclideanSpace ℝ (Fin (a + 2 + 2)))}
    (P : FullChartPolarLoop M z) :
    ∃ H : ContinuousMap.Homotopy z (T.definiteCircleCurve rho hrho hrhorad),
      (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
        ∀ w : I, H (w, 0) = H (w, 1) := by
  have hrhoM : rho < M.radius := hrhorad.trans_le T.radius_le
  have hpos : ∀ q : I × I,
      0 < (1 - (q.1 : ℝ)) * P.rad q.2 + (q.1 : ℝ) * rho := fun q =>
    lt_convexComb_of_lt q.1.2.1 q.1.2.2 (P.rad_pos q.2) hrho
  have hlt : ∀ q : I × I,
      (1 - (q.1 : ℝ)) * P.rad q.2 + (q.1 : ℝ) * rho < M.radius := fun q =>
    convexComb_lt_of_lt q.1.2.1 q.1.2.2 (P.rad_lt q.2) hrhoM
  refine exists_regularHomotopy_of_fullChartHomotopy Hs T hrho hrhorad z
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

/-! ## The winding datum of the full chart -/

variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}

/-- **A once-around nonvanishing loop of the full event chart.**  As
`ChartWindingLoop`, but with the parameter norm bounded by `M.radius` rather
than by `T.radius`.

This is the sharpest correct chart-level form of the saddle band residual: at
the point of use, `hcover` puts the whole zero fiber within distance `2 * r` of
the centre in the image of the parameter ball of radius `M.radius`, so the
compact-core point which `chartWindingLoop_forces_core_chart_point` exhibits is
available here — while the `T.radius` version is outright refutable by
`not_chartWindingLoop_of_chart_inside_ball`. -/
structure FullChartWindingLoop (M : StandardMorseEventAt (n := n) C center)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) where
  /-- The chart reading of the curve. -/
  chartMap : C(I, EuclideanSpace ℝ (Fin 2))
  ne_zero : ∀ u : I, chartMap u ≠ 0
  norm_lt : ∀ u : I, ‖chartMap u‖ < M.radius
  /-- The curve is the chart image of its chart reading. -/
  chart : ∀ u : I, M.localPoint (chartMap u) = z u
  closed : chartMap 0 = chartMap 1
  /-- The chart reading winds exactly once around the saddle center. -/
  turn : chartAngle chartMap ne_zero 1 =
    chartAngle chartMap ne_zero 0 + 2 * Real.pi

/-- A once-around full-chart loop is a full-chart polar loop: take the
canonical logarithm lift. -/
def FullChartWindingLoop.toFullChartPolarLoop
    {M : StandardMorseEventAt (n := n) C center}
    {z : C(I, EuclideanSpace ℝ (Fin (n + 2)))} (W : FullChartWindingLoop M z) :
    FullChartPolarLoop M z where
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

/-- **A once-around full-chart loop is a regular ambient homotopy.** -/
theorem exists_regularHomotopy_of_fullChartWindingLoop
    {a : ℕ} {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt (n := a + 2) C center} (Hs : M.FullRadiusSmooth)
    (T : M.EmbeddedShrink)
    {rho : ℝ} (hrho : 0 < rho) (hrhorad : rho < T.radius)
    {z : C(I, EuclideanSpace ℝ (Fin (a + 2 + 2)))}
    (W : FullChartWindingLoop M z) :
    ∃ H : ContinuousMap.Homotopy z (T.definiteCircleCurve rho hrho hrhorad),
      (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
        ∀ w : I, H (w, 0) = H (w, 1) :=
  exists_regularHomotopy_of_fullChartPolarLoop Hs T hrho hrhorad
    W.toFullChartPolarLoop

end Submission
