import Submission.ProductionMorseSaddleRebasedCapstone

/-!
# Reversal invariance of the ambient band ledger

`pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass` reads the band
ledger off a free homotopy from `F.ambientBandCurve` to the chart circle.  The
homotopy is produced from a `FullChartWindingLoop`, whose `turn` field demands
the chart angle increment `+2 π`.

That sign is *not* available on both sides of the saddle.  The two local
segment parametrizations of `FramedMorseEventExcision` run in opposite angular
senses:

* `saddlePositiveArc b a c = (signedBranch b (√(a² + c²)), c)` — the positive
  level is parametrized by its **`y`** coordinate, so on the branch `x < 0` the
  chart angle *decreases* as the parameter increases;
* `saddleNegativeArc b a c = (c, signedBranch b (√(a² + c²)))` — the negative
  level is parametrized by its **`x`** coordinate, so on the branch `y < 0` the
  chart angle *increases*.

Both rebased parametrizations are based at the `.negative` branch segment's own
starting point (`saddle*RebasedParam.p = saddle*SpatialSegment .negative … 0`),
which is the third-quadrant end in both cases.  Hence the pinned merge band
runs `Q3 → Q2` on its first after arc — clockwise — while the pinned split band
runs `Q3 → Q4` — counterclockwise.  The band circuit crosses each of the four
coordinate half-axes exactly once (the four connectors stay inside one open
quadrant, by the sign conclusions of `exists_saddleEndpointLevelParamCapture`),
so its winding is `-1` on the merge side and `+1` on the split side.

The ledger, however, is `ZMod 2`-valued: `loopClassZ2_reverse` says a loop and
its time reversal have the same stable class.  This file therefore removes the
sign from the residual once and for all:

* `revCM` — time reversal of a curve on the unit interval;
* `loopClassZ2_regularZeroFrame_revCM` — the canonical slice frame of a
  reversed ambient loop has the same `ZMod 2` class;
* `pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass_of_rev` — a free
  homotopy from the **reversed** band boundary to the chart circle computes the
  same band ledger.

Downstream this lets the winding residual ask only for a chart reading of one
of the two orientations, which is what the geometry actually supplies.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval ContDiff

namespace Submission

/-! ## Time reversal of a curve -/

/-- The time reversal of a continuous map on the unit interval. -/
def revCM {X : Type*} [TopologicalSpace X] (z : C(I, X)) : C(I, X) :=
  z.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

@[simp] theorem revCM_apply {X : Type*} [TopologicalSpace X] (z : C(I, X))
    (u : I) : revCM z u = z (unitInterval.symm u) := rfl

theorem revCM_closed {X : Type*} [TopologicalSpace X] {z : C(I, X)}
    (h : z 0 = z 1) : revCM z 0 = revCM z 1 := by
  show z (unitInterval.symm 0) = z (unitInterval.symm 1)
  rw [unitInterval.symm_zero, unitInterval.symm_one, h]

/-! ## Reversal invariance of the canonical slice frame class -/

variable {n : ℕ}

/-- The canonical slice frame of a reversed ambient curve is the reversed
canonical slice frame. -/
theorem regularZeroFrame_revCM
    {G : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiff ℝ ∞ G) (z : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hz : ∀ q, Function.Surjective (spatialDeriv G (z q)))
    (hz' : ∀ q, Function.Surjective (spatialDeriv G (revCM z q))) :
    regularZeroFrame hG (revCM z) hz' =
      reverseLoop (regularZeroFrame hG z hz) := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  rfl

/-- **The ledger is reversal invariant.**  The canonical slice frame of a
reversed ambient loop has the same stable `ZMod 2` class. -/
theorem loopClassZ2_regularZeroFrame_revCM
    {G : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiff ℝ ∞ G) (z : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hz : ∀ q, Function.Surjective (spatialDeriv G (z q)))
    (hz' : ∀ q, Function.Surjective (spatialDeriv G (revCM z q)))
    (hclosed : z 0 = z 1) :
    loopClassZ2 (regularZeroFrame hG (revCM z) hz')
        (regularZeroFrame_closed hG (revCM z) hz' (revCM_closed hclosed)) =
      loopClassZ2 (regularZeroFrame hG z hz)
        (regularZeroFrame_closed hG z hz hclosed) := by
  have hEq : regularZeroFrame hG (revCM z) hz' =
      reverseLoop (regularZeroFrame hG z hz) :=
    regularZeroFrame_revCM hG z hz hz'
  calc loopClassZ2 (regularZeroFrame hG (revCM z) hz')
          (regularZeroFrame_closed hG (revCM z) hz' (revCM_closed hclosed))
      = loopClassZ2 (reverseLoop (regularZeroFrame hG z hz))
          (reverseLoop_closed
            (regularZeroFrame_closed hG z hz hclosed)) :=
        loopClassZ2_congr_fun _ _ hEq
    _ = loopClassZ2 (regularZeroFrame hG z hz)
          (regularZeroFrame_closed hG z hz hclosed) :=
        loopClassZ2_reverse _ _

/-! ## The reversed band ledger -/

/-- **The reversed ambient homotopy computes the same band ledger.**

This is `pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass` with the
band boundary traversed backwards.  Nothing changes, because the invariant is
`ZMod 2`-valued. -/
theorem pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass_of_rev
    {a : ℕ} {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center} (T : M.EmbeddedShrink)
    {ρ : ℝ} (hρ : 0 < ρ) (hρrad : ρ < T.radius)
    {Kcore : Set (EuclideanSpace ℝ (Fin (a + 2 + 2)))}
    {R : CompactTimeTamedField C.toLevelCobordismData Kcore}
    {tbefore tafter : ℝ}
    {hbefore : sliceRegular C.toLevelCobordismData.G tbefore}
    {hafter : sliceRegular C.toLevelCobordismData.G tafter}
    {Vbefore : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
    {Vafter : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (H : ContinuousMap.Homotopy (revCM F.ambientBandCurve)
      (T.definiteCircleCurve ρ hρ hρrad))
    (hreg : ∀ q, Function.Surjective (spatialDeriv C.G (H q)))
    (hHclosed : ∀ w : I, H (w, 0) = H (w, 1)) :
    pathLoopClassZ2 F.toMarking.bandComparisonLoop =
      T.chartCircleFrameClass hρ hρrad := by
  have hrevreg : ∀ q,
      Function.Surjective (spatialDeriv C.G (revCM F.ambientBandCurve q)) :=
    fun q => F.ambientBandCurve_regular _
  have hcongr := loopClassZ2_regularZeroFrame_congr C.smooth H hreg
    (revCM_closed F.ambientBandCurve_closed)
    (T.definiteCircleCurve_closed ρ hρ hρrad) hHclosed
  rw [F.pathLoopClassZ2_bandComparisonLoop_eq_ambient]
  exact (loopClassZ2_regularZeroFrame_revCM C.smooth F.ambientBandCurve
    F.ambientBandCurve_regular hrevreg F.ambientBandCurve_closed).symm.trans
      hcongr

/-- **The orientation-free band ledger.**  A full chart winding loop on the
band boundary read in *either* orientation computes the band ledger.

This is the only place where the sign of the chart winding is used, and it is
used symmetrically. -/
theorem pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass_of_signed
    {a : ℕ} {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt (n := a + 2) C center} (Hs : M.FullRadiusSmooth)
    (T : M.EmbeddedShrink) {ρ : ℝ} (hρ : 0 < ρ) (hρrad : ρ < T.radius)
    {Kcore : Set (EuclideanSpace ℝ (Fin (a + 2 + 2)))}
    {R : CompactTimeTamedField C.toLevelCobordismData Kcore}
    {tbefore tafter : ℝ}
    {hbefore : sliceRegular C.toLevelCobordismData.G tbefore}
    {hafter : sliceRegular C.toLevelCobordismData.G tafter}
    {Vbefore : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
    {Vafter : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (hW : Nonempty (FullChartWindingLoop M F.ambientBandCurve) ∨
      Nonempty (FullChartWindingLoop M (revCM F.ambientBandCurve))) :
    pathLoopClassZ2 F.toMarking.bandComparisonLoop =
      T.chartCircleFrameClass hρ hρrad := by
  rcases hW with hforward | hbackward
  · obtain ⟨W⟩ := hforward
    obtain ⟨H, hregH, hHclosed⟩ :=
      exists_regularHomotopy_of_fullChartWindingLoop Hs T hρ hρrad W
    exact pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass T hρ hρrad
      F H hregH hHclosed
  · obtain ⟨W⟩ := hbackward
    obtain ⟨H, hregH, hHclosed⟩ :=
      exists_regularHomotopy_of_fullChartWindingLoop Hs T hρ hρrad W
    exact pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass_of_rev
      T hρ hρrad F H hregH hHclosed

end Submission
