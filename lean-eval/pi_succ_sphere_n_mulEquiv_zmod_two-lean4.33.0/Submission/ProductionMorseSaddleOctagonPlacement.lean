import Submission.ProductionMorseSaddleQuarterAngle
import Submission.ProductionMorseSaddleReversedFrameClass

/-!
# The band winding from eight *purely local* chart placements

This file eliminates the angle ledger from the saddle band residual.

`ProductionMorseSaddleQuarterAngle` supplies four continuous angle branches, one
per open coordinate half-plane, which hand over to each other with no shift on
each open quadrant except for one `2 π` on the last handover.  Here that is
turned into the statement one actually wants:

> **If the eight arcs of the band circuit are read in the chart by eight
> continuous chart maps whose signs run once around the four quadrants, the
> circuit winds exactly once.**

Concretely, `fullChartWindingLoop_of_octagonPlacement` asks only for

* eight chart maps `η₁ … η₈` of parameter norm `≤ r < T.radius` with
  `M.localPoint ∘ ηᵢ` the `i`-th arc of `SaddleFlowBandMarking.ambientBandLoop`;
* eight *sign* conditions: the two before-level arcs keep the sign of their
  second coordinate, the two after-level arcs keep the sign of their first, and
  the four connectors keep both — in the cyclic pattern
  `Q2, Q2/Q3, Q3, Q3/Q4, Q4, Q4/Q1, Q1, Q1/Q2`.

Nothing else.  No angle, no winding number, no polar bookkeeping: the eight
junction equalities `ηᵢ 1 = ηᵢ₊₁ 0` are *derived* from `T.param_injOn`, because
the two arcs meeting at a junction pass through the same ambient point and both
readings have norm below the injectivity radius.

`fullChartWindingLoop_rev_of_octagonPlacement` is the mirror image, for a
circuit which runs the other way around; it produces a winding loop on
`revCM F.ambientBandCurve`, which is all the orientation-free residual
`ChronologicalSaddleRebasedBandWindingSigned` asks for.  The two together are
packaged as `octagonPlacement_windingLoop_or_rev`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## Shifting a polar reading by a whole turn -/

section Shift

variable {n : ℕ}
variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}
variable {x y : ↥C.toLevelCobordismData.regularPoints} {z : Path x y}

/-- A polar reading with its angle lowered by one full turn. -/
def ArcPolar.subTwoPi (A : ArcPolar M z) : ArcPolar M z where
  chartMap := A.chartMap
  ang := ⟨fun u => A.ang u - 2 * Real.pi,
    A.ang.continuous.sub continuous_const⟩
  ne_zero := A.ne_zero
  norm_lt := A.norm_lt
  polar u := by
    have h := A.polar u
    show definiteCircleParam ‖A.chartMap u‖ (A.ang u - 2 * Real.pi) =
      A.chartMap u
    have hshift : definiteCircleParam ‖A.chartMap u‖
        (A.ang u - 2 * Real.pi + 2 * Real.pi) =
        definiteCircleParam ‖A.chartMap u‖ (A.ang u - 2 * Real.pi) :=
      definiteCircleParam_add_two_pi _ _
    rw [show A.ang u - 2 * Real.pi + 2 * Real.pi = A.ang u by ring] at hshift
    rw [← hshift]
    exact h
  chart := A.chart

@[simp] theorem ArcPolar.subTwoPi_chartMap (A : ArcPolar M z) :
    A.subTwoPi.chartMap = A.chartMap := rfl

@[simp] theorem ArcPolar.subTwoPi_ang_apply (A : ArcPolar M z) (u : I) :
    A.subTwoPi.ang u = A.ang u - 2 * Real.pi := rfl

/-- A polar reading with its angle raised by one full turn. -/
def ArcPolar.addTwoPi (A : ArcPolar M z) : ArcPolar M z where
  chartMap := A.chartMap
  ang := ⟨fun u => A.ang u + 2 * Real.pi,
    A.ang.continuous.add continuous_const⟩
  ne_zero := A.ne_zero
  norm_lt := A.norm_lt
  polar u := by
    show definiteCircleParam ‖A.chartMap u‖ (A.ang u + 2 * Real.pi) =
      A.chartMap u
    rw [definiteCircleParam_add_two_pi]
    exact A.polar u
  chart := A.chart

@[simp] theorem ArcPolar.addTwoPi_chartMap (A : ArcPolar M z) :
    A.addTwoPi.chartMap = A.chartMap := rfl

@[simp] theorem ArcPolar.addTwoPi_ang_apply (A : ArcPolar M z) (u : I) :
    A.addTwoPi.ang u = A.ang u + 2 * Real.pi := rfl

end Shift

/-! ## The junction lemma -/

section Junction

variable {n : ℕ}
variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **Two chart readings of the same ambient point agree.**  Both parameters lie
in the ball on which the chart is injective. -/
theorem chartParam_eq_of_localPoint_eq (T : M.EmbeddedShrink) {r : ℝ}
    (hr : r < T.radius) {v w : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ r)
    (hw : ‖w‖ ≤ r) (h : M.localPoint v = M.localPoint w) : v = w := by
  have hball : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ r →
      p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right]
    exact hp.trans_lt hr
  exact T.param_injOn (hball _ hv) (hball _ hw) h

/-- The ambient endpoints of two consecutive arcs of a concatenation agree. -/
theorem ambientOfRegularPath_junction
    {x y w : ↥C.toLevelCobordismData.regularPoints} (a : Path x y)
    (b : Path y w) :
    ambientOfRegularPath a 1 = ambientOfRegularPath b 0 :=
  congrArg Subtype.val (a.target.trans b.source.symm)

end Junction

/-! ## The eight-arc placement -/

section Octagon

variable {n : ℕ}
variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C.toLevelCobordismData K}
variable {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
variable {Vafter : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
variable {M : StandardMorseEventAt (n := n) C center}
variable {F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat}

/-- The first arc of the band circuit: the chart-interior arc of the first
before orbit. -/
abbrev bandArc₁ (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter
    O₁ O₂ Ohat) :=
  (Submission.loopWrap F.ambientBefore₁Loop F.before₁Cut₁ F.before₁Cut₀).symm

/-- The third arc of the band circuit: the first after-orbit complementary
arc. -/
abbrev bandArc₃ (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter
    O₁ O₂ Ohat) :=
  F.ambientAfterLoop.subpath F.afterCut₁ F.afterCut₂

/-- The fifth arc of the band circuit: the chart-interior arc of the second
before orbit. -/
abbrev bandArc₅ (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter
    O₁ O₂ Ohat) :=
  (Submission.loopWrap F.ambientBefore₂Loop F.before₂Cut₁ F.before₂Cut₀).symm

/-- The seventh arc of the band circuit: the second after-orbit complementary
arc. -/
abbrev bandArc₇ (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter
    O₁ O₂ Ohat) :=
  Submission.loopWrap F.ambientAfterLoop F.afterCut₃ F.afterCut₀

/-- **The eight-arc chart placement of a saddle band.**

Eight chart maps for the eight arcs of `SaddleFlowBandMarking.ambientBandLoop`,
of parameter norm uniformly below the injectivity radius.  No angle and no
signs: those are supplied separately, and are the only thing that decides the
winding. -/
structure OctagonPlacement (T : M.EmbeddedShrink)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (r : ℝ) where
  /-- Chart map of the first before-orbit complementary arc. -/
  eta₁ : C(I, EuclideanSpace ℝ (Fin 2))
  /-- Chart map of the first connector. -/
  eta₂ : C(I, EuclideanSpace ℝ (Fin 2))
  /-- Chart map of the first after-orbit complementary arc. -/
  eta₃ : C(I, EuclideanSpace ℝ (Fin 2))
  /-- Chart map of the second connector. -/
  eta₄ : C(I, EuclideanSpace ℝ (Fin 2))
  /-- Chart map of the second before-orbit complementary arc. -/
  eta₅ : C(I, EuclideanSpace ℝ (Fin 2))
  /-- Chart map of the third connector. -/
  eta₆ : C(I, EuclideanSpace ℝ (Fin 2))
  /-- Chart map of the second after-orbit complementary arc. -/
  eta₇ : C(I, EuclideanSpace ℝ (Fin 2))
  /-- Chart map of the fourth connector. -/
  eta₈ : C(I, EuclideanSpace ℝ (Fin 2))
  norm₁ : ∀ u : I, ‖eta₁ u‖ ≤ r
  norm₂ : ∀ u : I, ‖eta₂ u‖ ≤ r
  norm₃ : ∀ u : I, ‖eta₃ u‖ ≤ r
  norm₄ : ∀ u : I, ‖eta₄ u‖ ≤ r
  norm₅ : ∀ u : I, ‖eta₅ u‖ ≤ r
  norm₆ : ∀ u : I, ‖eta₆ u‖ ≤ r
  norm₇ : ∀ u : I, ‖eta₇ u‖ ≤ r
  norm₈ : ∀ u : I, ‖eta₈ u‖ ≤ r
  chart₁ : ∀ u : I, M.localPoint (eta₁ u) = ambientOfRegularPath (bandArc₁ F) u
  chart₂ : ∀ u : I, M.localPoint (eta₂ u) =
    ambientOfRegularPath F.ambientConnector₁ u
  chart₃ : ∀ u : I, M.localPoint (eta₃ u) = ambientOfRegularPath (bandArc₃ F) u
  chart₄ : ∀ u : I, M.localPoint (eta₄ u) =
    ambientOfRegularPath F.ambientConnector₂.symm u
  chart₅ : ∀ u : I, M.localPoint (eta₅ u) = ambientOfRegularPath (bandArc₅ F) u
  chart₆ : ∀ u : I, M.localPoint (eta₆ u) =
    ambientOfRegularPath F.ambientConnector₃ u
  chart₇ : ∀ u : I, M.localPoint (eta₇ u) = ambientOfRegularPath (bandArc₇ F) u
  chart₈ : ∀ u : I, M.localPoint (eta₈ u) =
    ambientOfRegularPath F.ambientConnector₀.symm u

namespace OctagonPlacement

variable {T : M.EmbeddedShrink} {r : ℝ}

/-- The eight junction identities.  Consecutive arcs meet at a single ambient
point, and both readings of it have norm below the injectivity radius. -/
theorem join₁₂ (P : OctagonPlacement T F r) (hr : r < T.radius) :
    P.eta₁ 1 = P.eta₂ 0 :=
  chartParam_eq_of_localPoint_eq T hr (P.norm₁ 1) (P.norm₂ 0)
    ((P.chart₁ 1).trans
      ((ambientOfRegularPath_junction (bandArc₁ F) F.ambientConnector₁).trans
        (P.chart₂ 0).symm))

theorem join₂₃ (P : OctagonPlacement T F r) (hr : r < T.radius) :
    P.eta₂ 1 = P.eta₃ 0 :=
  chartParam_eq_of_localPoint_eq T hr (P.norm₂ 1) (P.norm₃ 0)
    ((P.chart₂ 1).trans
      ((ambientOfRegularPath_junction F.ambientConnector₁ (bandArc₃ F)).trans
        (P.chart₃ 0).symm))

theorem join₃₄ (P : OctagonPlacement T F r) (hr : r < T.radius) :
    P.eta₃ 1 = P.eta₄ 0 :=
  chartParam_eq_of_localPoint_eq T hr (P.norm₃ 1) (P.norm₄ 0)
    ((P.chart₃ 1).trans
      ((ambientOfRegularPath_junction (bandArc₃ F)
        F.ambientConnector₂.symm).trans (P.chart₄ 0).symm))

theorem join₄₅ (P : OctagonPlacement T F r) (hr : r < T.radius) :
    P.eta₄ 1 = P.eta₅ 0 :=
  chartParam_eq_of_localPoint_eq T hr (P.norm₄ 1) (P.norm₅ 0)
    ((P.chart₄ 1).trans
      ((ambientOfRegularPath_junction F.ambientConnector₂.symm
        (bandArc₅ F)).trans (P.chart₅ 0).symm))

theorem join₅₆ (P : OctagonPlacement T F r) (hr : r < T.radius) :
    P.eta₅ 1 = P.eta₆ 0 :=
  chartParam_eq_of_localPoint_eq T hr (P.norm₅ 1) (P.norm₆ 0)
    ((P.chart₅ 1).trans
      ((ambientOfRegularPath_junction (bandArc₅ F)
        F.ambientConnector₃).trans (P.chart₆ 0).symm))

theorem join₆₇ (P : OctagonPlacement T F r) (hr : r < T.radius) :
    P.eta₆ 1 = P.eta₇ 0 :=
  chartParam_eq_of_localPoint_eq T hr (P.norm₆ 1) (P.norm₇ 0)
    ((P.chart₆ 1).trans
      ((ambientOfRegularPath_junction F.ambientConnector₃
        (bandArc₇ F)).trans (P.chart₇ 0).symm))

theorem join₇₈ (P : OctagonPlacement T F r) (hr : r < T.radius) :
    P.eta₇ 1 = P.eta₈ 0 :=
  chartParam_eq_of_localPoint_eq T hr (P.norm₇ 1) (P.norm₈ 0)
    ((P.chart₇ 1).trans
      ((ambientOfRegularPath_junction (bandArc₇ F)
        F.ambientConnector₀.symm).trans (P.chart₈ 0).symm))

theorem join₈₁ (P : OctagonPlacement T F r) (hr : r < T.radius) :
    P.eta₈ 1 = P.eta₁ 0 :=
  chartParam_eq_of_localPoint_eq T hr (P.norm₈ 1) (P.norm₁ 0)
    ((P.chart₈ 1).trans
      ((ambientOfRegularPath_junction F.ambientConnector₀.symm
        (bandArc₁ F)).trans (P.chart₁ 0).symm))

end OctagonPlacement

/-! ## The counterclockwise circuit -/

/-- **The band circuit winds once, from eight sign conditions.**

The sign pattern is the counterclockwise one: the first before arc is in the
upper half-plane, the first connector in the second quadrant, the first after
arc in the left half-plane, the second connector in the third quadrant, and so
on once around. -/
def fullChartWindingLoop_of_octagonPlacement (T : M.EmbeddedShrink) {r : ℝ}
    (hr : r < T.radius) (P : OctagonPlacement T F r)
    (s₁ : ∀ u : I, 0 < P.eta₁ u 1)
    (s₂ : ∀ u : I, P.eta₂ u 0 < 0) (s₂' : ∀ u : I, 0 < P.eta₂ u 1)
    (s₃ : ∀ u : I, P.eta₃ u 0 < 0)
    (s₄ : ∀ u : I, P.eta₄ u 0 < 0) (s₄' : ∀ u : I, P.eta₄ u 1 < 0)
    (s₅ : ∀ u : I, P.eta₅ u 1 < 0)
    (s₆ : ∀ u : I, 0 < P.eta₆ u 0) (s₆' : ∀ u : I, P.eta₆ u 1 < 0)
    (s₇ : ∀ u : I, 0 < P.eta₇ u 0)
    (s₈ : ∀ u : I, 0 < P.eta₈ u 0) (s₈' : ∀ u : I, 0 < P.eta₈ u 1) :
    FullChartWindingLoop M F.ambientBandCurve := by
  classical
  have hlt : ∀ {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ ≤ r → ‖v‖ < M.radius :=
    fun hv => (hv.trans_lt hr).trans_le T.radius_le
  set A₁ := ArcPolar.ofNorth (M := M) (bandArc₁ F) P.eta₁ s₁
    (fun u => hlt (P.norm₁ u)) P.chart₁ with hA₁
  set A₂ := ArcPolar.ofNorth (M := M) F.ambientConnector₁ P.eta₂ s₂'
    (fun u => hlt (P.norm₂ u)) P.chart₂ with hA₂
  set A₃ := ArcPolar.ofWest (M := M) (bandArc₃ F) P.eta₃ s₃
    (fun u => hlt (P.norm₃ u)) P.chart₃ with hA₃
  set A₄ := ArcPolar.ofWest (M := M) F.ambientConnector₂.symm P.eta₄ s₄
    (fun u => hlt (P.norm₄ u)) P.chart₄ with hA₄
  set A₅ := ArcPolar.ofSouth (M := M) (bandArc₅ F) P.eta₅ s₅
    (fun u => hlt (P.norm₅ u)) P.chart₅ with hA₅
  set A₆ := ArcPolar.ofSouth (M := M) F.ambientConnector₃ P.eta₆ s₆'
    (fun u => hlt (P.norm₆ u)) P.chart₆ with hA₆
  set A₇ := ArcPolar.ofEastTurn (M := M) (bandArc₇ F) P.eta₇ s₇
    (fun u => hlt (P.norm₇ u)) P.chart₇ with hA₇
  set A₈ := ArcPolar.ofEastTurn (M := M) F.ambientConnector₀.symm P.eta₈ s₈
    (fun u => hlt (P.norm₈ u)) P.chart₈ with hA₈
  have j12 := P.join₁₂ hr
  have j23 := P.join₂₃ hr
  have j34 := P.join₃₄ hr
  have j45 := P.join₄₅ hr
  have j56 := P.join₅₆ hr
  have j67 := P.join₆₇ hr
  have j78 := P.join₇₈ hr
  have j81 := P.join₈₁ hr
  refine fullChartWindingLoop_ofArcPolars A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
  · show (‖P.eta₁ 1‖, qangN (P.eta₁ 1)) = (‖P.eta₂ 0‖, qangN (P.eta₂ 0))
    rw [j12]
  · show (‖P.eta₂ 1‖, qangN (P.eta₂ 1)) = (‖P.eta₃ 0‖, qangW (P.eta₃ 0))
    rw [← j23]
    congr 1
    exact qangN_eq_qangW (s₂ 1) (s₂' 1)
  · show (‖P.eta₃ 1‖, qangW (P.eta₃ 1)) = (‖P.eta₄ 0‖, qangW (P.eta₄ 0))
    rw [j34]
  · show (‖P.eta₄ 1‖, qangW (P.eta₄ 1)) = (‖P.eta₅ 0‖, qangS (P.eta₅ 0))
    rw [← j45]
    congr 1
    exact qangW_eq_qangS (s₄ 1) (s₄' 1)
  · show (‖P.eta₅ 1‖, qangS (P.eta₅ 1)) = (‖P.eta₆ 0‖, qangS (P.eta₆ 0))
    rw [j56]
  · show (‖P.eta₆ 1‖, qangS (P.eta₆ 1)) =
      (‖P.eta₇ 0‖, qangE (P.eta₇ 0) + 2 * Real.pi)
    rw [← j67]
    congr 1
    exact qangS_eq_qangE_add_two_pi (s₆ 1) (s₆' 1)
  · show (‖P.eta₇ 1‖, qangE (P.eta₇ 1) + 2 * Real.pi) =
      (‖P.eta₈ 0‖, qangE (P.eta₈ 0) + 2 * Real.pi)
    rw [j78]
  · show ‖P.eta₈ 1‖ = ‖P.eta₁ 0‖
    rw [j81]
  · show qangE (P.eta₈ 1) + 2 * Real.pi = qangN (P.eta₁ 0) + 2 * Real.pi
    rw [← j81, qangE_eq_qangN (s₈ 1) (s₈' 1)]

/-! ## The clockwise circuit -/

/-- The concatenated polar path of eight arcs, along the same binary tree as
`SaddleFlowBandMarking.ambientBandLoop`. -/
def octagonPolarPath
    {A₁ : ArcPolar M (bandArc₁ F)} {A₂ : ArcPolar M F.ambientConnector₁}
    {A₃ : ArcPolar M (bandArc₃ F)} {A₄ : ArcPolar M F.ambientConnector₂.symm}
    {A₅ : ArcPolar M (bandArc₅ F)} {A₆ : ArcPolar M F.ambientConnector₃}
    {A₇ : ArcPolar M (bandArc₇ F)} {A₈ : ArcPolar M F.ambientConnector₀.symm}
    (h12 : A₁.finish = A₂.start) (h23 : A₂.finish = A₃.start)
    (h34 : A₃.finish = A₄.start) (h45 : A₄.finish = A₅.start)
    (h56 : A₅.finish = A₆.start) (h67 : A₆.finish = A₇.start)
    (h78 : A₇.finish = A₈.start) : Path A₁.start A₈.finish :=
  ((A₁.path.trans (A₂.path.cast h12 rfl)).trans
      ((A₃.path.cast h23 rfl).trans (A₄.path.cast h34 rfl))).trans
    (((A₅.path.cast h45 rfl).trans (A₆.path.cast h56 rfl)).trans
      ((A₇.path.cast h67 rfl).trans (A₈.path.cast h78 rfl)))

theorem chartReads_octagonPolarPath
    {A₁ : ArcPolar M (bandArc₁ F)} {A₂ : ArcPolar M F.ambientConnector₁}
    {A₃ : ArcPolar M (bandArc₃ F)} {A₄ : ArcPolar M F.ambientConnector₂.symm}
    {A₅ : ArcPolar M (bandArc₅ F)} {A₆ : ArcPolar M F.ambientConnector₃}
    {A₇ : ArcPolar M (bandArc₇ F)} {A₈ : ArcPolar M F.ambientConnector₀.symm}
    (h12 : A₁.finish = A₂.start) (h23 : A₂.finish = A₃.start)
    (h34 : A₃.finish = A₄.start) (h45 : A₄.finish = A₅.start)
    (h56 : A₅.finish = A₆.start) (h67 : A₆.finish = A₇.start)
    (h78 : A₇.finish = A₈.start) :
    ChartReads M F.ambientBandLoop
      (octagonPolarPath h12 h23 h34 h45 h56 h67 h78) :=
  ((A₁.reads.trans (ChartReads.castRight A₂.reads h12 rfl)).trans
      ((ChartReads.castRight A₃.reads h23 rfl).trans
        (ChartReads.castRight A₄.reads h34 rfl))).trans
    (((ChartReads.castRight A₅.reads h45 rfl).trans
        (ChartReads.castRight A₆.reads h56 rfl)).trans
      ((ChartReads.castRight A₇.reads h67 rfl).trans
        (ChartReads.castRight A₈.reads h78 rfl)))

/-- **A backwards circuit gives a winding loop on the reversed curve.** -/
def fullChartWindingLoop_rev_of_chartReads {p q : ℝ × ℝ} (w : Path p q)
    (hw : ChartReads M F.ambientBandLoop w) (hrad : q.1 = p.1)
    (hturn : q.2 = p.2 - 2 * Real.pi) :
    FullChartWindingLoop M (revCM F.ambientBandCurve) := by
  have hcont : Continuous fun u : I => w (unitInterval.symm u) :=
    w.continuous.comp unitInterval.continuous_symm
  refine FullChartWindingLoop.ofPolar (M := M) (z := revCM F.ambientBandCurve)
    ⟨fun u => (w (unitInterval.symm u)).1, continuous_fst.comp hcont⟩
    ⟨fun u => (w (unitInterval.symm u)).2, continuous_snd.comp hcont⟩
    (fun u => (hw _).1.1) (fun u => (hw _).1.2) (fun u => (hw _).2) ?_ ?_
  · show (w (unitInterval.symm 0)).1 = (w (unitInterval.symm 1)).1
    rw [unitInterval.symm_zero, unitInterval.symm_one, w.source, w.target, hrad]
  · show (w (unitInterval.symm 1)).2 =
      (w (unitInterval.symm 0)).2 + 2 * Real.pi
    rw [unitInterval.symm_zero, unitInterval.symm_one, w.source, w.target,
      hturn]
    ring

/-- **The band circuit run backwards winds once, from eight sign conditions.**

The mirror image of `fullChartWindingLoop_of_octagonPlacement`: the sign pattern
is the clockwise one, and the winding loop is produced on the *reversed* band
boundary, which is what the orientation-free residual asks for. -/
def fullChartWindingLoop_rev_of_octagonPlacement (T : M.EmbeddedShrink) {r : ℝ}
    (hr : r < T.radius) (P : OctagonPlacement T F r)
    (s₁ : ∀ u : I, 0 < P.eta₁ u 1)
    (s₂ : ∀ u : I, 0 < P.eta₂ u 0) (s₂' : ∀ u : I, 0 < P.eta₂ u 1)
    (s₃ : ∀ u : I, 0 < P.eta₃ u 0)
    (s₄ : ∀ u : I, 0 < P.eta₄ u 0) (s₄' : ∀ u : I, P.eta₄ u 1 < 0)
    (s₅ : ∀ u : I, P.eta₅ u 1 < 0)
    (s₆ : ∀ u : I, P.eta₆ u 0 < 0) (s₆' : ∀ u : I, P.eta₆ u 1 < 0)
    (s₇ : ∀ u : I, P.eta₇ u 0 < 0)
    (s₈ : ∀ u : I, P.eta₈ u 0 < 0) (s₈' : ∀ u : I, 0 < P.eta₈ u 1) :
    FullChartWindingLoop M (revCM F.ambientBandCurve) := by
  classical
  have hlt : ∀ {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ ≤ r → ‖v‖ < M.radius :=
    fun hv => (hv.trans_lt hr).trans_le T.radius_le
  set A₁ := ArcPolar.ofNorth (M := M) (bandArc₁ F) P.eta₁ s₁
    (fun u => hlt (P.norm₁ u)) P.chart₁ with hA₁
  set A₂ := ArcPolar.ofNorth (M := M) F.ambientConnector₁ P.eta₂ s₂'
    (fun u => hlt (P.norm₂ u)) P.chart₂ with hA₂
  set A₃ := ArcPolar.ofEast (M := M) (bandArc₃ F) P.eta₃ s₃
    (fun u => hlt (P.norm₃ u)) P.chart₃ with hA₃
  set A₄ := ArcPolar.ofEast (M := M) F.ambientConnector₂.symm P.eta₄ s₄
    (fun u => hlt (P.norm₄ u)) P.chart₄ with hA₄
  set A₅ := (ArcPolar.ofSouth (M := M) (bandArc₅ F) P.eta₅ s₅
    (fun u => hlt (P.norm₅ u)) P.chart₅).subTwoPi with hA₅
  set A₆ := (ArcPolar.ofSouth (M := M) F.ambientConnector₃ P.eta₆ s₆'
    (fun u => hlt (P.norm₆ u)) P.chart₆).subTwoPi with hA₆
  set A₇ := (ArcPolar.ofWest (M := M) (bandArc₇ F) P.eta₇ s₇
    (fun u => hlt (P.norm₇ u)) P.chart₇).subTwoPi with hA₇
  set A₈ := (ArcPolar.ofWest (M := M) F.ambientConnector₀.symm P.eta₈ s₈
    (fun u => hlt (P.norm₈ u)) P.chart₈).subTwoPi with hA₈
  have j12 := P.join₁₂ hr
  have j23 := P.join₂₃ hr
  have j34 := P.join₃₄ hr
  have j45 := P.join₄₅ hr
  have j56 := P.join₅₆ hr
  have j67 := P.join₆₇ hr
  have j78 := P.join₇₈ hr
  have j81 := P.join₈₁ hr
  have h12 : A₁.finish = A₂.start := by
    show (‖P.eta₁ 1‖, qangN (P.eta₁ 1)) = (‖P.eta₂ 0‖, qangN (P.eta₂ 0))
    rw [j12]
  have h23 : A₂.finish = A₃.start := by
    show (‖P.eta₂ 1‖, qangN (P.eta₂ 1)) = (‖P.eta₃ 0‖, qangE (P.eta₃ 0))
    rw [← j23]
    congr 1
    exact (qangE_eq_qangN (s₂ 1) (s₂' 1)).symm
  have h34 : A₃.finish = A₄.start := by
    show (‖P.eta₃ 1‖, qangE (P.eta₃ 1)) = (‖P.eta₄ 0‖, qangE (P.eta₄ 0))
    rw [j34]
  have h45 : A₄.finish = A₅.start := by
    show (‖P.eta₄ 1‖, qangE (P.eta₄ 1)) =
      (‖P.eta₅ 0‖, qangS (P.eta₅ 0) - 2 * Real.pi)
    rw [← j45]
    congr 1
    rw [qangS_eq_qangE_add_two_pi (s₄ 1) (s₄' 1)]
    ring
  have h56 : A₅.finish = A₆.start := by
    show (‖P.eta₅ 1‖, qangS (P.eta₅ 1) - 2 * Real.pi) =
      (‖P.eta₆ 0‖, qangS (P.eta₆ 0) - 2 * Real.pi)
    rw [j56]
  have h67 : A₆.finish = A₇.start := by
    show (‖P.eta₆ 1‖, qangS (P.eta₆ 1) - 2 * Real.pi) =
      (‖P.eta₇ 0‖, qangW (P.eta₇ 0) - 2 * Real.pi)
    rw [← j67]
    congr 1
    rw [qangW_eq_qangS (s₆ 1) (s₆' 1)]
  have h78 : A₇.finish = A₈.start := by
    show (‖P.eta₇ 1‖, qangW (P.eta₇ 1) - 2 * Real.pi) =
      (‖P.eta₈ 0‖, qangW (P.eta₈ 0) - 2 * Real.pi)
    rw [j78]
  refine fullChartWindingLoop_rev_of_chartReads
    (octagonPolarPath h12 h23 h34 h45 h56 h67 h78)
    (chartReads_octagonPolarPath h12 h23 h34 h45 h56 h67 h78) ?_ ?_
  · show ‖P.eta₈ 1‖ = ‖P.eta₁ 0‖
    rw [j81]
  · show qangW (P.eta₈ 1) - 2 * Real.pi = qangN (P.eta₁ 0) - 2 * Real.pi
    rw [← j81, ← qangN_eq_qangW (s₈ 1) (s₈' 1)]

/-! ## The three remaining sign patterns -/

/-- **Counterclockwise circuit starting in the lower half-plane.**  The
`π`-rotation of `fullChartWindingLoop_of_octagonPlacement`: this is the pattern
compatible with a *merge*-side band, whose two after arcs keep the sign of their
first coordinate. -/
def fullChartWindingLoop_of_octagonPlacement_south (T : M.EmbeddedShrink)
    {r : ℝ} (hr : r < T.radius) (P : OctagonPlacement T F r)
    (s₁ : ∀ u : I, P.eta₁ u 1 < 0)
    (s₂ : ∀ u : I, 0 < P.eta₂ u 0) (s₂' : ∀ u : I, P.eta₂ u 1 < 0)
    (s₃ : ∀ u : I, 0 < P.eta₃ u 0)
    (s₄ : ∀ u : I, 0 < P.eta₄ u 0) (s₄' : ∀ u : I, 0 < P.eta₄ u 1)
    (s₅ : ∀ u : I, 0 < P.eta₅ u 1)
    (s₆ : ∀ u : I, P.eta₆ u 0 < 0) (s₆' : ∀ u : I, 0 < P.eta₆ u 1)
    (s₇ : ∀ u : I, P.eta₇ u 0 < 0)
    (s₈ : ∀ u : I, P.eta₈ u 0 < 0) (s₈' : ∀ u : I, P.eta₈ u 1 < 0) :
    FullChartWindingLoop M F.ambientBandCurve := by
  classical
  have hlt : ∀ {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ ≤ r → ‖v‖ < M.radius :=
    fun hv => (hv.trans_lt hr).trans_le T.radius_le
  set A₁ := ArcPolar.ofSouth (M := M) (bandArc₁ F) P.eta₁ s₁
    (fun u => hlt (P.norm₁ u)) P.chart₁ with hA₁
  set A₂ := ArcPolar.ofSouth (M := M) F.ambientConnector₁ P.eta₂ s₂'
    (fun u => hlt (P.norm₂ u)) P.chart₂ with hA₂
  set A₃ := ArcPolar.ofEastTurn (M := M) (bandArc₃ F) P.eta₃ s₃
    (fun u => hlt (P.norm₃ u)) P.chart₃ with hA₃
  set A₄ := ArcPolar.ofEastTurn (M := M) F.ambientConnector₂.symm P.eta₄ s₄
    (fun u => hlt (P.norm₄ u)) P.chart₄ with hA₄
  set A₅ := (ArcPolar.ofNorth (M := M) (bandArc₅ F) P.eta₅ s₅
    (fun u => hlt (P.norm₅ u)) P.chart₅).addTwoPi with hA₅
  set A₆ := (ArcPolar.ofNorth (M := M) F.ambientConnector₃ P.eta₆ s₆'
    (fun u => hlt (P.norm₆ u)) P.chart₆).addTwoPi with hA₆
  set A₇ := (ArcPolar.ofWest (M := M) (bandArc₇ F) P.eta₇ s₇
    (fun u => hlt (P.norm₇ u)) P.chart₇).addTwoPi with hA₇
  set A₈ := (ArcPolar.ofWest (M := M) F.ambientConnector₀.symm P.eta₈ s₈
    (fun u => hlt (P.norm₈ u)) P.chart₈).addTwoPi with hA₈
  have j12 := P.join₁₂ hr
  have j23 := P.join₂₃ hr
  have j34 := P.join₃₄ hr
  have j45 := P.join₄₅ hr
  have j56 := P.join₅₆ hr
  have j67 := P.join₆₇ hr
  have j78 := P.join₇₈ hr
  have j81 := P.join₈₁ hr
  refine fullChartWindingLoop_ofArcPolars A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
  · show (‖P.eta₁ 1‖, qangS (P.eta₁ 1)) = (‖P.eta₂ 0‖, qangS (P.eta₂ 0))
    rw [j12]
  · show (‖P.eta₂ 1‖, qangS (P.eta₂ 1)) =
      (‖P.eta₃ 0‖, qangE (P.eta₃ 0) + 2 * Real.pi)
    rw [← j23]
    congr 1
    exact qangS_eq_qangE_add_two_pi (s₂ 1) (s₂' 1)
  · show (‖P.eta₃ 1‖, qangE (P.eta₃ 1) + 2 * Real.pi) =
      (‖P.eta₄ 0‖, qangE (P.eta₄ 0) + 2 * Real.pi)
    rw [j34]
  · show (‖P.eta₄ 1‖, qangE (P.eta₄ 1) + 2 * Real.pi) =
      (‖P.eta₅ 0‖, qangN (P.eta₅ 0) + 2 * Real.pi)
    rw [← j45]
    congr 1
    rw [qangE_eq_qangN (s₄ 1) (s₄' 1)]
  · show (‖P.eta₅ 1‖, qangN (P.eta₅ 1) + 2 * Real.pi) =
      (‖P.eta₆ 0‖, qangN (P.eta₆ 0) + 2 * Real.pi)
    rw [j56]
  · show (‖P.eta₆ 1‖, qangN (P.eta₆ 1) + 2 * Real.pi) =
      (‖P.eta₇ 0‖, qangW (P.eta₇ 0) + 2 * Real.pi)
    rw [← j67]
    congr 1
    rw [qangN_eq_qangW (s₆ 1) (s₆' 1)]
  · show (‖P.eta₇ 1‖, qangW (P.eta₇ 1) + 2 * Real.pi) =
      (‖P.eta₈ 0‖, qangW (P.eta₈ 0) + 2 * Real.pi)
    rw [j78]
  · show ‖P.eta₈ 1‖ = ‖P.eta₁ 0‖
    rw [j81]
  · show qangW (P.eta₈ 1) + 2 * Real.pi = qangS (P.eta₁ 0) + 2 * Real.pi
    rw [← j81, qangW_eq_qangS (s₈ 1) (s₈' 1)]

/-- **Counterclockwise circuit starting in the right half-plane.**  This is the
pattern compatible with a *split*-side band, whose two after arcs keep the sign
of their second coordinate. -/
def fullChartWindingLoop_of_octagonPlacement_east (T : M.EmbeddedShrink)
    {r : ℝ} (hr : r < T.radius) (P : OctagonPlacement T F r)
    (s₁ : ∀ u : I, 0 < P.eta₁ u 0)
    (s₂ : ∀ u : I, 0 < P.eta₂ u 0) (s₂' : ∀ u : I, 0 < P.eta₂ u 1)
    (s₃ : ∀ u : I, 0 < P.eta₃ u 1)
    (s₄ : ∀ u : I, P.eta₄ u 0 < 0) (s₄' : ∀ u : I, 0 < P.eta₄ u 1)
    (s₅ : ∀ u : I, P.eta₅ u 0 < 0)
    (s₆ : ∀ u : I, P.eta₆ u 0 < 0) (s₆' : ∀ u : I, P.eta₆ u 1 < 0)
    (s₇ : ∀ u : I, P.eta₇ u 1 < 0)
    (s₈ : ∀ u : I, 0 < P.eta₈ u 0) (s₈' : ∀ u : I, P.eta₈ u 1 < 0) :
    FullChartWindingLoop M F.ambientBandCurve := by
  classical
  have hlt : ∀ {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ ≤ r → ‖v‖ < M.radius :=
    fun hv => (hv.trans_lt hr).trans_le T.radius_le
  set A₁ := ArcPolar.ofEast (M := M) (bandArc₁ F) P.eta₁ s₁
    (fun u => hlt (P.norm₁ u)) P.chart₁ with hA₁
  set A₂ := ArcPolar.ofEast (M := M) F.ambientConnector₁ P.eta₂ s₂
    (fun u => hlt (P.norm₂ u)) P.chart₂ with hA₂
  set A₃ := ArcPolar.ofNorth (M := M) (bandArc₃ F) P.eta₃ s₃
    (fun u => hlt (P.norm₃ u)) P.chart₃ with hA₃
  set A₄ := ArcPolar.ofNorth (M := M) F.ambientConnector₂.symm P.eta₄ s₄'
    (fun u => hlt (P.norm₄ u)) P.chart₄ with hA₄
  set A₅ := ArcPolar.ofWest (M := M) (bandArc₅ F) P.eta₅ s₅
    (fun u => hlt (P.norm₅ u)) P.chart₅ with hA₅
  set A₆ := ArcPolar.ofWest (M := M) F.ambientConnector₃ P.eta₆ s₆
    (fun u => hlt (P.norm₆ u)) P.chart₆ with hA₆
  set A₇ := ArcPolar.ofSouth (M := M) (bandArc₇ F) P.eta₇ s₇
    (fun u => hlt (P.norm₇ u)) P.chart₇ with hA₇
  set A₈ := ArcPolar.ofSouth (M := M) F.ambientConnector₀.symm P.eta₈ s₈'
    (fun u => hlt (P.norm₈ u)) P.chart₈ with hA₈
  have j12 := P.join₁₂ hr
  have j23 := P.join₂₃ hr
  have j34 := P.join₃₄ hr
  have j45 := P.join₄₅ hr
  have j56 := P.join₅₆ hr
  have j67 := P.join₆₇ hr
  have j78 := P.join₇₈ hr
  have j81 := P.join₈₁ hr
  refine fullChartWindingLoop_ofArcPolars A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
  · show (‖P.eta₁ 1‖, qangE (P.eta₁ 1)) = (‖P.eta₂ 0‖, qangE (P.eta₂ 0))
    rw [j12]
  · show (‖P.eta₂ 1‖, qangE (P.eta₂ 1)) = (‖P.eta₃ 0‖, qangN (P.eta₃ 0))
    rw [← j23]
    congr 1
    exact qangE_eq_qangN (s₂ 1) (s₂' 1)
  · show (‖P.eta₃ 1‖, qangN (P.eta₃ 1)) = (‖P.eta₄ 0‖, qangN (P.eta₄ 0))
    rw [j34]
  · show (‖P.eta₄ 1‖, qangN (P.eta₄ 1)) = (‖P.eta₅ 0‖, qangW (P.eta₅ 0))
    rw [← j45]
    congr 1
    exact qangN_eq_qangW (s₄ 1) (s₄' 1)
  · show (‖P.eta₅ 1‖, qangW (P.eta₅ 1)) = (‖P.eta₆ 0‖, qangW (P.eta₆ 0))
    rw [j56]
  · show (‖P.eta₆ 1‖, qangW (P.eta₆ 1)) = (‖P.eta₇ 0‖, qangS (P.eta₇ 0))
    rw [← j67]
    congr 1
    exact qangW_eq_qangS (s₆ 1) (s₆' 1)
  · show (‖P.eta₇ 1‖, qangS (P.eta₇ 1)) = (‖P.eta₈ 0‖, qangS (P.eta₈ 0))
    rw [j78]
  · show ‖P.eta₈ 1‖ = ‖P.eta₁ 0‖
    rw [j81]
  · show qangS (P.eta₈ 1) = qangE (P.eta₁ 0) + 2 * Real.pi
    rw [← j81]
    exact qangS_eq_qangE_add_two_pi (s₈ 1) (s₈' 1)

/-- **Clockwise circuit starting in the left half-plane**, producing a winding
loop on the reversed band boundary.  The mirror of
`fullChartWindingLoop_of_octagonPlacement_east`. -/
def fullChartWindingLoop_rev_of_octagonPlacement_west (T : M.EmbeddedShrink)
    {r : ℝ} (hr : r < T.radius) (P : OctagonPlacement T F r)
    (s₁ : ∀ u : I, P.eta₁ u 0 < 0)
    (s₂ : ∀ u : I, P.eta₂ u 0 < 0) (s₂' : ∀ u : I, 0 < P.eta₂ u 1)
    (s₃ : ∀ u : I, 0 < P.eta₃ u 1)
    (s₄ : ∀ u : I, 0 < P.eta₄ u 0) (s₄' : ∀ u : I, 0 < P.eta₄ u 1)
    (s₅ : ∀ u : I, 0 < P.eta₅ u 0)
    (s₆ : ∀ u : I, 0 < P.eta₆ u 0) (s₆' : ∀ u : I, P.eta₆ u 1 < 0)
    (s₇ : ∀ u : I, P.eta₇ u 1 < 0)
    (s₈ : ∀ u : I, P.eta₈ u 0 < 0) (s₈' : ∀ u : I, P.eta₈ u 1 < 0) :
    FullChartWindingLoop M (revCM F.ambientBandCurve) := by
  classical
  have hlt : ∀ {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ ≤ r → ‖v‖ < M.radius :=
    fun hv => (hv.trans_lt hr).trans_le T.radius_le
  set A₁ := ArcPolar.ofWest (M := M) (bandArc₁ F) P.eta₁ s₁
    (fun u => hlt (P.norm₁ u)) P.chart₁ with hA₁
  set A₂ := ArcPolar.ofWest (M := M) F.ambientConnector₁ P.eta₂ s₂
    (fun u => hlt (P.norm₂ u)) P.chart₂ with hA₂
  set A₃ := ArcPolar.ofNorth (M := M) (bandArc₃ F) P.eta₃ s₃
    (fun u => hlt (P.norm₃ u)) P.chart₃ with hA₃
  set A₄ := ArcPolar.ofNorth (M := M) F.ambientConnector₂.symm P.eta₄ s₄'
    (fun u => hlt (P.norm₄ u)) P.chart₄ with hA₄
  set A₅ := ArcPolar.ofEast (M := M) (bandArc₅ F) P.eta₅ s₅
    (fun u => hlt (P.norm₅ u)) P.chart₅ with hA₅
  set A₆ := ArcPolar.ofEast (M := M) F.ambientConnector₃ P.eta₆ s₆
    (fun u => hlt (P.norm₆ u)) P.chart₆ with hA₆
  set A₇ := (ArcPolar.ofSouth (M := M) (bandArc₇ F) P.eta₇ s₇
    (fun u => hlt (P.norm₇ u)) P.chart₇).subTwoPi with hA₇
  set A₈ := (ArcPolar.ofSouth (M := M) F.ambientConnector₀.symm P.eta₈ s₈'
    (fun u => hlt (P.norm₈ u)) P.chart₈).subTwoPi with hA₈
  have j12 := P.join₁₂ hr
  have j23 := P.join₂₃ hr
  have j34 := P.join₃₄ hr
  have j45 := P.join₄₅ hr
  have j56 := P.join₅₆ hr
  have j67 := P.join₆₇ hr
  have j78 := P.join₇₈ hr
  have j81 := P.join₈₁ hr
  have h12 : A₁.finish = A₂.start := by
    show (‖P.eta₁ 1‖, qangW (P.eta₁ 1)) = (‖P.eta₂ 0‖, qangW (P.eta₂ 0))
    rw [j12]
  have h23 : A₂.finish = A₃.start := by
    show (‖P.eta₂ 1‖, qangW (P.eta₂ 1)) = (‖P.eta₃ 0‖, qangN (P.eta₃ 0))
    rw [← j23]
    congr 1
    exact (qangN_eq_qangW (s₂ 1) (s₂' 1)).symm
  have h34 : A₃.finish = A₄.start := by
    show (‖P.eta₃ 1‖, qangN (P.eta₃ 1)) = (‖P.eta₄ 0‖, qangN (P.eta₄ 0))
    rw [j34]
  have h45 : A₄.finish = A₅.start := by
    show (‖P.eta₄ 1‖, qangN (P.eta₄ 1)) = (‖P.eta₅ 0‖, qangE (P.eta₅ 0))
    rw [← j45]
    congr 1
    exact (qangE_eq_qangN (s₄ 1) (s₄' 1)).symm
  have h56 : A₅.finish = A₆.start := by
    show (‖P.eta₅ 1‖, qangE (P.eta₅ 1)) = (‖P.eta₆ 0‖, qangE (P.eta₆ 0))
    rw [j56]
  have h67 : A₆.finish = A₇.start := by
    show (‖P.eta₆ 1‖, qangE (P.eta₆ 1)) =
      (‖P.eta₇ 0‖, qangS (P.eta₇ 0) - 2 * Real.pi)
    rw [← j67]
    congr 1
    rw [qangS_eq_qangE_add_two_pi (s₆ 1) (s₆' 1)]
    ring
  have h78 : A₇.finish = A₈.start := by
    show (‖P.eta₇ 1‖, qangS (P.eta₇ 1) - 2 * Real.pi) =
      (‖P.eta₈ 0‖, qangS (P.eta₈ 0) - 2 * Real.pi)
    rw [j78]
  refine fullChartWindingLoop_rev_of_chartReads
    (octagonPolarPath h12 h23 h34 h45 h56 h67 h78)
    (chartReads_octagonPolarPath h12 h23 h34 h45 h56 h67 h78) ?_ ?_
  · show ‖P.eta₈ 1‖ = ‖P.eta₁ 0‖
    rw [j81]
  · show qangS (P.eta₈ 1) - 2 * Real.pi = qangW (P.eta₁ 0) - 2 * Real.pi
    rw [← j81, qangW_eq_qangS (s₈ 1) (s₈' 1)]

end Octagon

end Submission

