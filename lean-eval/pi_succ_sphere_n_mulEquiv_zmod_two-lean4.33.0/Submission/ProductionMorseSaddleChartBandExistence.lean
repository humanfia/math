import Submission.ProductionMorseSaddleChartArcBandSupply

/-!
# The saddle band boundary as an ambient loop

This file removes every frame, angle, winding and `SO` homotopy class from the
remaining saddle residual `ProductionMorseSaddleChartBandCircleInputs`, leaving
one purely *ambient* statement about the spatially regular zero surface.

## The mechanism

`regularZeroFrameMatrix C.G z q` depends on the family `z` only through the
single point `z q`.  Hence the canonical ambient Gram–Schmidt frame is a
continuous map

`LevelCobordismData.regFrame : C(↥C.regularPoints, SOGroup (n + 1))`

on the space of spatially regular ambient points, and *every* frame path
occurring in the saddle band ledger is the image under `regFrame` of an
explicit path of regular ambient points:

* the three orbit frame loops are `regFrame` along the three actual space-time
  orbit loops (`frameMapCM_eq_regFrame`);
* the four connector frame paths are `regFrame` along the four actual
  critical-slab flow lines, because a `SaddleFlowBandMarking` builds its
  transports from `CompactTimeTamedField.frameSquare`, which is by definition
  `regularZeroFrame` of `CompactTimeTamedField.flowSquare`.

Since `Path.trans`, `Path.symm`, `Path.subpath`, `Path.cast` and `loopWrap` are
all defined pointwise, the whole band comparison loop is therefore `regFrame`
along one explicit ambient loop, `SaddleFlowBandMarking.ambientBandCurve`:
the closed circuit made of the chart-interior arc of the first before orbit,
the flow line through the first marked cut, the first band arc of the after
orbit, the flow line back, and the same again on the second side.

`SaddleFlowBandMarking.pathLoopClassZ2_bandComparisonLoop_eq_ambient` records
the resulting identity of `ZMod 2` classes.

## The residual

`ProductionMorseSaddleChartBandAmbientInputs a` is what is left: on the side
the branch topology selects, a geometric flow band marking whose ambient band
boundary loop is *freely homotopic, through spatially regular ambient points,
to the chart circle* `StandardMorseEventAt.EmbeddedShrink.definiteCircleCurve`.

No frame, no `SO(2)` block, no winding and no homotopy class of matrices
occurs in it: it is the statement that the boundary of the saddle band sweeps
the chart circle once inside the regular zero surface.  By
`loopClassZ2_regularZeroFrame_congr` it implies
`ProductionMorseSaddleChartBandCircleInputs a`, and hence — through
`productionMorseSaddleSupplies_of_chartBandCircle'`, which already discharges
the pairing family and the whole chart-circle angle ledger — the complete
production saddle frontier
(`productionMorseSaddleSupplies_of_chartBandAmbient`).

## What the file provides for discharging it

* `SaddleFlowBandMarking.ambientBandCurve` and the `@[simp]` evaluation lemmas
  `ambientAfterLoop_coe`, `ambientBefore₁Loop_coe`, `ambientBefore₂Loop_coe`
  and `ambientConnector₀_coe` … `ambientConnector₃_coe`, which name the four
  orbit arcs and the four flow lines the loop is made of.

* `SaddleFlowBandMarking.ambientBandCurve_mem`: to place the whole band
  boundary inside a set — an event chart, say — it suffices to place the three
  actual space-time orbit loops and the four actual critical-slab flow lines
  through the marked cuts.

* `exists_regularHomotopy_of_chartHomotopy`: a homotopy carried out *in the
  chart*, through the punctured disc of radius `T.radius`, already supplies the
  ambient homotopy, because every noncentral chart point is spatially regular.
  So the residual reduces to plane topology together with the placement of the
  band boundary in the chart.

* `ProductionMorseSaddleChartBandArcAmbientInputs a`, the fully explicit form:
  eight cut parameters on the three canonical intrinsic branch orbit
  parametrizations, two compact-core memberships, the two arc transport
  identities of `SaddleFlowBandMarking.ofChartArcTransport`, and the ambient
  homotopy.  Its capstone is
  `productionMorseSaddleSupplies_of_chartBandArcAmbient`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

variable {n : ℕ}

/-! ## The space of spatially regular ambient points -/

namespace LevelCobordismData

/-- The set of spatially regular ambient points of a level cobordism. -/
def regularPoints (C : LevelCobordismData n) :
    Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  {w | Function.Surjective (spatialDeriv C.G w)}

variable (C : LevelCobordismData n)

/-- The inclusion of the spatially regular ambient points. -/
def regularIncl : C(↥C.regularPoints, EuclideanSpace ℝ (Fin (n + 2))) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- **The ambient frame map.**  The canonical ambient Gram–Schmidt frame,
read as a continuous map on the space of spatially regular ambient points.
Every regular family's `regularZeroFrame` is its composite with the family. -/
def regFrame : C(↥C.regularPoints, SOGroup (n + 1)) :=
  regularZeroFrame C.smooth C.regularIncl (fun w => w.2)

end LevelCobordismData

/-- The regular-zero frame matrix depends on the family only through the value
at the given parameter. -/
theorem regularZeroFrameMatrix_congr_point {P Q : Type*} [TopologicalSpace P]
    [TopologicalSpace Q] (C : LevelCobordismData n)
    (z : C(P, EuclideanSpace ℝ (Fin (n + 2))))
    (z' : C(Q, EuclideanSpace ℝ (Fin (n + 2)))) {p : P} {q : Q}
    (h : z p = z' q) :
    regularZeroFrameMatrix C.G z p = regularZeroFrameMatrix C.G z' q := by
  unfold regularZeroFrameMatrix
  rw [h]

/-- **Every regular frame is the ambient frame map.**  At any parameter where a
spatially regular family passes through a given regular ambient point, its
`regularZeroFrame` is `regFrame` of that point. -/
theorem regularZeroFrame_eq_regFrame {P : Type*} [TopologicalSpace P]
    (C : LevelCobordismData n) (z : C(P, EuclideanSpace ℝ (Fin (n + 2))))
    (hz : ∀ q, Function.Surjective (spatialDeriv C.G (z q))) (p : P)
    (w : ↥C.regularPoints)
    (h : z p = (w : EuclideanSpace ℝ (Fin (n + 2)))) :
    regularZeroFrame C.smooth z hz p = C.regFrame w :=
  Subtype.ext (regularZeroFrameMatrix_congr_point C z C.regularIncl h)

namespace LevelCobordismData

variable (C : LevelCobordismData n)

/-- A fiber point of a regular slice, viewed as a regular ambient point. -/
def sliceRegPt {t : ℝ} (ht : sliceRegular C.G t)
    (x : ↥(SlabTamedField.sliceFLSAt C t ht).fiber) : ↥C.regularPoints :=
  ⟨cobSpaceTime (x : EuclideanSpace ℝ (Fin (n + 1))) t,
    ht _ x.2 (tcoord_spaceTime _ _)⟩

@[simp] theorem sliceRegPt_coe {t : ℝ} (ht : sliceRegular C.G t)
    (x : ↥(SlabTamedField.sliceFLSAt C t ht).fiber) :
    ((C.sliceRegPt ht x : ↥C.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2))) =
      cobSpaceTime (x : EuclideanSpace ℝ (Fin (n + 1))) t := rfl

/-- The continuous version of `sliceRegPt`. -/
def sliceRegCM {t : ℝ} (ht : sliceRegular C.G t) :
    C(↥(SlabTamedField.sliceFLSAt C t ht).fiber, ↥C.regularPoints) where
  toFun := C.sliceRegPt ht
  continuous_toFun := by
    have hcob : Continuous
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) => cobSpaceTime x t) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact (hasFDerivAt_cobSpaceTime t x).continuousAt
    exact Continuous.subtype_mk (hcob.comp continuous_subtype_val) _

@[simp] theorem sliceRegCM_apply {t : ℝ} (ht : sliceRegular C.G t)
    (x : ↥(SlabTamedField.sliceFLSAt C t ht).fiber) :
    C.sliceRegCM ht x = C.sliceRegPt ht x := rfl

end LevelCobordismData

/-- **The slice frame is the ambient frame.**  The Gram–Schmidt frame of a
regular time slice at a fiber point is the ambient frame map at the
corresponding space-time point. -/
theorem frameMapCM_eq_regFrame (C : LevelCobordismData n) {t : ℝ}
    (ht : sliceRegular C.G t)
    (x : ↥(SlabTamedField.sliceFLSAt C t ht).fiber) :
    (SlabTamedField.sliceFLSAt C t ht).frameMapCM x =
      C.regFrame (C.sliceRegPt ht x) :=
  (regularZeroFrame_apply_eq_frameMapCM (C := C) ht
    (z := C.regularIncl) (fun w => w.2) (C.sliceRegPt ht x) x.2 rfl).symm

/-! ## Pointwise agreement of frame paths with ambient regular paths -/

/-- `AmbientFrames C α z` says that the `SO`-path `α` is, pointwise, the
ambient frame along the path `z` of spatially regular ambient points. -/
def AmbientFrames (C : LevelCobordismData n) {x y : SOGroup (n + 1)}
    {x' y' : ↥C.regularPoints} (α : Path x y) (z : Path x' y') : Prop :=
  ∀ u : I, α u = C.regFrame (z u)

namespace AmbientFrames

variable {C : LevelCobordismData n}

theorem trans {x y z : SOGroup (n + 1)} {x' y' z' : ↥C.regularPoints}
    {α : Path x y} {β : Path y z} {a : Path x' y'} {b : Path y' z'}
    (hα : AmbientFrames C α a) (hβ : AmbientFrames C β b) :
    AmbientFrames C (α.trans β) (a.trans b) := by
  intro u
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hα _
  · exact hβ _

theorem symm {x y : SOGroup (n + 1)} {x' y' : ↥C.regularPoints}
    {α : Path x y} {a : Path x' y'} (hα : AmbientFrames C α a) :
    AmbientFrames C α.symm a.symm := fun u => hα _

theorem subpath {x y : SOGroup (n + 1)} {x' y' : ↥C.regularPoints}
    {α : Path x y} {a : Path x' y'} (hα : AmbientFrames C α a) (c₀ c₁ : I) :
    AmbientFrames C (α.subpath c₀ c₁) (a.subpath c₀ c₁) := fun u => hα _

theorem cast {x y x₂ y₂ : SOGroup (n + 1)}
    {x' y' x₂' y₂' : ↥C.regularPoints}
    {α : Path x y} {a : Path x' y'} (hα : AmbientFrames C α a)
    (hx : x₂ = x) (hy : y₂ = y) (hx' : x₂' = x') (hy' : y₂' = y') :
    AmbientFrames C (α.cast hx hy) (a.cast hx' hy') := fun u => hα u

theorem castRight {x y : SOGroup (n + 1)} {x' y' x₂' y₂' : ↥C.regularPoints}
    {α : Path x y} {a : Path x' y'} (hα : AmbientFrames C α a)
    (hx' : x₂' = x') (hy' : y₂' = y') :
    AmbientFrames C α (a.cast hx' hy') := fun u => hα u

theorem loopWrap {g : SOGroup (n + 1)} {w : ↥C.regularPoints}
    {Γ : Path g g} {γ : Path w w} (h : AmbientFrames C Γ γ) (v u : I) :
    AmbientFrames C (Submission.loopWrap Γ v u) (Submission.loopWrap γ v u) :=
  (h.subpath v 1).trans
    ((h.subpath 0 u).cast (Γ.target.trans Γ.source.symm) rfl
      (γ.target.trans γ.source.symm) rfl)

end AmbientFrames

/-! ## A pointwise predicate calculus for paths -/

/-- `PathAll P z` says that every point of the path `z` satisfies `P`. -/
def PathAll {X : Type*} [TopologicalSpace X] (P : X → Prop) {x y : X}
    (z : Path x y) : Prop :=
  ∀ u : I, P (z u)

namespace PathAll

variable {X : Type*} [TopologicalSpace X] {P : X → Prop}

theorem trans {x y z : X} {a : Path x y} {b : Path y z}
    (ha : PathAll P a) (hb : PathAll P b) : PathAll P (a.trans b) := by
  intro u
  rw [Path.trans_apply]
  split_ifs
  · exact ha _
  · exact hb _

theorem symm {x y : X} {a : Path x y} (ha : PathAll P a) :
    PathAll P a.symm := fun u => ha _

theorem subpath {x y : X} {a : Path x y} (ha : PathAll P a) (c₀ c₁ : I) :
    PathAll P (a.subpath c₀ c₁) := fun u => ha _

theorem cast {x y x₂ y₂ : X} {a : Path x y} (ha : PathAll P a)
    (hx : x₂ = x) (hy : y₂ = y) : PathAll P (a.cast hx hy) := fun u => ha u

theorem loopWrap {w : X} {γ : Path w w} (h : PathAll P γ) (v u : I) :
    PathAll P (Submission.loopWrap γ v u) :=
  (h.subpath v 1).trans
    ((h.subpath 0 u).cast (γ.target.trans γ.source.symm) rfl)

end PathAll

/-! ## The ambient band boundary loop of a geometric flow band marking -/

namespace SaddleFlowBandMarking

variable {C : LevelCobordismData n} {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
variable (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)

/-- The actual space-time loop of the after orbit parametrization, as a path of
spatially regular ambient points. -/
def ambientAfterLoop :
    Path (C.sliceRegCM hafter ⟨F.afterParam.p, F.afterParam.hp⟩)
      (C.sliceRegCM hafter ⟨F.afterParam.p, F.afterParam.hp⟩) :=
  F.afterParam.fiberCurve.map (C.sliceRegCM hafter).continuous

/-- The actual space-time loop of the first before orbit parametrization. -/
def ambientBefore₁Loop :
    Path (C.sliceRegCM hbefore ⟨F.before₁Param.p, F.before₁Param.hp⟩)
      (C.sliceRegCM hbefore ⟨F.before₁Param.p, F.before₁Param.hp⟩) :=
  F.before₁Param.fiberCurve.map (C.sliceRegCM hbefore).continuous

/-- The actual space-time loop of the second before orbit parametrization. -/
def ambientBefore₂Loop :
    Path (C.sliceRegCM hbefore ⟨F.before₂Param.p, F.before₂Param.hp⟩)
      (C.sliceRegCM hbefore ⟨F.before₂Param.p, F.before₂Param.hp⟩) :=
  F.before₂Param.fiberCurve.map (C.sliceRegCM hbefore).continuous

theorem ambientFrames_afterLoop :
    AmbientFrames C F.toMarking.afterFrameLoop F.ambientAfterLoop :=
  fun u => frameMapCM_eq_regFrame C hafter (F.afterParam.fiberCurve u)

theorem ambientFrames_before₁Loop :
    AmbientFrames C F.toMarking.before₁FrameLoop F.ambientBefore₁Loop :=
  fun u => frameMapCM_eq_regFrame C hbefore (F.before₁Param.fiberCurve u)

theorem ambientFrames_before₂Loop :
    AmbientFrames C F.toMarking.before₂FrameLoop F.ambientBefore₂Loop :=
  fun u => frameMapCM_eq_regFrame C hbefore (F.before₂Param.fiberCurve u)

/-- The critical-slab flow line through the start of the first exterior arc. -/
def ambientConnector₀ :
    Path (F.ambientBefore₁Loop F.before₁Cut₀) (F.ambientAfterLoop F.afterCut₀) where
  toFun s := ⟨R.flowSquare F.coreArc₁ F.dbefore F.dafter (s, 0),
    R.flowSquare_regular F.coreArc₁ F.coreArc₁_mem F.dbefore_safe F.dafter_safe
      (s, 0)⟩
  continuous_toFun :=
    Continuous.subtype_mk
      ((R.flowSquare F.coreArc₁ F.dbefore F.dafter).continuous.comp
        (continuous_id.prodMk continuous_const)) _
  source' := by
    apply Subtype.ext
    show R.flowSquare F.coreArc₁ F.dbefore F.dafter (0, 0) = _
    rw [R.flowSquare_zero, F.coreArc₁_before 0, Set.Icc.convexComb_zero]
    rfl
  target' := by
    apply Subtype.ext
    show R.flowSquare F.coreArc₁ F.dbefore F.dafter (1, 0) = _
    rw [R.flowSquare_one, F.coreArc₁_after 0, Set.Icc.convexComb_zero]
    rfl

/-- The critical-slab flow line through the end of the first exterior arc. -/
def ambientConnector₁ :
    Path (F.ambientBefore₁Loop F.before₁Cut₁) (F.ambientAfterLoop F.afterCut₁) where
  toFun s := ⟨R.flowSquare F.coreArc₁ F.dbefore F.dafter (s, 1),
    R.flowSquare_regular F.coreArc₁ F.coreArc₁_mem F.dbefore_safe F.dafter_safe
      (s, 1)⟩
  continuous_toFun :=
    Continuous.subtype_mk
      ((R.flowSquare F.coreArc₁ F.dbefore F.dafter).continuous.comp
        (continuous_id.prodMk continuous_const)) _
  source' := by
    apply Subtype.ext
    show R.flowSquare F.coreArc₁ F.dbefore F.dafter (0, 1) = _
    rw [R.flowSquare_zero, F.coreArc₁_before 1, Set.Icc.convexComb_one]
    rfl
  target' := by
    apply Subtype.ext
    show R.flowSquare F.coreArc₁ F.dbefore F.dafter (1, 1) = _
    rw [R.flowSquare_one, F.coreArc₁_after 1, Set.Icc.convexComb_one]
    rfl

/-- The critical-slab flow line through the start of the second exterior arc. -/
def ambientConnector₂ :
    Path (F.ambientBefore₂Loop F.before₂Cut₀) (F.ambientAfterLoop F.afterCut₂) where
  toFun s := ⟨R.flowSquare F.coreArc₂ F.dbefore F.dafter (s, 0),
    R.flowSquare_regular F.coreArc₂ F.coreArc₂_mem F.dbefore_safe F.dafter_safe
      (s, 0)⟩
  continuous_toFun :=
    Continuous.subtype_mk
      ((R.flowSquare F.coreArc₂ F.dbefore F.dafter).continuous.comp
        (continuous_id.prodMk continuous_const)) _
  source' := by
    apply Subtype.ext
    show R.flowSquare F.coreArc₂ F.dbefore F.dafter (0, 0) = _
    rw [R.flowSquare_zero, F.coreArc₂_before 0, Set.Icc.convexComb_zero]
    rfl
  target' := by
    apply Subtype.ext
    show R.flowSquare F.coreArc₂ F.dbefore F.dafter (1, 0) = _
    rw [R.flowSquare_one, F.coreArc₂_after 0, Set.Icc.convexComb_zero]
    rfl

/-- The critical-slab flow line through the end of the second exterior arc. -/
def ambientConnector₃ :
    Path (F.ambientBefore₂Loop F.before₂Cut₁) (F.ambientAfterLoop F.afterCut₃) where
  toFun s := ⟨R.flowSquare F.coreArc₂ F.dbefore F.dafter (s, 1),
    R.flowSquare_regular F.coreArc₂ F.coreArc₂_mem F.dbefore_safe F.dafter_safe
      (s, 1)⟩
  continuous_toFun :=
    Continuous.subtype_mk
      ((R.flowSquare F.coreArc₂ F.dbefore F.dafter).continuous.comp
        (continuous_id.prodMk continuous_const)) _
  source' := by
    apply Subtype.ext
    show R.flowSquare F.coreArc₂ F.dbefore F.dafter (0, 1) = _
    rw [R.flowSquare_zero, F.coreArc₂_before 1, Set.Icc.convexComb_one]
    rfl
  target' := by
    apply Subtype.ext
    show R.flowSquare F.coreArc₂ F.dbefore F.dafter (1, 1) = _
    rw [R.flowSquare_one, F.coreArc₂_after 1, Set.Icc.convexComb_one]
    rfl

theorem ambientFrames_connector₀ :
    AmbientFrames C F.toMarking.connectorPath₀ F.ambientConnector₀ := fun s =>
  regularZeroFrame_eq_regFrame C (R.flowSquare F.coreArc₁ F.dbefore F.dafter)
    (R.flowSquare_regular F.coreArc₁ F.coreArc₁_mem F.dbefore_safe F.dafter_safe)
    (s, 0) (F.ambientConnector₀ s) rfl

theorem ambientFrames_connector₁ :
    AmbientFrames C F.toMarking.connectorPath₁ F.ambientConnector₁ := fun s =>
  regularZeroFrame_eq_regFrame C (R.flowSquare F.coreArc₁ F.dbefore F.dafter)
    (R.flowSquare_regular F.coreArc₁ F.coreArc₁_mem F.dbefore_safe F.dafter_safe)
    (s, 1) (F.ambientConnector₁ s) rfl

theorem ambientFrames_connector₂ :
    AmbientFrames C F.toMarking.connectorPath₂ F.ambientConnector₂ := fun s =>
  regularZeroFrame_eq_regFrame C (R.flowSquare F.coreArc₂ F.dbefore F.dafter)
    (R.flowSquare_regular F.coreArc₂ F.coreArc₂_mem F.dbefore_safe F.dafter_safe)
    (s, 0) (F.ambientConnector₂ s) rfl

theorem ambientFrames_connector₃ :
    AmbientFrames C F.toMarking.connectorPath₃ F.ambientConnector₃ := fun s =>
  regularZeroFrame_eq_regFrame C (R.flowSquare F.coreArc₂ F.dbefore F.dafter)
    (R.flowSquare_regular F.coreArc₂ F.coreArc₂_mem F.dbefore_safe F.dafter_safe)
    (s, 1) (F.ambientConnector₃ s) rfl

@[simp] theorem ambientAfterLoop_coe (u : I) :
    ((F.ambientAfterLoop u : ↥C.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2))) =
      cobSpaceTime (F.afterParam.curve u) tafter := rfl

@[simp] theorem ambientBefore₁Loop_coe (u : I) :
    ((F.ambientBefore₁Loop u : ↥C.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2))) =
      cobSpaceTime (F.before₁Param.curve u) tbefore := rfl

@[simp] theorem ambientBefore₂Loop_coe (u : I) :
    ((F.ambientBefore₂Loop u : ↥C.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2))) =
      cobSpaceTime (F.before₂Param.curve u) tbefore := rfl

@[simp] theorem ambientConnector₀_coe (w : I) :
    ((F.ambientConnector₀ w : ↥C.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2))) =
      R.base.flow (F.coreArc₁ 0)
        ((1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter) := rfl

@[simp] theorem ambientConnector₁_coe (w : I) :
    ((F.ambientConnector₁ w : ↥C.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2))) =
      R.base.flow (F.coreArc₁ 1)
        ((1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter) := rfl

@[simp] theorem ambientConnector₂_coe (w : I) :
    ((F.ambientConnector₂ w : ↥C.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2))) =
      R.base.flow (F.coreArc₂ 0)
        ((1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter) := rfl

@[simp] theorem ambientConnector₃_coe (w : I) :
    ((F.ambientConnector₃ w : ↥C.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2))) =
      R.base.flow (F.coreArc₂ 1)
        ((1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter) := rfl

/-- **The ambient band boundary loop.**  The closed circuit of spatially
regular ambient points traced by the boundary of the saddle band: the
chart-interior arc of the first before orbit, the flow line through the end of
its exterior arc, the first band arc of the after orbit, the flow line back
through the start of the second exterior arc, and the same again on the second
before orbit, closing through the wrap arc of the after orbit. -/
def ambientBandLoop :
    Path (F.ambientBefore₁Loop F.before₁Cut₀)
      (F.ambientBefore₁Loop F.before₁Cut₀) :=
  (((Submission.loopWrap F.ambientBefore₁Loop F.before₁Cut₁
        F.before₁Cut₀).symm.trans F.ambientConnector₁).trans
      ((F.ambientAfterLoop.subpath F.afterCut₁ F.afterCut₂).trans
        F.ambientConnector₂.symm)).trans
    (((Submission.loopWrap F.ambientBefore₂Loop F.before₂Cut₁
        F.before₂Cut₀).symm.trans F.ambientConnector₃).trans
      ((Submission.loopWrap F.ambientAfterLoop F.afterCut₃ F.afterCut₀).trans
        F.ambientConnector₀.symm))

/-- **The band comparison frame loop is the ambient frame of the ambient band
boundary loop.** -/
theorem ambientFrames_bandComparisonLoop :
    AmbientFrames C F.toMarking.bandComparisonLoop F.ambientBandLoop :=
  ((((F.ambientFrames_before₁Loop).loopWrap _ _).symm.trans
      (F.ambientFrames_connector₁)).trans
    (((F.ambientFrames_afterLoop).subpath _ _).trans
      (F.ambientFrames_connector₂).symm)).trans
  ((((F.ambientFrames_before₂Loop).loopWrap _ _).symm.trans
      (F.ambientFrames_connector₃)).trans
    (((F.ambientFrames_afterLoop).loopWrap _ _).trans
      (F.ambientFrames_connector₀).symm))

/-- **The ambient band boundary loop as an ambient curve.**  This is the only
object about which the remaining saddle residual speaks. -/
def ambientBandCurve : C(I, EuclideanSpace ℝ (Fin (n + 2))) :=
  (F.ambientBandLoop.map C.regularIncl.continuous).toContinuousMap

theorem ambientBandCurve_regular (u : I) :
    Function.Surjective (spatialDeriv C.G (F.ambientBandCurve u)) :=
  (F.ambientBandLoop u).2

theorem ambientBandCurve_closed :
    F.ambientBandCurve 0 = F.ambientBandCurve 1 :=
  congrArg Subtype.val
    (F.ambientBandLoop.source.trans F.ambientBandLoop.target.symm)

/-- **Localization of the band boundary.**  Every point of the ambient band
boundary loop lies on one of the three actual space-time orbit loops or on one
of the four actual critical-slab flow lines through the marked cuts.  This is
the tool for placing the band boundary inside an event chart. -/
theorem ambientBandCurve_mem {S : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (hbefore₁ : ∀ q : I, cobSpaceTime (F.before₁Param.curve q) tbefore ∈ S)
    (hbefore₂ : ∀ q : I, cobSpaceTime (F.before₂Param.curve q) tbefore ∈ S)
    (hafter' : ∀ q : I, cobSpaceTime (F.afterParam.curve q) tafter ∈ S)
    (hline₀ : ∀ w : I, R.base.flow (F.coreArc₁ 0)
      ((1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter) ∈ S)
    (hline₁ : ∀ w : I, R.base.flow (F.coreArc₁ 1)
      ((1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter) ∈ S)
    (hline₂ : ∀ w : I, R.base.flow (F.coreArc₂ 0)
      ((1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter) ∈ S)
    (hline₃ : ∀ w : I, R.base.flow (F.coreArc₂ 1)
      ((1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter) ∈ S)
    (u : I) : F.ambientBandCurve u ∈ S := by
  have hb₁ : PathAll (fun w : ↥C.regularPoints =>
      (w : EuclideanSpace ℝ (Fin (n + 2))) ∈ S) F.ambientBefore₁Loop :=
    fun q => hbefore₁ q
  have hb₂ : PathAll (fun w : ↥C.regularPoints =>
      (w : EuclideanSpace ℝ (Fin (n + 2))) ∈ S) F.ambientBefore₂Loop :=
    fun q => hbefore₂ q
  have hA : PathAll (fun w : ↥C.regularPoints =>
      (w : EuclideanSpace ℝ (Fin (n + 2))) ∈ S) F.ambientAfterLoop :=
    fun q => hafter' q
  have hc₀ : PathAll (fun w : ↥C.regularPoints =>
      (w : EuclideanSpace ℝ (Fin (n + 2))) ∈ S) F.ambientConnector₀ :=
    fun q => hline₀ q
  have hc₁ : PathAll (fun w : ↥C.regularPoints =>
      (w : EuclideanSpace ℝ (Fin (n + 2))) ∈ S) F.ambientConnector₁ :=
    fun q => hline₁ q
  have hc₂ : PathAll (fun w : ↥C.regularPoints =>
      (w : EuclideanSpace ℝ (Fin (n + 2))) ∈ S) F.ambientConnector₂ :=
    fun q => hline₂ q
  have hc₃ : PathAll (fun w : ↥C.regularPoints =>
      (w : EuclideanSpace ℝ (Fin (n + 2))) ∈ S) F.ambientConnector₃ :=
    fun q => hline₃ q
  exact (((hb₁.loopWrap _ _).symm.trans hc₁).trans
    ((hA.subpath _ _).trans hc₂.symm)).trans
      (((hb₂.loopWrap _ _).symm.trans hc₃).trans
        ((hA.loopWrap _ _).trans hc₀.symm)) u

/-- **The band ledger is an ambient loop class.**  The `ZMod 2` band
comparison class of a geometric flow band marking is the stable class of the
canonical ambient frame along its ambient band boundary loop. -/
theorem pathLoopClassZ2_bandComparisonLoop_eq_ambient :
    pathLoopClassZ2 F.toMarking.bandComparisonLoop =
      loopClassZ2
        (regularZeroFrame C.smooth F.ambientBandCurve F.ambientBandCurve_regular)
        (regularZeroFrame_closed C.smooth _ _ F.ambientBandCurve_closed) := by
  unfold pathLoopClassZ2
  refine loopClassZ2_congr_fun _ _ (ContinuousMap.ext fun u => ?_)
  show F.toMarking.bandComparisonLoop u = _
  rw [F.ambientFrames_bandComparisonLoop u]
  exact (regularZeroFrame_eq_regFrame C _ _ u (F.ambientBandLoop u) rfl).symm

end SaddleFlowBandMarking

/-! ## The remaining saddle residual, in purely ambient form -/

/-- **The saddle residual with all frame content removed.**  Per embedded
saddle chart, cutting radius, level scale, tamed fields on the two adjacent
regular slices and a compact-core time field whose safe interval already
contains the level scale: on whichever side the branch topology selects, a
*geometric* flow band marking on the three actual branch orbits whose ambient
band boundary loop is freely homotopic, through spatially regular ambient
points, to the chart circle.

The ambient band boundary loop is the closed circuit of four actual orbit arcs
— the chart-interior arcs of the two before orbits and the two chart-interior
arcs of the after orbit — joined by the four actual critical-slab flow lines
through the marked cuts.  The statement is therefore exactly: this circuit
sweeps the chart circle once inside the spatially regular zero surface.

Compared with `ProductionMorseSaddleChartBandCircleInputs` nothing about
frames survives: no Gram–Schmidt frame, no `SO(2)` block, no winding, and no
homotopy class of matrices.  By `loopClassZ2_regularZeroFrame_congr` the
ambient homotopy already forces the two stable frame classes to agree. -/
abbrev ProductionMorseSaddleChartBandAmbientInputs (a : ℕ) :=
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
      ∃ (F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos))
        (H : ContinuousMap.Homotopy F.ambientBandCurve
          (T.definiteCircleCurve ρ hρ hρrad)),
        (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
          ∀ w : I, H (w, 0) = H (w, 1)) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ (F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg))
        (H : ContinuousMap.Homotopy F.ambientBandCurve
          (T.definiteCircleCurve ρ hρ hρrad)),
        (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
          ∀ w : I, H (w, 0) = H (w, 1))

/-- **The ambient homotopy already computes the band ledger.**  A geometric
flow band marking whose ambient band boundary loop is freely homotopic to the
chart circle through spatially regular points has band comparison class equal
to the chart circle frame class. -/
theorem pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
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
    (H : ContinuousMap.Homotopy F.ambientBandCurve
      (T.definiteCircleCurve ρ hρ hρrad))
    (hreg : ∀ q, Function.Surjective (spatialDeriv C.G (H q)))
    (hHclosed : ∀ w : I, H (w, 0) = H (w, 1)) :
    pathLoopClassZ2 F.toMarking.bandComparisonLoop =
      T.chartCircleFrameClass hρ hρrad := by
  have hcongr := loopClassZ2_regularZeroFrame_congr C.smooth H hreg
    F.ambientBandCurve_closed (T.definiteCircleCurve_closed ρ hρ hρrad) hHclosed
  rw [F.pathLoopClassZ2_bandComparisonLoop_eq_ambient]
  exact hcongr

/-- **The ambient residual implies the marking-free one.** -/
theorem productionMorseSaddleChartBandCircleInputs_of_chartBandAmbient
    {a : ℕ} (KB : ProductionMorseSaddleChartBandAmbientInputs a) :
    ProductionMorseSaddleChartBandCircleInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
    r hr R hsafe
  obtain ⟨hmerge, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos r hr R hsafe
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨F, H, hreg, hHclosed⟩ := hmerge hne heq
    exact ⟨F, pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
      T hρ hρrad F H hreg hHclosed⟩
  · obtain ⟨F, H, hreg, hHclosed⟩ := hsplit hne heq
    exact ⟨F, pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
      T hρ hρrad F H hreg hHclosed⟩

/-- **The whole saddle side from one ambient homotopy.**  The pairing family is
`productionMorseSaddlePairingFamily`; the chart circle `SO(2)` ledger is
`productionMorseSaddleChartCircleFrameClassOne`; the exterior transports are
the actual critical-slab flow.  What remains is the single ambient statement
that the boundary of the saddle band sweeps the chart circle once inside the
spatially regular zero surface. -/
theorem productionMorseSaddleSupplies_of_chartBandAmbient
    {a : ℕ} (KB : ProductionMorseSaddleChartBandAmbientInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_chartBandCircle'
    (productionMorseSaddleChartBandCircleInputs_of_chartBandAmbient KB)

/-! ## Reducing the ambient homotopy to a homotopy in the chart -/

/-- **A punctured chart homotopy is a regular ambient homotopy.**  A homotopy
`h` of the chart parameter, taking values in the punctured disc of radius
`T.radius`, whose initial stage represents a given ambient loop and whose final
stage is the chart circle parameter, produces the ambient free homotopy through
spatially regular points required by
`ProductionMorseSaddleChartBandAmbientInputs`.

Every noncentral chart point is spatially regular
(`StandardMorseEventAt.localPoint_spatialDeriv_surjective_of_ne_zero`), so the
regularity hypothesis of the residual costs nothing once the homotopy is
carried out in the chart: what is left is the plane-topological statement that
the band boundary, read in chart coordinates, is a loop in the punctured disc
freely homotopic to the circle of radius `ρ`. -/
theorem exists_regularHomotopy_of_chartHomotopy
    {a : ℕ} {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center} (T : M.EmbeddedShrink)
    {ρ : ℝ} (hρ : 0 < ρ) (hρrad : ρ < T.radius)
    (z : C(I, EuclideanSpace ℝ (Fin (a + 2 + 2))))
    (h : C(I × I, EuclideanSpace ℝ (Fin 2)))
    (hnorm : ∀ q, ‖h q‖ < T.radius)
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
    exact (T.param_differentiableAt _ (hnorm q)).continuousAt.comp
      h.continuous.continuousAt
  refine ⟨{ toFun := fun q => M.localPoint (h q)
            continuous_toFun := hcont
            map_zero_left := hzero
            map_one_left := fun u => ?_ }, fun q => ?_, fun w => ?_⟩
  · show M.localPoint (h (1, u)) = M.definiteCircle ρ (2 * Real.pi * (u : ℝ))
    rw [hone u]
    rfl
  · exact M.localPoint_spatialDeriv_surjective_of_ne_zero (h q)
      ((hnorm q).trans_le T.radius_le) (hne q)
  · show M.localPoint (h (w, 0)) = M.localPoint (h (w, 1))
    rw [hclosed w]

/-! ## The fully explicit form of the remaining residual -/

/-- **The remaining saddle residual, in explicit arc-transport ambient form.**
Per embedded saddle chart, cutting radius, level scale, tamed fields on the two
adjacent regular slices, and a compact-core time field whose safe interval
already contains the level scale: on whichever side the branch topology
selects,

* eight cut parameters on the three canonical intrinsic branch orbit
  parametrizations,
* two compact-core memberships for the flow of the two chart-exterior after
  subarcs,
* the two arc transport identities — flowing those subarcs across the whole
  critical slab runs them along the two chart-exterior subarcs of the two
  before orbits,

and, for the flow band marking these data determine through
`SaddleFlowBandMarking.ofChartArcTransport` (respectively
`ofChartArcTransportSplit`), a free homotopy through spatially regular ambient
points from its ambient band boundary loop to the chart circle.

Nothing about frames, angles, windings, cosets or homotopy classes of `SO`
loops occurs anywhere: the whole residual is the flow of the critical slab
together with one homotopy inside the regular zero surface. -/
abbrev ProductionMorseSaddleChartBandArcAmbientInputs (a : ℕ) :=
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
    (hsafe : s ^ 2 ≤ R.safeTime),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      ∃ (afterCut₀ afterCut₁ afterCut₂ afterCut₃ : I)
        (before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁ : I)
        (mem₁ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vpos.intrinsicSimpleClosedOrbitParam
                    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregpos Vpos)).curve
                  (Set.Icc.convexComb afterCut₀ afterCut₁ q))
                (tcoord center + s ^ 2))
              (-(s ^ 2)) ∈
            criticalSliceExteriorCore C.toLevelCobordismData center
              (tcoord center) r)
        (mem₂ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vpos.intrinsicSimpleClosedOrbitParam
                    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregpos Vpos)).curve
                  (Set.Icc.convexComb afterCut₂ afterCut₃ q))
                (tcoord center + s ^ 2))
              (-(s ^ 2)) ∈
            criticalSliceExteriorCore C.toLevelCobordismData center
              (tcoord center) r)
        (transport₁ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vpos.intrinsicSimpleClosedOrbitParam
                    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregpos Vpos)).curve
                  (Set.Icc.convexComb afterCut₀ afterCut₁ q))
                (tcoord center + s ^ 2))
              (-(2 * s ^ 2)) =
            cobSpaceTime
              ((Vneg.intrinsicSimpleClosedOrbitParam
                  (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                    hρ hs hρrad hregneg Vneg)).curve
                (Set.Icc.convexComb before₁Cut₀ before₁Cut₁ q))
              (tcoord center - s ^ 2))
        (transport₂ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vpos.intrinsicSimpleClosedOrbitParam
                    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregpos Vpos)).curve
                  (Set.Icc.convexComb afterCut₂ afterCut₃ q))
                (tcoord center + s ^ 2))
              (-(2 * s ^ 2)) =
            cobSpaceTime
              ((Vneg.intrinsicSimpleClosedOrbitParam
                  (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s
                    hρ hs hρrad hregneg Vneg)).curve
                (Set.Icc.convexComb before₂Cut₀ before₂Cut₁ q))
              (tcoord center - s ^ 2)),
        ∃ H : ContinuousMap.Homotopy
            (SaddleFlowBandMarking.ofChartArcTransport (R := R)
              (Oneg₁ := T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                hρ hs hρrad hregneg Vneg)
              (Oneg₂ := T.saddleNegativeBranchOrbitIndex hindex .positive ρ s
                hρ hs hρrad hregneg Vneg)
              (Opos := T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                hρ hs hρrad hregpos Vpos)
              hsafe afterCut₀ afterCut₁ afterCut₂ afterCut₃
              before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁
              mem₁ mem₂ transport₁ transport₂).ambientBandCurve
            (T.definiteCircleCurve ρ hρ hρrad),
          (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
            ∀ w : I, H (w, 0) = H (w, 1)) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ (afterCut₀ afterCut₁ afterCut₂ afterCut₃ : I)
        (before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁ : I)
        (mem₁ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vneg.intrinsicSimpleClosedOrbitParam
                    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregneg Vneg)).curve
                  (Set.Icc.convexComb afterCut₀ afterCut₁ q))
                (tcoord center - s ^ 2))
              (s ^ 2) ∈
            criticalSliceExteriorCore C.toLevelCobordismData center
              (tcoord center) r)
        (mem₂ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vneg.intrinsicSimpleClosedOrbitParam
                    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregneg Vneg)).curve
                  (Set.Icc.convexComb afterCut₂ afterCut₃ q))
                (tcoord center - s ^ 2))
              (s ^ 2) ∈
            criticalSliceExteriorCore C.toLevelCobordismData center
              (tcoord center) r)
        (transport₁ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vneg.intrinsicSimpleClosedOrbitParam
                    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregneg Vneg)).curve
                  (Set.Icc.convexComb afterCut₀ afterCut₁ q))
                (tcoord center - s ^ 2))
              (2 * s ^ 2) =
            cobSpaceTime
              ((Vpos.intrinsicSimpleClosedOrbitParam
                  (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                    hρ hs hρrad hregpos Vpos)).curve
                (Set.Icc.convexComb before₁Cut₀ before₁Cut₁ q))
              (tcoord center + s ^ 2))
        (transport₂ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vneg.intrinsicSimpleClosedOrbitParam
                    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregneg Vneg)).curve
                  (Set.Icc.convexComb afterCut₂ afterCut₃ q))
                (tcoord center - s ^ 2))
              (2 * s ^ 2) =
            cobSpaceTime
              ((Vpos.intrinsicSimpleClosedOrbitParam
                  (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s
                    hρ hs hρrad hregpos Vpos)).curve
                (Set.Icc.convexComb before₂Cut₀ before₂Cut₁ q))
              (tcoord center + s ^ 2)),
        ∃ H : ContinuousMap.Homotopy
            (SaddleFlowBandMarking.ofChartArcTransportSplit (R := R)
              (Opos₁ := T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                hρ hs hρrad hregpos Vpos)
              (Opos₂ := T.saddlePositiveBranchOrbitIndex hindex .positive ρ s
                hρ hs hρrad hregpos Vpos)
              (Oneg := T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                hρ hs hρrad hregneg Vneg)
              hsafe afterCut₀ afterCut₁ afterCut₂ afterCut₃
              before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁
              mem₁ mem₂ transport₁ transport₂).ambientBandCurve
            (T.definiteCircleCurve ρ hρ hρrad),
          (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
            ∀ w : I, H (w, 0) = H (w, 1))

/-- The explicit arc form of the ambient residual implies the marking-free
ambient one: forget which marking realizes the homotopy. -/
theorem productionMorseSaddleChartBandAmbientInputs_of_chartBandArcAmbient
    {a : ℕ} (KB : ProductionMorseSaddleChartBandArcAmbientInputs a) :
    ProductionMorseSaddleChartBandAmbientInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
    r hr R hsafe
  obtain ⟨hmerge, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos r hr R hsafe
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨c₀, c₁, c₂, c₃, d₀, d₁, e₀, e₁, m₁, m₂, t₁, t₂, H, hreg, hcl⟩ :=
      hmerge hne heq
    exact ⟨_, H, hreg, hcl⟩
  · obtain ⟨c₀, c₁, c₂, c₃, d₀, d₁, e₀, e₁, m₁, m₂, t₁, t₂, H, hreg, hcl⟩ :=
      hsplit hne heq
    exact ⟨_, H, hreg, hcl⟩

/-- **The whole saddle side from one explicit arc-transport ambient datum.** -/
theorem productionMorseSaddleSupplies_of_chartBandArcAmbient
    {a : ℕ} (KB : ProductionMorseSaddleChartBandArcAmbientInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_chartBandAmbient
    (productionMorseSaddleChartBandAmbientInputs_of_chartBandArcAmbient KB)

end Submission
