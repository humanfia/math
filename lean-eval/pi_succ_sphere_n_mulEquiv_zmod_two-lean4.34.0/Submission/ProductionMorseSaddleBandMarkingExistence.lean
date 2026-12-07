import Submission.ProductionMorseSaddleBandDecomposition
import Submission.ProductionMorseSaddleBandWinding

/-!
# Existence of the saddle band marking and the chart-local frame residual

`ProductionMorseSaddleBandDecomposition` reduced the saddle frontier to the
per-event family `ProductionMorseSaddleBandMarkingClassInputs`: a band
marking datum whose comparison loop has stable class `1`, per chronological
saddle event and topology side.  This file discharges that family from the
committed frame-splice equation, evaluates the band comparison loop of an
*arbitrary* marking, connects the winding toolkit of
`ProductionMorseSaddleBandWinding`, and pushes the remaining input down to
the embedded chart, in five layers:

* **Universal calibration.**  For *every* marking datum,
  `SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop` evaluates
  the band comparison class as the sum of the three orbit frame classes:
  the cut parameters, the once-around parametrizations and the transport
  squares all cancel out of the answer.  The proof feeds the committed
  abstract collapse `quotLoopClassZ2_band_splice` with the loop-cut class
  calculus and the two exterior transport squares.  Consequently the
  band-marking residual is *exactly* the committed splice equation
  `Vafter.orbitFrameClass Ohat =
    Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1`,
  neither stronger nor weaker, and so is every input producing markings of
  unit band class.  Whichever route is taken, the geometric half-twist has
  to be supplied exactly once.

* **The calibrated marking.**  `calibratedSaddleFrameBandMarkingData` is a
  complete `SaddleFrameBandMarkingData` on any three orbits: the three
  intrinsic once-around parametrizations, all eight cut parameters at `0`
  (so the band pieces degenerate to the full frame loops and the exterior
  pieces to constants), and `u`-constant transport squares along a chosen
  connecting path in the connected group `SOGroup (n + 1)`.  It supplies
  the existence half; the universal calibration supplies its class.  Hence
  `productionMorseSaddleBandMarkingClassInputs_of_topologyFrameSupplies`.

* **The winding route.**  `bandComparisonLoop` is definitionally the
  eight-piece word evaluated by
  `SaddleBandWindingRealization.band_class_eq`, so a band winding
  realization on the eight derived arcs of a marking
  (`SaddleFrameBandMarkingData.BandWinding`, exact or up to arc
  homotopies) computes its band class as `1`.  Combined with the universal
  calibration this *proves* the Theorem 20 splice equation from one local
  `SO(2)` angle ledger: `orbitFrameClass_splice_of_bandWinding`.

* **The chart-local residuals.**  The three actual chronological saddle
  orbits are, definitionally, the local branch components
  `saddleNegativeBranchOrbitIndex` / `saddlePositiveBranchOrbitIndex` of
  the embedded chart at the window radius.  The remaining splice equation
  is therefore a statement about the embedded chart alone, with no
  chronological-package data: `ProductionMorseSaddleChartFrameSpliceInputs`
  quantifies over an arbitrary `StandardMorseEventAt` chart, an embedded
  shrink, a cutting radius, a level scale, and tamed fields on the two
  regular slices `± s²`, and asserts the three-orbit `ZMod 2` splice on
  whichever side the branch topology selects.  The instantiation
  `productionMorseSaddleTopologyFrameSupplies_of_chartFrameSpliceInputs`
  closes the committed package-level residual from the chart-local one.
  Its winding twin `ProductionMorseSaddleChartBandWindingInputs` asks
  instead, on the same chart data, for a band marking on the three branch
  orbits carrying an odd angle ledger — a statement in which no homotopy
  class occurs at all — and
  `productionMorseSaddleChartFrameSpliceInputs_of_chartBandWindingInputs`
  derives the splice equation from it.

* **The capstone wirings.**  `productionMorseSaddleBandMarkingClassInputs_of_chartFrameSpliceInputs`
  produces the band-marking family, and `productionMorseSaddleSupplies_final`
  (respectively `productionMorseSaddleSupplies_final_of_chartBandWinding`)
  feeds the final production saddle frontier from a pairing family plus the
  chart-local frame residual (respectively the chart-local winding
  residual), through the committed
  `productionMorseSaddleSupplies_of_bandClassFamily`.

Two interchangeable named residuals are left by this file, both isolated at
the embedded chart where the cyclic-marking, branch-segment and model-frame
machinery all operate: `ProductionMorseSaddleChartFrameSpliceInputs`
(Pontryagin's Theorem 20 half-twist as a `ZMod 2` equation for the actual
chart branch orbits) and `ProductionMorseSaddleChartBandWindingInputs`
(the same content as a local `SO(2)` winding ledger along the saddle band
boundary).  The universal calibration above shows that this residual cannot
be weakened by any further choice of marking, cuts or transports.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open scoped unitInterval

namespace Submission

variable {n : ℕ}

/-! ## The calibrated band marking -/

/-- The frame at the chosen basepoint of the intrinsic once-around
parametrization of an orbit component. -/
def TamedField.intrinsicFrameBasepoint {X : FramedLevelSet n}
    (V : TamedField X) (O : V.OrbitIndex) : SOGroup (n + 1) :=
  X.frameMapCM ⟨(V.intrinsicSimpleClosedOrbitParam O).p,
    (V.intrinsicSimpleClosedOrbitParam O).hp⟩

/-- A chosen connecting path between two intrinsic basepoint frames in the
path-connected group `SOGroup (n + 1)`. -/
def calibratedSaddleConnector {Xbefore Xafter : FramedLevelSet n}
    (Vbefore : TamedField Xbefore) (Vafter : TamedField Xafter)
    (O : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) :
    Path (Vbefore.intrinsicFrameBasepoint O)
      (Vafter.intrinsicFrameBasepoint Ohat) :=
  PathConnectedSpace.somePath _ _

variable {Xbefore Xafter : FramedLevelSet n}
variable {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}

/-- **The calibrated saddle band marking.**  Intrinsic once-around
parametrizations of the three orbits, all cut parameters at `0`, and
`u`-constant transport squares along the chosen connecting paths.  The
exterior and first band pieces degenerate to constants, while the wrap
pieces carry the full orbit frame loops. -/
def calibratedSaddleFrameBandMarkingData
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) :
    SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat where
  afterParam := Vafter.intrinsicSimpleClosedOrbitParam Ohat
  afterParam_orbit := Vafter.mem_orbit_self _
  before₁Param := Vbefore.intrinsicSimpleClosedOrbitParam O₁
  before₁Param_orbit := Vbefore.mem_orbit_self _
  before₂Param := Vbefore.intrinsicSimpleClosedOrbitParam O₂
  before₂Param_orbit := Vbefore.mem_orbit_self _
  afterCut₀ := 0
  afterCut₁ := 0
  afterCut₂ := 0
  afterCut₃ := 0
  before₁Cut₀ := 0
  before₁Cut₁ := 0
  before₂Cut₀ := 0
  before₂Cut₁ := 0
  transport₁ :=
    { toFun := fun q => calibratedSaddleConnector Vbefore Vafter O₁ Ohat q.1
      continuous_toFun :=
        (calibratedSaddleConnector Vbefore Vafter O₁ Ohat).continuous.comp
          continuous_fst }
  transport₂ :=
    { toFun := fun q => calibratedSaddleConnector Vbefore Vafter O₂ Ohat q.1
      continuous_toFun :=
        (calibratedSaddleConnector Vbefore Vafter O₂ Ohat).continuous.comp
          continuous_fst }
  transport₁_before := by
    intro u
    rw [Path.subpath_self]
    exact (calibratedSaddleConnector Vbefore Vafter O₁ Ohat).source.trans
      (Xbefore.framePath
        (Vbefore.intrinsicSimpleClosedOrbitParam O₁).fiberCurve).source.symm
  transport₁_after := by
    intro u
    rw [Path.subpath_self]
    exact (calibratedSaddleConnector Vbefore Vafter O₁ Ohat).target.trans
      (Xafter.framePath
        (Vafter.intrinsicSimpleClosedOrbitParam Ohat).fiberCurve).source.symm
  transport₂_before := by
    intro u
    rw [Path.subpath_self]
    exact (calibratedSaddleConnector Vbefore Vafter O₂ Ohat).source.trans
      (Xbefore.framePath
        (Vbefore.intrinsicSimpleClosedOrbitParam O₂).fiberCurve).source.symm
  transport₂_after := by
    intro u
    rw [Path.subpath_self]
    exact (calibratedSaddleConnector Vbefore Vafter O₂ Ohat).target.trans
      (Xafter.framePath
        (Vafter.intrinsicSimpleClosedOrbitParam Ohat).fiberCurve).source.symm

/-! ## The universal evaluation of the band comparison loop -/

private theorem zmod_two_band_solve :
    ∀ x y g : ZMod 2, g = x + y + (x + y + g) := by decide

/-- The quotient word of the band comparison loop of any marking datum. -/
private theorem quot_mk_bandComparisonLoop
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat) :
    Path.Homotopic.Quotient.mk M.bandComparisonLoop =
      (((Path.Homotopic.Quotient.mk M.beforeLocalPath₁).symm.trans
          (Path.Homotopic.Quotient.mk M.connectorPath₁)).trans
        ((Path.Homotopic.Quotient.mk M.afterBandPath₁).trans
          (Path.Homotopic.Quotient.mk M.connectorPath₂).symm)).trans
      (((Path.Homotopic.Quotient.mk M.beforeLocalPath₂).symm.trans
          (Path.Homotopic.Quotient.mk M.connectorPath₃)).trans
        ((Path.Homotopic.Quotient.mk M.afterBandPath₂).trans
          (Path.Homotopic.Quotient.mk M.connectorPath₀).symm)) := by
  show Path.Homotopic.Quotient.mk
      (((M.beforeLocalPath₁.symm.trans M.connectorPath₁).trans
          (M.afterBandPath₁.trans M.connectorPath₂.symm)).trans
        ((M.beforeLocalPath₂.symm.trans M.connectorPath₃).trans
          (M.afterBandPath₂.trans M.connectorPath₀.symm))) = _
  simp only [Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]

/-- **The band comparison class is universally calibrated.**  For *every*
saddle band marking datum the stable class of the band comparison loop is
the sum of the three orbit frame classes.  Nothing about the marking is
free: the four cut parameters, the three once-around parametrizations and
the two transport squares all cancel out of the answer.

The proof is the committed abstract band-splice collapse
`quotLoopClassZ2_band_splice` fed with the loop-cut class calculus for the
three orbit frame loops and the two exterior transports supplied by the
marking's squares.

Consequence: the residual `ProductionMorseSaddleBandMarkingClassInputs`
introduced by the band decomposition is *exactly* the committed frame
splice equation — neither stronger nor weaker — and so is any other input
that produces band markings of unit class (for instance the winding-route
family below).  Whatever the route, the geometric half-twist has to be
supplied once. -/
theorem SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat) :
    pathLoopClassZ2 M.bandComparisonLoop =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ +
        Vafter.orbitFrameClass Ohat := by
  -- the three loop-cut class evaluations
  have hafter : Vafter.orbitFrameClass Ohat =
      pathLoopClassZ2 ((M.afterExteriorPath₁.trans M.afterBandPath₁).trans
        (M.afterExteriorPath₂.trans M.afterBandPath₂)) := by
    rw [← M.afterParam.pathLoopClassZ2_framePath_of_orbit Ohat
      M.afterParam_orbit]
    exact (pathLoopClassZ2_cut_chain_wrap M.afterFrameLoop
      M.afterCut₀ M.afterCut₁ M.afterCut₂ M.afterCut₃).symm
  have hbefore₁ : Vbefore.orbitFrameClass O₁ =
      pathLoopClassZ2 (M.beforeExteriorPath₁.trans M.beforeLocalPath₁) := by
    rw [← M.before₁Param.pathLoopClassZ2_framePath_of_orbit O₁
      M.before₁Param_orbit]
    exact (pathLoopClassZ2_cut_wrap M.before₁FrameLoop
      M.before₁Cut₀ M.before₁Cut₁).symm
  have hbefore₂ : Vbefore.orbitFrameClass O₂ =
      pathLoopClassZ2 (M.beforeExteriorPath₂.trans M.beforeLocalPath₂) := by
    rw [← M.before₂Param.pathLoopClassZ2_framePath_of_orbit O₂
      M.before₂Param_orbit]
    exact (pathLoopClassZ2_cut_wrap M.before₂FrameLoop
      M.before₂Cut₀ M.before₂Cut₁).symm
  -- the two exterior transports, read in the path-homotopy quotient
  have htrans₁ : Path.Homotopic.Quotient.mk M.afterExteriorPath₁ =
      ((Path.Homotopic.Quotient.mk M.connectorPath₀).symm.trans
          (Path.Homotopic.Quotient.mk M.beforeExteriorPath₁)).trans
        (Path.Homotopic.Quotient.mk M.connectorPath₁) := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr
      (homotopic_of_square M.transport₁ M.beforeExteriorPath₁
        M.afterExteriorPath₁ M.connectorPath₀ M.connectorPath₁
        M.transport₁_before M.transport₁_after (fun _ => rfl) (fun _ => rfl))
  have htrans₂ : Path.Homotopic.Quotient.mk M.afterExteriorPath₂ =
      ((Path.Homotopic.Quotient.mk M.connectorPath₂).symm.trans
          (Path.Homotopic.Quotient.mk M.beforeExteriorPath₂)).trans
        (Path.Homotopic.Quotient.mk M.connectorPath₃) := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr
      (homotopic_of_square M.transport₂ M.beforeExteriorPath₂
        M.afterExteriorPath₂ M.connectorPath₂ M.connectorPath₃
        M.transport₂_before M.transport₂_after (fun _ => rfl) (fun _ => rfl))
  -- the committed band-splice collapse
  have hsplice := quotLoopClassZ2_band_splice
    (Path.Homotopic.Quotient.mk M.afterExteriorPath₁)
    (Path.Homotopic.Quotient.mk M.afterBandPath₁)
    (Path.Homotopic.Quotient.mk M.afterExteriorPath₂)
    (Path.Homotopic.Quotient.mk M.afterBandPath₂)
    (Path.Homotopic.Quotient.mk M.beforeExteriorPath₁)
    (Path.Homotopic.Quotient.mk M.beforeLocalPath₁)
    (Path.Homotopic.Quotient.mk M.beforeExteriorPath₂)
    (Path.Homotopic.Quotient.mk M.beforeLocalPath₂)
    (Path.Homotopic.Quotient.mk M.connectorPath₀)
    (Path.Homotopic.Quotient.mk M.connectorPath₁)
    (Path.Homotopic.Quotient.mk M.connectorPath₂)
    (Path.Homotopic.Quotient.mk M.connectorPath₃)
    htrans₁ htrans₂
  rw [← quot_mk_bandComparisonLoop M] at hsplice
  simp only [← Path.Homotopic.Quotient.mk_trans, quotLoopClassZ2_mk] at hsplice
  rw [← hafter, ← hbefore₁, ← hbefore₂] at hsplice
  rw [hsplice]
  exact zmod_two_band_solve _ _ _

/-- **Exact evaluation of the calibrated band comparison loop.**  The
calibrated marking is an instance of the universal calibration: its band
comparison class is the sum of the three orbit frame classes. -/
theorem pathLoopClassZ2_bandComparisonLoop_calibrated
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) :
    pathLoopClassZ2
        (calibratedSaddleFrameBandMarkingData O₁ O₂
          Ohat).bandComparisonLoop =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ +
        Vafter.orbitFrameClass Ohat :=
  (calibratedSaddleFrameBandMarkingData O₁ O₂
    Ohat).pathLoopClassZ2_bandComparisonLoop

/-- The calibrated marking has unit band class exactly under the committed
three-orbit frame splice equation. -/
theorem pathLoopClassZ2_bandComparisonLoop_calibrated_eq_one
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex)
    (hsplice : Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1) :
    pathLoopClassZ2
        (calibratedSaddleFrameBandMarkingData O₁ O₂
          Ohat).bandComparisonLoop = 1 := by
  rw [pathLoopClassZ2_bandComparisonLoop_calibrated, hsplice]
  have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
  calc
    Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ +
        (Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1) =
        (Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₁) +
          (Vbefore.orbitFrameClass O₂ + Vbefore.orbitFrameClass O₂) + 1 := by
      ring
    _ = 0 + 0 + 1 := by rw [htwo, htwo]
    _ = 1 := by ring

/-! ## The band-marking family from the frame-supply family -/

/-- **Exact calibration at family level.**  The committed topology-conditional
frame supplies produce the full band-marking class inputs: the band-marking
residual introduced by the decomposition file costs nothing beyond the
committed splice equation. -/
theorem productionMorseSaddleBandMarkingClassInputs_of_topologyFrameSupplies
    {a : ℕ} (K : ProductionMorseSaddleTopologyFrameSupplies a) :
    ProductionMorseSaddleBandMarkingClassInputs a := by
  intro X Y S T C D t ht hpositive hindex
  obtain ⟨hmerge, hsplit⟩ := K C D t ht hpositive hindex
  refine ⟨fun Htop => ?_, fun Htop => ?_⟩
  · exact ⟨calibratedSaddleFrameBandMarkingData _ _ _,
      pathLoopClassZ2_bandComparisonLoop_calibrated_eq_one _ _ _
        (hmerge Htop).frame_splice⟩
  · exact ⟨calibratedSaddleFrameBandMarkingData _ _ _,
      pathLoopClassZ2_bandComparisonLoop_calibrated_eq_one _ _ _
        (hsplit Htop).frame_splice⟩

/-! ## The winding route: band markings evaluated in the embedded chart

The calibrated route above buys the band-marking family from the committed
splice equation.  The opposite route evaluates the band comparison loop
directly, in the embedded chart, by the winding toolkit of
`ProductionMorseSaddleBandWinding`: no class equation is used at all, only
the local `SO(2)` angle ledger of the four band arcs and the four
connectors.  The two toolkits meet in the following bridge, which is a
plain retyping: `bandComparisonLoop` is *definitionally* the eight-piece
word evaluated by `SaddleBandWindingRealization.band_class_eq`. -/

/-- The band winding realization on the eight derived arcs of a marking
datum: the local record of the `SO(2)` angle ledger of the band boundary. -/
abbrev SaddleFrameBandMarkingData.BandWinding
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat) :=
  SaddleBandWindingRealization M.beforeLocalPath₁ M.beforeLocalPath₂
    M.afterBandPath₁ M.afterBandPath₂ M.connectorPath₀ M.connectorPath₁
    M.connectorPath₂ M.connectorPath₃

/-- **The winding bridge.**  A band winding realization on the derived arcs
of a marking datum computes its band comparison class: it is `1`. -/
theorem SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop_of_bandWinding
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (R : M.BandWinding) :
    pathLoopClassZ2 M.bandComparisonLoop = 1 :=
  R.band_class_eq hn

/-- **The homotopy-tolerant winding bridge.**  A band winding realization on
*model* arcs sharing the eight marks of a marking datum computes its band
comparison class, provided each of the eight derived arcs is path-homotopic
to its model arc.  This is the form the embedded chart produces: the frame
arcs of the actual branch orbits are deformed rel endpoints onto the model
quarter turns of `standardModelSaddleBandRealization`. -/
theorem SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop_of_arcHomotopies
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    {mL₁ : Path (M.before₁FrameLoop M.before₁Cut₁)
      (M.before₁FrameLoop M.before₁Cut₀)}
    {mL₂ : Path (M.before₂FrameLoop M.before₂Cut₁)
      (M.before₂FrameLoop M.before₂Cut₀)}
    {mB₁ : Path (M.afterFrameLoop M.afterCut₁) (M.afterFrameLoop M.afterCut₂)}
    {mB₂ : Path (M.afterFrameLoop M.afterCut₃) (M.afterFrameLoop M.afterCut₀)}
    {mc₀ : Path (M.before₁FrameLoop M.before₁Cut₀)
      (M.afterFrameLoop M.afterCut₀)}
    {mc₁ : Path (M.before₁FrameLoop M.before₁Cut₁)
      (M.afterFrameLoop M.afterCut₁)}
    {mc₂ : Path (M.before₂FrameLoop M.before₂Cut₀)
      (M.afterFrameLoop M.afterCut₂)}
    {mc₃ : Path (M.before₂FrameLoop M.before₂Cut₁)
      (M.afterFrameLoop M.afterCut₃)}
    (R : SaddleBandWindingRealization mL₁ mL₂ mB₁ mB₂ mc₀ mc₁ mc₂ mc₃)
    (hL₁ : M.beforeLocalPath₁.Homotopic mL₁)
    (hL₂ : M.beforeLocalPath₂.Homotopic mL₂)
    (hB₁ : M.afterBandPath₁.Homotopic mB₁)
    (hB₂ : M.afterBandPath₂.Homotopic mB₂)
    (hc₀ : M.connectorPath₀.Homotopic mc₀)
    (hc₁ : M.connectorPath₁.Homotopic mc₁)
    (hc₂ : M.connectorPath₂.Homotopic mc₂)
    (hc₃ : M.connectorPath₃.Homotopic mc₃) :
    pathLoopClassZ2 M.bandComparisonLoop = 1 :=
  R.band_class_eq_of_arc_homotopies hn hL₁ hL₂ hB₁ hB₂ hc₀ hc₁ hc₂ hc₃

/-- **The half-twist, formally.**  A single band winding realization on any
marking datum for three orbits *proves* the Theorem 20 frame splice
equation for those orbits.  Combining the universal calibration
(`SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop`, the band
class is the sum of the three orbit frame classes) with the winding
evaluation (the band class is `1`), the sum of the three classes is `1`.

This is the mathematical content of the saddle frontier reduced to one
local statement: an odd `SO(2)` angle ledger along the boundary of the
saddle band. -/
theorem orbitFrameClass_splice_of_bandWinding
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (R : M.BandWinding) :
    Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 := by
  have huniv := M.pathLoopClassZ2_bandComparisonLoop
  rw [M.pathLoopClassZ2_bandComparisonLoop_of_bandWinding hn R] at huniv
  have hsolve : ∀ x y z : ZMod 2, 1 = x + y + z → z = x + y + 1 := by decide
  exact hsolve _ _ _ huniv

/-! ### The winding family input -/

/-- **The winding-route residual family.**  Per chronological saddle event
and topology side, a band marking datum *together with* a band winding
realization on its eight derived arcs.  Unlike
`ProductionMorseSaddleBandMarkingClassInputs`, this input mentions no
homotopy class at all: it is the purely local statement that the frame
along the band boundary admits an `SO(2)`-block angle lift of odd
winding. -/
abbrev ProductionMorseSaddleBandWindingFamily (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (_hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle),
      (D.ChronologicalSaddleMergeTopology t ht hindex →
        ∃ M : D.ChronologicalSaddleMergeBandMarking t ht hindex,
          Nonempty M.BandWinding) ∧
      (D.ChronologicalSaddleSplitTopology t ht hindex →
        ∃ M : D.ChronologicalSaddleSplitBandMarking t ht hindex,
          Nonempty M.BandWinding)

/-- **The winding route closes the band-marking family.**  A per-event
winding realization is exactly what the band-class family asks for. -/
theorem productionMorseSaddleBandMarkingClassInputs_of_bandWindingFamily
    {a : ℕ} (K : ProductionMorseSaddleBandWindingFamily a) :
    ProductionMorseSaddleBandMarkingClassInputs a := by
  intro X Y S T C D t ht hpositive hindex
  obtain ⟨hmerge, hsplit⟩ := K C D t ht hpositive hindex
  have hdim : 3 ≤ a + 2 + 1 := by omega
  refine ⟨fun Htop => ?_, fun Htop => ?_⟩
  · obtain ⟨M, ⟨R⟩⟩ := hmerge Htop
    exact ⟨M, M.pathLoopClassZ2_bandComparisonLoop_of_bandWinding hdim R⟩
  · obtain ⟨M, ⟨R⟩⟩ := hsplit Htop
    exact ⟨M, M.pathLoopClassZ2_bandComparisonLoop_of_bandWinding hdim R⟩

/-- **The winding capstone.**  A pairing family plus a per-event band
winding realization feed the complete production saddle frontier, with no
frame class equation anywhere in the chain. -/
theorem productionMorseSaddleSupplies_of_bandWindingFamily
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (K : ProductionMorseSaddleBandWindingFamily a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_bandClassFamily KA
    (productionMorseSaddleBandMarkingClassInputs_of_bandWindingFamily K)

/-! ## The chart-local frame splice residual -/

/-- **The chart-local saddle frame splice.**  Per embedded saddle chart,
cutting radius, level scale, and tamed fields on the two regular slices
`± s²`: on whichever side the branch topology selects (two distinct branch
components below and one common component above, or conversely), the
three actual branch orbit frame classes satisfy the Theorem 20 splice
equation.  This is the committed package residual with every chronological
layer stripped away: the statement mentions only the static embedded chart
and its two adjacent slices, where the cyclic-marking and model-frame
machinery operate. -/
abbrev ProductionMorseSaddleChartFrameSpliceInputs (a : ℕ) :=
  ∀ {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos)),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      Vpos.orbitFrameClass (T.saddlePositiveBranchOrbitIndex hindex
          .negative ρ s hρ hs hρrad hregpos Vpos) =
        Vneg.orbitFrameClass (T.saddleNegativeBranchOrbitIndex hindex
            .negative ρ s hρ hs hρrad hregneg Vneg) +
          Vneg.orbitFrameClass (T.saddleNegativeBranchOrbitIndex hindex
            .positive ρ s hρ hs hρrad hregneg Vneg) + 1) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      Vneg.orbitFrameClass (T.saddleNegativeBranchOrbitIndex hindex
          .negative ρ s hρ hs hρrad hregneg Vneg) =
        Vpos.orbitFrameClass (T.saddlePositiveBranchOrbitIndex hindex
            .negative ρ s hρ hs hρrad hregpos Vpos) +
          Vpos.orbitFrameClass (T.saddlePositiveBranchOrbitIndex hindex
            .positive ρ s hρ hs hρrad hregpos Vpos) + 1)

/-- **Package instantiation.**  The three chronological saddle orbits are
definitionally the chart branch components at the window radius, so the
chart-local splice inputs close the committed package-level residual. -/
theorem productionMorseSaddleTopologyFrameSupplies_of_chartFrameSpliceInputs
    {a : ℕ} (K : ProductionMorseSaddleChartFrameSpliceInputs a) :
    ProductionMorseSaddleTopologyFrameSupplies a := by
  intro X Y S T C D t ht hpositive hindex
  obtain ⟨hmergeCase, hsplitCase⟩ :=
    K (D.chronologicalEventEmbeddedShrink t ht) hindex
      (D.chronologicalSaddleBoundaryRadius t ht)
      (D.chronologicalWindowRadius t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.chronologicalBeforeTime_regular t ht)
      (D.chronologicalAfterTime_regular t ht)
      (D.chronologicalBeforeField t ht)
      (D.chronologicalAfterField t ht)
  constructor
  · intro Htop
    exact ⟨hmergeCase Htop.negative_ne Htop.positive_eq⟩
  · intro Htop
    exact ⟨hsplitCase Htop.positive_ne Htop.negative_eq⟩

/-! ## The chart-local winding residual

The strictly local form of the same residual, in the language of the
winding toolkit: per embedded saddle chart, a band marking datum on the
three actual branch orbits *together with* an `SO(2)`-block angle ledger of
odd winding along the boundary of the saddle band.  No homotopy class
occurs in the statement; by `orbitFrameClass_splice_of_bandWinding` it
implies the chart-local splice equation, hence everything above.  This is
the formal shape of the intended geometric construction: cut the three
orbits at the four chart-boundary ends (the marks of the committed cyclic
markings), transport across the slab along the flow lines, and read the
four quarter turns of the model frame `(cos θ, −sin θ)` in the chart. -/
abbrev ProductionMorseSaddleChartBandWindingInputs (a : ℕ) :=
  ∀ {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {Mev : StandardMorseEventAt C center}
    (T : Mev.EmbeddedShrink) (hindex : Mev.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos)),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      ∃ B : SaddleFrameBandMarkingData Vneg Vpos
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregpos Vpos),
        Nonempty B.BandWinding) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ B : SaddleFrameBandMarkingData Vpos Vneg
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregneg Vneg),
        Nonempty B.BandWinding)

/-- **The winding route lands on the chart splice.**  A chart-local band
marking with an odd winding ledger proves the chart-local splice
equation. -/
theorem productionMorseSaddleChartFrameSpliceInputs_of_chartBandWindingInputs
    {a : ℕ} (K : ProductionMorseSaddleChartBandWindingInputs a) :
    ProductionMorseSaddleChartFrameSpliceInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨hmerge, hsplit⟩ :=
    K T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  have hdim : 3 ≤ a + 2 + 1 := by omega
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨B, ⟨R⟩⟩ := hmerge hne heq
    exact orbitFrameClass_splice_of_bandWinding hdim B R
  · obtain ⟨B, ⟨R⟩⟩ := hsplit hne heq
    exact orbitFrameClass_splice_of_bandWinding hdim B R

/-! ## Capstone wirings -/

/-- The band-marking class inputs from the chart-local frame residual. -/
theorem productionMorseSaddleBandMarkingClassInputs_of_chartFrameSpliceInputs
    {a : ℕ} (K : ProductionMorseSaddleChartFrameSpliceInputs a) :
    ProductionMorseSaddleBandMarkingClassInputs a :=
  productionMorseSaddleBandMarkingClassInputs_of_topologyFrameSupplies
    (productionMorseSaddleTopologyFrameSupplies_of_chartFrameSpliceInputs K)

/-- **Final capstone.**  A pairing family plus the chart-local frame splice
residual feed the complete production saddle frontier, through the
committed band-class family assembly. -/
theorem productionMorseSaddleSupplies_final
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (K : ProductionMorseSaddleChartFrameSpliceInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_bandClassFamily KA
    (productionMorseSaddleBandMarkingClassInputs_of_chartFrameSpliceInputs K)

/-- The band-marking class inputs from the chart-local winding residual. -/
theorem productionMorseSaddleBandMarkingClassInputs_of_chartBandWindingInputs
    {a : ℕ} (K : ProductionMorseSaddleChartBandWindingInputs a) :
    ProductionMorseSaddleBandMarkingClassInputs a :=
  productionMorseSaddleBandMarkingClassInputs_of_chartFrameSpliceInputs
    (productionMorseSaddleChartFrameSpliceInputs_of_chartBandWindingInputs K)

/-- **Final capstone, winding route.**  A pairing family plus one
chart-local band marking with an odd `SO(2)` angle ledger feed the complete
production saddle frontier.  No frame class equation is assumed anywhere:
the Theorem 20 splice is *derived* from the local winding. -/
theorem productionMorseSaddleSupplies_final_of_chartBandWinding
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (K : ProductionMorseSaddleChartBandWindingInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_bandClassFamily KA
    (productionMorseSaddleBandMarkingClassInputs_of_chartBandWindingInputs K)

end Submission
