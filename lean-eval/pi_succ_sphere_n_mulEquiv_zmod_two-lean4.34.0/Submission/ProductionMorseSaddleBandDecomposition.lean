import Submission.ProductionMorseSaddleFrameSpliceSupply

/-!
# The saddle band decomposition: class cuts and exterior transport

`ProductionMorseSaddleFrameSpliceSupply` reduced the saddle frontier to a
per-event `SaddleFrameBandSpliceData`, whose fields split into three
independent groups: the three class-decomposition equations, the two
exterior transport homotopies, and the single local input `band_class = 1`.
This file discharges the first two groups and assembles the per-event
constructor that accepts the third as its only hypothesis.

* **Loop-cut class calculus.**  For a loop path `Γ` in `SOGroup m` and cut
  parameters in `I`, the concatenation of the `Path.subpath` pieces of `Γ`
  together with the wrap-around piece `loopWrap` has the same
  `pathLoopClassZ2` as `Γ` itself (`pathLoopClassZ2_cut_wrap` for two cuts,
  `pathLoopClassZ2_cut_chain_wrap` for four cuts).  Because the fiber frame
  path functor commutes with `Path.subpath`
  (`FramedLevelSet.framePath_subpath`), applying this to the frame loop of a
  once-around orbit parametrization discharges the
  `after_class`/`before₁_class`/`before₂_class` fields from the committed
  bridge `SimpleClosedOrbitParam.pathLoopClassZ2_framePath_of_orbit`; no
  subtype lifting of the ambient cut-decomposition homotopies is needed.

* **Square transport.**  `homotopic_of_square`: a continuous square in any
  topological space whose top and bottom edges are two given paths and whose
  side edges are two connector paths witnesses that the bottom path is
  path-homotopic to the connector conjugate of the top path.  Instantiated
  with the frame variation along the flow lines of the slab field (the
  intended geometric source, modelled on `DeltaFrameTransport`), this is
  exactly the `exterior₁_transport`/`exterior₂_transport` field.

* **The calibrated constructor.**  `SaddleFrameBandMarkingData` records the
  residual geometric skeleton: once-around parametrizations of the three
  orbits, the cut parameters, and the two exterior transport squares.
  `saddleFrameBandSpliceData_of_bandClass` builds the full
  `SaddleFrameBandSpliceData` from a marking datum and the single remaining
  local hypothesis `pathLoopClassZ2 M.bandComparisonLoop = 1` — the band
  comparison loop is a named definition so the local winding computation
  can be supplied independently.  The family assembly
  `productionMorseSaddleFrameBandInputs_of_bandClassFamily` closes the
  committed family residual from the per-event data, and capstone wirings
  feed the topology frame supplies and the full saddle supplies.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open scoped unitInterval

namespace Submission

/-! ## The square transport lemma -/

/-- **Rel-endpoint transport across a continuous square.**  If a continuous
map on the unit square restricts on the four boundary edges to `top`,
`bottom`, `left`, `right`, then the bottom path is path-homotopic to the
conjugate of the top path by the two side connectors.  This is the exact
shape of the exterior frame-transport fields of
`SaddleFrameBandSpliceData`: the square is the frame variation along the
flow lines carrying the before exterior arc to the after exterior arc. -/
theorem homotopic_of_square {Y : Type*} [TopologicalSpace Y]
    (F : C(I × I, Y)) {a₀ a₁ b₀ b₁ : Y}
    (top : Path a₀ a₁) (bottom : Path b₀ b₁)
    (left : Path a₀ b₀) (right : Path a₁ b₁)
    (htop : ∀ u : I, F (0, u) = top u)
    (hbottom : ∀ u : I, F (1, u) = bottom u)
    (hleft : ∀ s : I, F (s, 0) = left s)
    (hright : ∀ s : I, F (s, 1) = right s) :
    bottom.Homotopic ((left.symm.trans top).trans right) := by
  haveI : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)
  have ha₀ : F (0, 0) = a₀ := (htop 0).trans top.source
  have ha₁ : F (0, 1) = a₁ := (htop 1).trans top.target
  have hb₀ : F (1, 0) = b₀ := (hbottom 0).trans bottom.source
  have hb₁ : F (1, 1) = b₁ := (hbottom 1).trans bottom.target
  subst ha₀ ha₁ hb₀ hb₁
  let eTop : Path ((0, 0) : I × I) ((0, 1) : I × I) :=
    { toContinuousMap := ⟨fun u => (0, u), by fun_prop⟩
      source' := rfl
      target' := rfl }
  let eBottom : Path ((1, 0) : I × I) ((1, 1) : I × I) :=
    { toContinuousMap := ⟨fun u => (1, u), by fun_prop⟩
      source' := rfl
      target' := rfl }
  let eLeft : Path ((0, 0) : I × I) ((1, 0) : I × I) :=
    { toContinuousMap := ⟨fun s => (s, 0), by fun_prop⟩
      source' := rfl
      target' := rfl }
  let eRight : Path ((0, 1) : I × I) ((1, 1) : I × I) :=
    { toContinuousMap := ⟨fun s => (s, 1), by fun_prop⟩
      source' := rfl
      target' := rfl }
  have htop' : top = eTop.map F.continuous := by
    ext u
    exact (htop u).symm
  have hbottom' : bottom = eBottom.map F.continuous := by
    ext u
    exact (hbottom u).symm
  have hleft' : left = eLeft.map F.continuous := by
    ext s
    exact (hleft s).symm
  have hright' : right = eRight.map F.continuous := by
    ext s
    exact (hright s).symm
  have hsq : eBottom.Homotopic ((eLeft.symm.trans eTop).trans eRight) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hmap := hsq.map F
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at hmap
  rw [hbottom', htop', hleft', hright']
  exact hmap

/-! ## The loop-cut class calculus -/

/-- The wrap-around piece of a loop path cut at interior parameters: from
`Γ v` forward to the endpoint and on from the identified start point to
`Γ u`. -/
def loopWrap {Y : Type*} [TopologicalSpace Y] {y : Y}
    (Γ : Path y y) (v u : I) : Path (Γ v) (Γ u) :=
  (Γ.subpath v 1).trans
    ((Γ.subpath 0 u).cast (Γ.target.trans Γ.source.symm) rfl)

private theorem quot_subpath_trans {Y : Type*} [TopologicalSpace Y]
    {a b : Y} (Γ : Path a b) (u v w : I) :
    (Path.Homotopic.Quotient.mk (Γ.subpath u v)).trans
        (Path.Homotopic.Quotient.mk (Γ.subpath v w)) =
      Path.Homotopic.Quotient.mk (Γ.subpath u w) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact Path.Homotopic.Quotient.eq.mpr
    ⟨Path.Homotopy.subpathTransSubpath Γ u v w⟩

private theorem quot_loopWrap_mk {Y : Type*} [TopologicalSpace Y] {y : Y}
    (Γ : Path y y) (v u : I) :
    Path.Homotopic.Quotient.mk (loopWrap Γ v u) =
      (Path.Homotopic.Quotient.mk (Γ.subpath v 1)).trans
        (Path.Homotopic.Quotient.mk
          ((Γ.subpath 0 u).cast (Γ.target.trans Γ.source.symm) rfl)) :=
  Path.Homotopic.Quotient.mk_trans _ _

variable {m : ℕ}

/-- The loop-path class only depends on the underlying map, not on the
declared basepoint. -/
theorem pathLoopClassZ2_congr_apply {x y : SOGroup m}
    {α : Path x x} {β : Path y y} (h : ∀ u : I, α u = β u) :
    pathLoopClassZ2 α = pathLoopClassZ2 β :=
  loopClassZ2_congr_fun (pathLoop_closed α) (pathLoop_closed β)
    (ContinuousMap.ext h)

private theorem pathLoopClassZ2_cast_congr {x y z : SOGroup m}
    {p q : Path x y} (h : p.Homotopic q) (hx : z = x) (hy : z = y) :
    pathLoopClassZ2 (p.cast hx hy) = pathLoopClassZ2 (q.cast hx hy) := by
  subst hx
  subst hy
  exact pathLoopClassZ2_congr h

/-- The wrap of a loop at a single cut is a based rotation: its class is the
class of the loop. -/
theorem pathLoopClassZ2_loopWrap_self {g : SOGroup m}
    (Γ : Path g g) (u : I) :
    pathLoopClassZ2 (loopWrap Γ u u) = pathLoopClassZ2 Γ := by
  have h10 : Γ 1 = Γ 0 := Γ.target.trans Γ.source.symm
  have hrot : pathLoopClassZ2 (loopWrap Γ u u) =
      pathLoopClassZ2
        (((Γ.subpath 0 u).cast h10 rfl).trans (Γ.subpath u 1)) := by
    have hcomm := quotLoopClassZ2_comm
      (Path.Homotopic.Quotient.mk (Γ.subpath u 1))
      (Path.Homotopic.Quotient.mk ((Γ.subpath 0 u).cast h10 rfl))
    rw [← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans,
      quotLoopClassZ2_mk, quotLoopClassZ2_mk] at hcomm
    exact hcomm
  rw [hrot]
  have hfun : ∀ t : I,
      (((Γ.subpath 0 u).cast h10 rfl).trans (Γ.subpath u 1)) t =
        (((Γ.subpath 0 u).trans (Γ.subpath u 1)).cast h10 rfl) t := by
    intro t
    show (((Γ.subpath 0 u).cast h10 rfl).trans (Γ.subpath u 1)) t =
      ((Γ.subpath 0 u).trans (Γ.subpath u 1)) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  rw [pathLoopClassZ2_congr_apply hfun,
    pathLoopClassZ2_cast_congr
      ⟨Path.Homotopy.subpathTransSubpath Γ 0 u 1⟩ h10 rfl]
  refine pathLoopClassZ2_congr_apply fun t => ?_
  show Γ (Set.Icc.convexComb 0 1 t) = Γ t
  rw [Set.Icc.convexComb_zero_one]

/-- **Two-cut class decomposition.**  Cutting a loop at two parameters into
the direct piece and the wrap piece preserves the stable class.  This is
the `before₁_class`/`before₂_class` shape. -/
theorem pathLoopClassZ2_cut_wrap {g : SOGroup m}
    (Γ : Path g g) (u v : I) :
    pathLoopClassZ2 ((Γ.subpath u v).trans (loopWrap Γ v u)) =
      pathLoopClassZ2 Γ := by
  have hq : Path.Homotopic.Quotient.mk
      ((Γ.subpath u v).trans (loopWrap Γ v u)) =
      Path.Homotopic.Quotient.mk (loopWrap Γ u u) := by
    rw [Path.Homotopic.Quotient.mk_trans, quot_loopWrap_mk, quot_loopWrap_mk]
    simp only [← Path.Homotopic.Quotient.trans_assoc]
    rw [quot_subpath_trans]
  have hcls := congrArg quotLoopClassZ2 hq
  rw [quotLoopClassZ2_mk, quotLoopClassZ2_mk] at hcls
  rw [hcls, pathLoopClassZ2_loopWrap_self]

/-- **Four-cut class decomposition.**  Cutting a loop at four parameters
into three direct pieces and the wrap piece preserves the stable class, in
the exact association of the `after_class` field. -/
theorem pathLoopClassZ2_cut_chain_wrap {g : SOGroup m}
    (Γ : Path g g) (c₀ c₁ c₂ c₃ : I) :
    pathLoopClassZ2
        (((Γ.subpath c₀ c₁).trans (Γ.subpath c₁ c₂)).trans
          ((Γ.subpath c₂ c₃).trans (loopWrap Γ c₃ c₀))) =
      pathLoopClassZ2 Γ := by
  have hq : Path.Homotopic.Quotient.mk
      (((Γ.subpath c₀ c₁).trans (Γ.subpath c₁ c₂)).trans
        ((Γ.subpath c₂ c₃).trans (loopWrap Γ c₃ c₀))) =
      Path.Homotopic.Quotient.mk (loopWrap Γ c₀ c₀) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, quot_loopWrap_mk, quot_loopWrap_mk]
    simp only [← Path.Homotopic.Quotient.trans_assoc]
    rw [quot_subpath_trans, quot_subpath_trans, quot_subpath_trans]
  have hcls := congrArg quotLoopClassZ2 hq
  rw [quotLoopClassZ2_mk, quotLoopClassZ2_mk] at hcls
  rw [hcls, pathLoopClassZ2_loopWrap_self]

/-! ## Frame paths commute with subpaths -/

variable {n : ℕ}

/-- Taking frame paths commutes with taking subpaths: the `Path.subpath`
pieces of the frame loop of a fiber curve are literally the frame paths of
the corresponding fiber subarcs.  This renders the ambient cut
decomposition directly usable at frame level without lifting the
reparametrization homotopies into the fiber subtype. -/
theorem FramedLevelSet.framePath_subpath (X : FramedLevelSet n)
    {p q : ↥X.fiber} (γ : Path p q) (u v : I) :
    X.framePath (γ.subpath u v) = (X.framePath γ).subpath u v :=
  rfl

/-! ## The band marking datum -/

/-- **The saddle band marking datum.**  The geometric skeleton behind one
saddle band splice, with the local band class left open:

* once-around parametrizations of the after orbit and the two before
  orbits, marked as carrying the three chronological orbit indices;
* four cut parameters on the after orbit (exterior₁, band₁, exterior₂,
  band₂ pieces) and two cut parameters on each before orbit (exterior and
  local pieces);
* two continuous frame squares transporting the before exterior frame arcs
  to the after exterior frame arcs; their side edges are the four connector
  frame paths (geometrically: the frame variation along the flow lines of
  the marked ends through the critical slab, as in `DeltaFrameTransport`).

Everything in `SaddleFrameBandSpliceData` except `band_class` is derived
from this datum by `SaddleFrameBandMarkingData.toSpliceData`. -/
structure SaddleFrameBandMarkingData
    {Xbefore Xafter : FramedLevelSet n}
    (Vbefore : TamedField Xbefore) (Vafter : TamedField Xafter)
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) where
  afterParam : SimpleClosedOrbitParam Xafter Vafter
  afterParam_orbit : Vafter.orbitPoint Ohat ∈ Vafter.orbit afterParam.p
  before₁Param : SimpleClosedOrbitParam Xbefore Vbefore
  before₁Param_orbit : Vbefore.orbitPoint O₁ ∈ Vbefore.orbit before₁Param.p
  before₂Param : SimpleClosedOrbitParam Xbefore Vbefore
  before₂Param_orbit : Vbefore.orbitPoint O₂ ∈ Vbefore.orbit before₂Param.p
  afterCut₀ : I
  afterCut₁ : I
  afterCut₂ : I
  afterCut₃ : I
  before₁Cut₀ : I
  before₁Cut₁ : I
  before₂Cut₀ : I
  before₂Cut₁ : I
  transport₁ : C(I × I, SOGroup (n + 1))
  transport₂ : C(I × I, SOGroup (n + 1))
  transport₁_before : ∀ u : I, transport₁ (0, u) =
    (Xbefore.framePath before₁Param.fiberCurve).subpath
      before₁Cut₀ before₁Cut₁ u
  transport₁_after : ∀ u : I, transport₁ (1, u) =
    (Xafter.framePath afterParam.fiberCurve).subpath afterCut₀ afterCut₁ u
  transport₂_before : ∀ u : I, transport₂ (0, u) =
    (Xbefore.framePath before₂Param.fiberCurve).subpath
      before₂Cut₀ before₂Cut₁ u
  transport₂_after : ∀ u : I, transport₂ (1, u) =
    (Xafter.framePath afterParam.fiberCurve).subpath afterCut₂ afterCut₃ u

namespace SaddleFrameBandMarkingData

variable {Xbefore Xafter : FramedLevelSet n}
variable {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
variable (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)

/-- The frame loop of the after orbit parametrization. -/
def afterFrameLoop :
    Path (Xafter.frameMapCM ⟨M.afterParam.p, M.afterParam.hp⟩)
      (Xafter.frameMapCM ⟨M.afterParam.p, M.afterParam.hp⟩) :=
  Xafter.framePath M.afterParam.fiberCurve

/-- The frame loop of the first before orbit parametrization. -/
def before₁FrameLoop :
    Path (Xbefore.frameMapCM ⟨M.before₁Param.p, M.before₁Param.hp⟩)
      (Xbefore.frameMapCM ⟨M.before₁Param.p, M.before₁Param.hp⟩) :=
  Xbefore.framePath M.before₁Param.fiberCurve

/-- The frame loop of the second before orbit parametrization. -/
def before₂FrameLoop :
    Path (Xbefore.frameMapCM ⟨M.before₂Param.p, M.before₂Param.hp⟩)
      (Xbefore.frameMapCM ⟨M.before₂Param.p, M.before₂Param.hp⟩) :=
  Xbefore.framePath M.before₂Param.fiberCurve

/-- The first after exterior frame arc. -/
def afterExteriorPath₁ :
    Path (M.afterFrameLoop M.afterCut₀) (M.afterFrameLoop M.afterCut₁) :=
  M.afterFrameLoop.subpath M.afterCut₀ M.afterCut₁

/-- The first after band frame arc. -/
def afterBandPath₁ :
    Path (M.afterFrameLoop M.afterCut₁) (M.afterFrameLoop M.afterCut₂) :=
  M.afterFrameLoop.subpath M.afterCut₁ M.afterCut₂

/-- The second after exterior frame arc. -/
def afterExteriorPath₂ :
    Path (M.afterFrameLoop M.afterCut₂) (M.afterFrameLoop M.afterCut₃) :=
  M.afterFrameLoop.subpath M.afterCut₂ M.afterCut₃

/-- The second after band frame arc: the wrap through the after basepoint. -/
def afterBandPath₂ :
    Path (M.afterFrameLoop M.afterCut₃) (M.afterFrameLoop M.afterCut₀) :=
  loopWrap M.afterFrameLoop M.afterCut₃ M.afterCut₀

/-- The first before exterior frame arc. -/
def beforeExteriorPath₁ :
    Path (M.before₁FrameLoop M.before₁Cut₀)
      (M.before₁FrameLoop M.before₁Cut₁) :=
  M.before₁FrameLoop.subpath M.before₁Cut₀ M.before₁Cut₁

/-- The first before local frame arc: the wrap through the basepoint. -/
def beforeLocalPath₁ :
    Path (M.before₁FrameLoop M.before₁Cut₁)
      (M.before₁FrameLoop M.before₁Cut₀) :=
  loopWrap M.before₁FrameLoop M.before₁Cut₁ M.before₁Cut₀

/-- The second before exterior frame arc. -/
def beforeExteriorPath₂ :
    Path (M.before₂FrameLoop M.before₂Cut₀)
      (M.before₂FrameLoop M.before₂Cut₁) :=
  M.before₂FrameLoop.subpath M.before₂Cut₀ M.before₂Cut₁

/-- The second before local frame arc: the wrap through the basepoint. -/
def beforeLocalPath₂ :
    Path (M.before₂FrameLoop M.before₂Cut₁)
      (M.before₂FrameLoop M.before₂Cut₀) :=
  loopWrap M.before₂FrameLoop M.before₂Cut₁ M.before₂Cut₀

/-- The connector frame path at the start of the first exterior arc: the
left edge of the first transport square. -/
def connectorPath₀ :
    Path (M.before₁FrameLoop M.before₁Cut₀) (M.afterFrameLoop M.afterCut₀) :=
  { toContinuousMap := ⟨fun s => M.transport₁ (s, 0), by fun_prop⟩
    source' := (M.transport₁_before 0).trans (Path.source _)
    target' := (M.transport₁_after 0).trans (Path.source _) }

/-- The connector frame path at the end of the first exterior arc: the
right edge of the first transport square. -/
def connectorPath₁ :
    Path (M.before₁FrameLoop M.before₁Cut₁) (M.afterFrameLoop M.afterCut₁) :=
  { toContinuousMap := ⟨fun s => M.transport₁ (s, 1), by fun_prop⟩
    source' := (M.transport₁_before 1).trans (Path.target _)
    target' := (M.transport₁_after 1).trans (Path.target _) }

/-- The connector frame path at the start of the second exterior arc: the
left edge of the second transport square. -/
def connectorPath₂ :
    Path (M.before₂FrameLoop M.before₂Cut₀) (M.afterFrameLoop M.afterCut₂) :=
  { toContinuousMap := ⟨fun s => M.transport₂ (s, 0), by fun_prop⟩
    source' := (M.transport₂_before 0).trans (Path.source _)
    target' := (M.transport₂_after 0).trans (Path.source _) }

/-- The connector frame path at the end of the second exterior arc: the
right edge of the second transport square. -/
def connectorPath₃ :
    Path (M.before₂FrameLoop M.before₂Cut₁) (M.afterFrameLoop M.afterCut₃) :=
  { toContinuousMap := ⟨fun s => M.transport₂ (s, 1), by fun_prop⟩
    source' := (M.transport₂_before 1).trans (Path.target _)
    target' := (M.transport₂_after 1).trans (Path.target _) }

/-- **The band comparison loop** of a marking datum: reversed before-local
arc, connector, after band arc, connector, reversed before-local arc,
connector, after band arc, connector.  Its class is the single local input
left open by `toSpliceData`; geometrically it is the frame loop around the
boundary of the saddle band, which encircles the critical point exactly
once, so its stable class is `1` by the `SO(2)` half-twist computation of
Pontryagin's Theorem 20. -/
def bandComparisonLoop :
    Path (M.before₁FrameLoop M.before₁Cut₀)
      (M.before₁FrameLoop M.before₁Cut₀) :=
  ((M.beforeLocalPath₁.symm.trans M.connectorPath₁).trans
      (M.afterBandPath₁.trans M.connectorPath₂.symm)).trans
    ((M.beforeLocalPath₂.symm.trans M.connectorPath₃).trans
      (M.afterBandPath₂.trans M.connectorPath₀.symm))

/-- **The splice datum from a marking datum and its band class.**  All
class-decomposition fields follow from the loop-cut calculus and the
committed orbit-class bridge; the exterior transports follow from the
square transport lemma; `band_class` is the hypothesis. -/
def toSpliceData (hband : pathLoopClassZ2 M.bandComparisonLoop = 1) :
    SaddleFrameBandSpliceData Vbefore Vafter O₁ O₂ Ohat where
  afterMark₀ := M.afterFrameLoop M.afterCut₀
  afterMark₁ := M.afterFrameLoop M.afterCut₁
  afterMark₂ := M.afterFrameLoop M.afterCut₂
  afterMark₃ := M.afterFrameLoop M.afterCut₃
  beforeMark₀ := M.before₁FrameLoop M.before₁Cut₀
  beforeMark₁ := M.before₁FrameLoop M.before₁Cut₁
  beforeMark₂ := M.before₂FrameLoop M.before₂Cut₀
  beforeMark₃ := M.before₂FrameLoop M.before₂Cut₁
  afterExterior₁ := M.afterExteriorPath₁
  afterBand₁ := M.afterBandPath₁
  afterExterior₂ := M.afterExteriorPath₂
  afterBand₂ := M.afterBandPath₂
  beforeExterior₁ := M.beforeExteriorPath₁
  beforeLocal₁ := M.beforeLocalPath₁
  beforeExterior₂ := M.beforeExteriorPath₂
  beforeLocal₂ := M.beforeLocalPath₂
  connector₀ := M.connectorPath₀
  connector₁ := M.connectorPath₁
  connector₂ := M.connectorPath₂
  connector₃ := M.connectorPath₃
  after_class := by
    rw [← M.afterParam.pathLoopClassZ2_framePath_of_orbit Ohat
      M.afterParam_orbit]
    exact (pathLoopClassZ2_cut_chain_wrap M.afterFrameLoop
      M.afterCut₀ M.afterCut₁ M.afterCut₂ M.afterCut₃).symm
  before₁_class := by
    rw [← M.before₁Param.pathLoopClassZ2_framePath_of_orbit O₁
      M.before₁Param_orbit]
    exact (pathLoopClassZ2_cut_wrap M.before₁FrameLoop
      M.before₁Cut₀ M.before₁Cut₁).symm
  before₂_class := by
    rw [← M.before₂Param.pathLoopClassZ2_framePath_of_orbit O₂
      M.before₂Param_orbit]
    exact (pathLoopClassZ2_cut_wrap M.before₂FrameLoop
      M.before₂Cut₀ M.before₂Cut₁).symm
  exterior₁_transport :=
    homotopic_of_square M.transport₁ M.beforeExteriorPath₁
      M.afterExteriorPath₁ M.connectorPath₀ M.connectorPath₁
      M.transport₁_before M.transport₁_after
      (fun _ => rfl) (fun _ => rfl)
  exterior₂_transport :=
    homotopic_of_square M.transport₂ M.beforeExteriorPath₂
      M.afterExteriorPath₂ M.connectorPath₂ M.connectorPath₃
      M.transport₂_before M.transport₂_after
      (fun _ => rfl) (fun _ => rfl)
  band_class := hband

end SaddleFrameBandMarkingData

/-- **The per-event constructor.**  Everything in
`SaddleFrameBandSpliceData` except `band_class`, packaged: a marking datum
plus the single local band-class input yields the full splice datum. -/
def saddleFrameBandSpliceData_of_bandClass
    {Xbefore Xafter : FramedLevelSet n}
    {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (hband : pathLoopClassZ2 M.bandComparisonLoop = 1) :
    SaddleFrameBandSpliceData Vbefore Vafter O₁ O₂ Ohat :=
  M.toSpliceData hband

/-! ## The chronological specializations -/

variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- Band marking data on the three actual chronological merge orbits. -/
abbrev ChronologicalSaddleMergeBandMarking
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :=
  SaddleFrameBandMarkingData
    (D.chronologicalBeforeField t ht)
    (D.chronologicalAfterField t ht)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .negative)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .positive)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .negative)

/-- Band marking data on the three actual chronological split orbits, read
from the two-component positive side. -/
abbrev ChronologicalSaddleSplitBandMarking
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :=
  SaddleFrameBandMarkingData
    (D.chronologicalAfterField t ht)
    (D.chronologicalBeforeField t ht)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .negative)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .positive)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .negative)

/-- The per-event merge splice datum from a marking and its band class. -/
def chronologicalSaddleMergeFrameBandData_of_bandClass
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (M : D.ChronologicalSaddleMergeBandMarking t ht hindex)
    (hband : pathLoopClassZ2 M.bandComparisonLoop = 1) :
    D.ChronologicalSaddleMergeFrameBandData t ht hindex :=
  M.toSpliceData hband

/-- The per-event split splice datum from a marking and its band class. -/
def chronologicalSaddleSplitFrameBandData_of_bandClass
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (M : D.ChronologicalSaddleSplitBandMarking t ht hindex)
    (hband : pathLoopClassZ2 M.bandComparisonLoop = 1) :
    D.ChronologicalSaddleSplitFrameBandData t ht hindex :=
  M.toSpliceData hband

end ValueSeparatedSignedMorsePackage

/-! ## The family-level assembly -/

/-- **The residual family input.**  Per chronological saddle event and
conditionally on the topology side, a band marking datum whose band
comparison loop has stable class `1`.  The marking datum carries the
decomposition and transport geometry; the class equation is the local
winding computation. -/
abbrev ProductionMorseSaddleBandMarkingClassInputs (a : ℕ) :=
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
          pathLoopClassZ2 M.bandComparisonLoop = 1) ∧
      (D.ChronologicalSaddleSplitTopology t ht hindex →
        ∃ M : D.ChronologicalSaddleSplitBandMarking t ht hindex,
          pathLoopClassZ2 M.bandComparisonLoop = 1)

/-- **Family assembly.**  A family of per-event band markings with unit
band class resolves the committed band-splice family residual. -/
theorem productionMorseSaddleFrameBandInputs_of_bandClassFamily
    {a : ℕ} (K : ProductionMorseSaddleBandMarkingClassInputs a) :
    ProductionMorseSaddleFrameBandInputs a := by
  intro X Y S T C D t ht hpositive hindex
  obtain ⟨hmerge, hsplit⟩ := K C D t ht hpositive hindex
  refine ⟨fun Htop => ?_, fun Htop => ?_⟩
  · obtain ⟨M, hband⟩ := hmerge Htop
    exact ⟨M.toSpliceData hband⟩
  · obtain ⟨M, hband⟩ := hsplit Htop
    exact ⟨M.toSpliceData hband⟩

/-- Capstone wiring: per-event band markings with unit band class feed the
committed topology frame supplies. -/
theorem productionMorseSaddleTopologyFrameSupplies_of_bandClassFamily
    {a : ℕ} (K : ProductionMorseSaddleBandMarkingClassInputs a) :
    ProductionMorseSaddleTopologyFrameSupplies a :=
  productionMorseSaddleTopologyFrameSupplies_of_frameBandInputs
    (productionMorseSaddleFrameBandInputs_of_bandClassFamily K)

/-- Capstone wiring: band markings with unit band class plus a pairing
family feed the final production saddle frontier. -/
theorem productionMorseSaddleSupplies_of_bandClassFamily
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (K : ProductionMorseSaddleBandMarkingClassInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_frameBandInputs KA
    (productionMorseSaddleFrameBandInputs_of_bandClassFamily K)

end Submission
