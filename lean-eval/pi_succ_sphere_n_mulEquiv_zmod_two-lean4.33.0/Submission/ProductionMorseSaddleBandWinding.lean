import Submission.ProductionMorseSaddleFrameSpliceSupply
import Submission.MorseEvents

/-!
# The saddle band comparison winding (the Theorem 20 half-twist)

`Submission.ProductionMorseSaddleFrameSpliceSupply` reduces the committed
saddle frame residual to `SaddleFrameBandSpliceData`, whose single genuinely
local field `band_class` asserts that the *band comparison loop*

`L₁⁻¹ ∙ c₁ ∙ B₁ ∙ c₂⁻¹ ∙ L₂⁻¹ ∙ c₃ ∙ B₂ ∙ c₀⁻¹`

has stable class `1`.  This is Pontryagin's Theorem 20 half-twist: each
crossing of the saddle band turns the two-frame by a half-turn in the local
`SO(2)` block, and the closed comparison loop encircles the critical point
exactly once, realizing the generator of `π₁(SO(m)) ≅ ℤ/2`.

This file computes that class in the standard embedded saddle model and
packages the computation as a calibrated adapter for the `band_class` field.

* **Chart-conjugated `SO(2)`-block calculus.**  `so2Point` is the standard
  block rotation as a point of `SOGroup m`, and `so2Coset U V a = U · R(a) · V`
  its transport by fixed chart frames.  The core evaluator
  `pathLoopClassZ2_so2Coset` computes the class of any loop path whose
  values stay in one chart coset and admit a continuous angle lift: the
  class is the winding of the lift mod `2`.  The proof reduces the
  right-translation basepoint correction to a constant conjugation
  (`conjLoop_homotopic`) of the standard block loop and evaluates by
  `loopClassZ2_so2_winding`.  `pathLoopClassZ2_so2Coset_eq_one` is the
  odd-winding specialization; `pathLoopClassZ2_of_so2AngleLoop` is the
  `SO2AngleLoop` phrasing.

* **The band-shaped realization.**  `SaddleBandWindingRealization` records,
  for the eight constituent arcs of the committed band comparison loop, one
  pair of chart frames, eight matching continuous angle lifts, and a single
  odd total winding.  `SaddleBandWindingRealization.band_class_eq` concludes
  the literal `band_class` equation of `SaddleFrameBandSpliceData`, and
  `SaddleFrameBandSpliceData.ofWindingRealization` assembles a complete
  splice datum from the decomposition/transport fields (produced by the
  parallel decomposition construction) plus one realization.

* **The standard model instance.**  In the model chart the frame along the
  level curves of the saddle `u₀·u₁` is `SO(2)`-block concentrated: at
  circle position `θ` the formula-(13) frame unit is `(cos θ, −sin θ)`
  (`modelFrameUnit_saddle_circle`), i.e. block angle `−θ`, and the formula
  is radially invariant, so the frame is constant along the connector flow
  lines while each of the four hyperbola arcs contributes one quarter turn
  (`saddleQuarterIncrement`).  The closed eight-piece ledger is one full
  turn of the block angle.  `standardModelSaddleBandRealization` realizes
  exactly this ledger with affine angle segments (total winding `−1`, odd),
  transported by arbitrary chart frames `U`, `V`, and
  `standardModelBandLoop_class_eq_one` is the resulting model half-twist
  computation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open scoped unitInterval

namespace Submission

variable {m : ℕ}

/-! ## The `SO(2)`-block point map and chart cosets -/

/-- The standard `(e₀, e₁)`-block rotation by angle `a` as a point of
`SOGroup m`. -/
def so2Point (m : ℕ) (a : ℝ) : SOGroup m :=
  ⟨rotBlock m a, rotBlock_mem m a⟩

theorem continuous_so2Point (m : ℕ) : Continuous (so2Point m) :=
  Continuous.subtype_mk (continuous_rotBlock m) _

@[simp] theorem so2Loop_apply_eq_so2Point (θ : C(I, ℝ)) (t : I) :
    so2Loop m θ t = so2Point m (θ t) := rfl

theorem so2Point_add (a b : ℝ) :
    so2Point m (a + b) = so2Point m a * so2Point m b :=
  Subtype.ext (rotBlock_add m a b)

theorem so2Point_int_two_pi (k : ℤ) :
    so2Point m (2 * Real.pi * k) = (1 : SOGroup m) :=
  Subtype.ext (rotBlock_int_two_pi m k)

theorem so2Point_periodic (a : ℝ) (k : ℤ) :
    so2Point m (a + 2 * Real.pi * k) = so2Point m a := by
  rw [so2Point_add, so2Point_int_two_pi, mul_one]

/-- The chart-transported block rotation `U · R(a) · V`: the value of the
model frame at block angle `a`, read through the fixed frames `U`, `V` of
the embedded chart identification. -/
def so2Coset (U V : SOGroup m) (a : ℝ) : SOGroup m :=
  U * so2Point m a * V

theorem continuous_so2Coset (U V : SOGroup m) :
    Continuous (so2Coset U V) :=
  (continuous_const.mul (continuous_so2Point m)).mul continuous_const

theorem so2Coset_periodic (U V : SOGroup m) (a : ℝ) (k : ℤ) :
    so2Coset U V (a + 2 * Real.pi * k) = so2Coset U V a := by
  unfold so2Coset
  rw [so2Point_periodic]

theorem so2Coset_zero_eq_neg_two_pi (U V : SOGroup m) :
    so2Coset U V 0 = so2Coset U V (-(2 * Real.pi)) := by
  have h := so2Coset_periodic U V 0 (-1)
  have harg : (0 : ℝ) + 2 * Real.pi * ((-1 : ℤ) : ℝ) = -(2 * Real.pi) := by
    push_cast
    ring
  rw [harg] at h
  exact h.symm

/-! ## The winding evaluator for chart-coset loop paths -/

/-- An odd integer reduces to `1` in `ZMod 2`. -/
theorem intCast_zmod_two_of_odd {k : ℤ} (hk : Odd k) : (k : ZMod 2) = 1 := by
  obtain ⟨j, rfl⟩ := hk
  have hcast : ((2 * j + 1 : ℤ) : ZMod 2) = 2 * (j : ZMod 2) + 1 := by
    push_cast
    ring
  rw [hcast, show (2 : ZMod 2) = 0 from by decide, zero_mul, zero_add]

/-- **Chart-conjugated winding evaluation.**  A loop path in `SOGroup m`
whose values stay in one chart coset `U · SO(2) · V` and admit a continuous
angle lift of winding `k` has stable class `k mod 2`.  This is the local
`SO(2)`-block computation of Pontryagin's Theorem 20, transported by the
chart frames. -/
theorem pathLoopClassZ2_so2Coset (hm : 3 ≤ m) {x : SOGroup m}
    (α : Path x x) (U V : SOGroup m) (θ : C(I, ℝ)) (k : ℤ)
    (hθ : θ 1 = θ 0 + 2 * Real.pi * k)
    (hα : ∀ t : I, α t = so2Coset U V (θ t)) :
    pathLoopClassZ2 α = (k : ZMod 2) := by
  set γ : C(I, SOGroup m) :=
    ⟨fun t => so2Coset U V (θ t),
      (continuous_so2Coset U V).comp θ.continuous⟩ with hγdef
  have hγcl : γ 0 = γ 1 := by
    show so2Coset U V (θ 0) = so2Coset U V (θ 1)
    rw [hθ, so2Coset_periodic]
  have hso2cl : so2Loop m θ 0 = so2Loop m θ 1 := so2Loop_closed m θ k hθ
  have hfun : α.toContinuousMap = γ := ContinuousMap.ext fun t => hα t
  have hstep : pathLoopClassZ2 α = loopClassZ2 γ hγcl := by
    unfold pathLoopClassZ2
    exact loopClassZ2_congr_fun (pathLoop_closed α) hγcl hfun
  have hfree : freeToBased γ hγcl
      = conjLoop U (freeToBased (so2Loop m θ) hso2cl) := by
    apply Path.ext
    funext t
    show U * so2Point m (θ t) * V * (U * so2Point m (θ 0) * V)⁻¹
      = U * (so2Point m (θ t) * (so2Point m (θ 0))⁻¹) * U⁻¹
    group
  calc
    pathLoopClassZ2 α = loopClassZ2 γ hγcl := hstep
    _ = basedClassZ2 (conjLoop U (freeToBased (so2Loop m θ) hso2cl)) := by
      unfold loopClassZ2
      rw [hfree]
    _ = basedClassZ2 (freeToBased (so2Loop m θ) hso2cl) :=
      basedClassZ2_homotopic (conjLoop_homotopic U _)
    _ = loopClassZ2 (so2Loop m θ) hso2cl := rfl
    _ = (k : ZMod 2) := loopClassZ2_so2_winding hm θ k hθ hso2cl

/-- Odd-winding specialization: the half-twist count.  Two half-turn band
crossings make one full turn, so the winding is odd and the class is `1`. -/
theorem pathLoopClassZ2_so2Coset_eq_one (hm : 3 ≤ m) {x : SOGroup m}
    (α : Path x x) (U V : SOGroup m) (θ : C(I, ℝ)) (k : ℤ)
    (hθ : θ 1 = θ 0 + 2 * Real.pi * k) (hk : Odd k)
    (hα : ∀ t : I, α t = so2Coset U V (θ t)) :
    pathLoopClassZ2 α = 1 := by
  rw [pathLoopClassZ2_so2Coset hm α U V θ k hθ hα]
  exact intCast_zmod_two_of_odd hk

/-- The `SO2AngleLoop` phrasing of the evaluator: a loop path that is the
`U·—·V` chart transport of the frame of an angle-lifted `SO(2)` loop has the
class of its winding. -/
theorem pathLoopClassZ2_of_so2AngleLoop (hm : 3 ≤ m) {x : SOGroup m}
    (α : Path x x) (U V : SOGroup m) (L : SO2AngleLoop)
    (hα : ∀ t : I, α t = U * L.frame m t * V) :
    pathLoopClassZ2 α = (L.winding : ZMod 2) :=
  pathLoopClassZ2_so2Coset hm α U V L.angle L.winding L.angle_closed hα

/-- Homotopy transport of the class-one conclusion. -/
theorem pathLoopClassZ2_eq_one_of_homotopic {x : SOGroup m}
    {α β : Path x x} (h : α.Homotopic β)
    (hβ : pathLoopClassZ2 β = 1) : pathLoopClassZ2 α = 1 := by
  rw [pathLoopClassZ2_congr h, hβ]

/-- Chart transport of the class: a loop path homotopic to the conjugate of
a model loop by any connecting path (for instance the frame path of the
embedded chart identification) has the class of the model loop. -/
theorem pathLoopClassZ2_eq_of_homotopic_conj {x y : SOGroup m}
    {α : Path x x} (c : Path x y) (β : Path y y)
    (h : α.Homotopic ((c.trans β).trans c.symm)) :
    pathLoopClassZ2 α = pathLoopClassZ2 β := by
  rw [pathLoopClassZ2_congr h]
  exact pathLoopClassZ2_conj c β

/-! ## Angle-lift transport of paths -/

/-- The chart-coset path induced by a real angle path. -/
def so2CosetPath (U V : SOGroup m) {a b : ℝ} (θ : Path a b) :
    Path (so2Coset U V a) (so2Coset U V b) :=
  θ.map (continuous_so2Coset U V)

@[simp] theorem so2CosetPath_apply (U V : SOGroup m) {a b : ℝ}
    (θ : Path a b) (t : I) :
    so2CosetPath U V θ t = so2Coset U V (θ t) := rfl

/-- Pointwise lifts through a fixed map are preserved by concatenation:
the concatenation of two lifted paths is the lift of the concatenated
angle paths, with the same parametrization. -/
theorem trans_lift {X : Type*} [TopologicalSpace X] (f : ℝ → X)
    {x y z : X} {a b c : ℝ}
    {p : Path x y} {q : Path y z} {u : Path a b} {v : Path b c}
    (hp : ∀ t : I, p t = f (u t)) (hq : ∀ t : I, q t = f (v t)) :
    ∀ t : I, (p.trans q) t = f ((u.trans v) t) := by
  intro t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · exact hp _
  · exact hq _

/-- Pointwise lifts are preserved by reversal. -/
theorem symm_lift {X : Type*} [TopologicalSpace X] (f : ℝ → X)
    {x y : X} {a b : ℝ} {p : Path x y} {u : Path a b}
    (hp : ∀ t : I, p t = f (u t)) :
    ∀ t : I, p.symm t = f (u.symm t) :=
  fun t => hp (unitInterval.symm t)

/-! ## The band comparison winding realization -/

/-- **Band winding realization.**  The complete local record behind the
`band_class` field of `SaddleFrameBandSpliceData`: one pair of chart frames
identifying the standard embedded saddle model, and, for each of the eight
constituent arcs of the band comparison loop

`L₁⁻¹ ∙ c₁ ∙ B₁ ∙ c₂⁻¹ ∙ L₂⁻¹ ∙ c₃ ∙ B₂ ∙ c₀⁻¹`,

a continuous angle lift into the chart coset `U · SO(2) · V`, consecutive
lifts sharing endpoints, together with the single integer fact that the
closed angle ledger winds an odd number of times.  In the standard model
the two band crossings `B₁`, `B₂` each contribute a half-turn and the local
and connector arcs close the ledger, so the winding is `±1`; the structure
accepts any realization with odd winding. -/
structure SaddleBandWindingRealization
    {afterMark₀ afterMark₁ afterMark₂ afterMark₃
      beforeMark₀ beforeMark₁ beforeMark₂ beforeMark₃ : SOGroup m}
    (beforeLocal₁ : Path beforeMark₁ beforeMark₀)
    (beforeLocal₂ : Path beforeMark₃ beforeMark₂)
    (afterBand₁ : Path afterMark₁ afterMark₂)
    (afterBand₂ : Path afterMark₃ afterMark₀)
    (connector₀ : Path beforeMark₀ afterMark₀)
    (connector₁ : Path beforeMark₁ afterMark₁)
    (connector₂ : Path beforeMark₂ afterMark₂)
    (connector₃ : Path beforeMark₃ afterMark₃) where
  chartLeft : SOGroup m
  chartRight : SOGroup m
  angleMark₀ : ℝ
  angleMark₁ : ℝ
  angleMark₂ : ℝ
  angleMark₃ : ℝ
  angleMark₄ : ℝ
  angleMark₅ : ℝ
  angleMark₆ : ℝ
  angleMark₇ : ℝ
  angleMark₈ : ℝ
  angleLocal₁ : Path angleMark₀ angleMark₁
  angleConnector₁ : Path angleMark₁ angleMark₂
  angleBand₁ : Path angleMark₂ angleMark₃
  angleConnector₂ : Path angleMark₃ angleMark₄
  angleLocal₂ : Path angleMark₄ angleMark₅
  angleConnector₃ : Path angleMark₅ angleMark₆
  angleBand₂ : Path angleMark₆ angleMark₇
  angleConnector₀ : Path angleMark₇ angleMark₈
  winding : ℤ
  winding_odd : Odd winding
  winding_closed : angleMark₈ = angleMark₀ + 2 * Real.pi * winding
  local₁_lift : ∀ t : I,
    beforeLocal₁.symm t = so2Coset chartLeft chartRight (angleLocal₁ t)
  connector₁_lift : ∀ t : I,
    connector₁ t = so2Coset chartLeft chartRight (angleConnector₁ t)
  band₁_lift : ∀ t : I,
    afterBand₁ t = so2Coset chartLeft chartRight (angleBand₁ t)
  connector₂_lift : ∀ t : I,
    connector₂.symm t = so2Coset chartLeft chartRight (angleConnector₂ t)
  local₂_lift : ∀ t : I,
    beforeLocal₂.symm t = so2Coset chartLeft chartRight (angleLocal₂ t)
  connector₃_lift : ∀ t : I,
    connector₃ t = so2Coset chartLeft chartRight (angleConnector₃ t)
  band₂_lift : ∀ t : I,
    afterBand₂ t = so2Coset chartLeft chartRight (angleBand₂ t)
  connector₀_lift : ∀ t : I,
    connector₀.symm t = so2Coset chartLeft chartRight (angleConnector₀ t)

/-- **The Theorem 20 half-twist.**  The band comparison loop of any band
winding realization has stable class `1`.  The statement is literally the
`band_class` field of `SaddleFrameBandSpliceData`. -/
theorem SaddleBandWindingRealization.band_class_eq
    {afterMark₀ afterMark₁ afterMark₂ afterMark₃
      beforeMark₀ beforeMark₁ beforeMark₂ beforeMark₃ : SOGroup m}
    {beforeLocal₁ : Path beforeMark₁ beforeMark₀}
    {beforeLocal₂ : Path beforeMark₃ beforeMark₂}
    {afterBand₁ : Path afterMark₁ afterMark₂}
    {afterBand₂ : Path afterMark₃ afterMark₀}
    {connector₀ : Path beforeMark₀ afterMark₀}
    {connector₁ : Path beforeMark₁ afterMark₁}
    {connector₂ : Path beforeMark₂ afterMark₂}
    {connector₃ : Path beforeMark₃ afterMark₃}
    (R : SaddleBandWindingRealization beforeLocal₁ beforeLocal₂
      afterBand₁ afterBand₂ connector₀ connector₁ connector₂ connector₃)
    (hm : 3 ≤ m) :
    pathLoopClassZ2
      (((beforeLocal₁.symm.trans connector₁).trans
          (afterBand₁.trans connector₂.symm)).trans
        ((beforeLocal₂.symm.trans connector₃).trans
          (afterBand₂.trans connector₀.symm))) = 1 := by
  set Θ : Path R.angleMark₀ R.angleMark₈ :=
    ((R.angleLocal₁.trans R.angleConnector₁).trans
        (R.angleBand₁.trans R.angleConnector₂)).trans
      ((R.angleLocal₂.trans R.angleConnector₃).trans
        (R.angleBand₂.trans R.angleConnector₀)) with hΘ
  have hA : ∀ t : I, (beforeLocal₁.symm.trans connector₁) t
      = so2Coset R.chartLeft R.chartRight
          ((R.angleLocal₁.trans R.angleConnector₁) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight)
      R.local₁_lift R.connector₁_lift
  have hB : ∀ t : I, (afterBand₁.trans connector₂.symm) t
      = so2Coset R.chartLeft R.chartRight
          ((R.angleBand₁.trans R.angleConnector₂) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight)
      R.band₁_lift R.connector₂_lift
  have hC : ∀ t : I, (beforeLocal₂.symm.trans connector₃) t
      = so2Coset R.chartLeft R.chartRight
          ((R.angleLocal₂.trans R.angleConnector₃) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight)
      R.local₂_lift R.connector₃_lift
  have hD : ∀ t : I, (afterBand₂.trans connector₀.symm) t
      = so2Coset R.chartLeft R.chartRight
          ((R.angleBand₂.trans R.angleConnector₀) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight)
      R.band₂_lift R.connector₀_lift
  have hAB : ∀ t : I,
      ((beforeLocal₁.symm.trans connector₁).trans
        (afterBand₁.trans connector₂.symm)) t
      = so2Coset R.chartLeft R.chartRight
          (((R.angleLocal₁.trans R.angleConnector₁).trans
            (R.angleBand₁.trans R.angleConnector₂)) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight) hA hB
  have hCD : ∀ t : I,
      ((beforeLocal₂.symm.trans connector₃).trans
        (afterBand₂.trans connector₀.symm)) t
      = so2Coset R.chartLeft R.chartRight
          (((R.angleLocal₂.trans R.angleConnector₃).trans
            (R.angleBand₂.trans R.angleConnector₀)) t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight) hC hD
  have hloop : ∀ t : I,
      (((beforeLocal₁.symm.trans connector₁).trans
          (afterBand₁.trans connector₂.symm)).trans
        ((beforeLocal₂.symm.trans connector₃).trans
          (afterBand₂.trans connector₀.symm))) t
      = so2Coset R.chartLeft R.chartRight (Θ t) :=
    trans_lift (so2Coset R.chartLeft R.chartRight) hAB hCD
  have hθ : Θ.toContinuousMap 1 = Θ.toContinuousMap 0
      + 2 * Real.pi * (R.winding : ℝ) := by
    show Θ 1 = Θ 0 + 2 * Real.pi * (R.winding : ℝ)
    rw [Θ.target, Θ.source]
    exact R.winding_closed
  exact pathLoopClassZ2_so2Coset_eq_one hm _ R.chartLeft R.chartRight
    Θ.toContinuousMap R.winding hθ R.winding_odd hloop

/-- **Homotopy-tolerant band adapter.**  The `band_class` equation for the
committed arcs follows from a band winding realization on any system of
model arcs sharing the same eight marks, once each committed arc is
path-homotopic to its model arc.  This is the form to use when the chart
identification produces the coset angle lifts only after a rel-endpoints
deformation of the actual frame arcs. -/
theorem SaddleBandWindingRealization.band_class_eq_of_arc_homotopies
    {afterMark₀ afterMark₁ afterMark₂ afterMark₃
      beforeMark₀ beforeMark₁ beforeMark₂ beforeMark₃ : SOGroup m}
    {beforeLocal₁ mL₁ : Path beforeMark₁ beforeMark₀}
    {beforeLocal₂ mL₂ : Path beforeMark₃ beforeMark₂}
    {afterBand₁ mB₁ : Path afterMark₁ afterMark₂}
    {afterBand₂ mB₂ : Path afterMark₃ afterMark₀}
    {connector₀ mc₀ : Path beforeMark₀ afterMark₀}
    {connector₁ mc₁ : Path beforeMark₁ afterMark₁}
    {connector₂ mc₂ : Path beforeMark₂ afterMark₂}
    {connector₃ mc₃ : Path beforeMark₃ afterMark₃}
    (R : SaddleBandWindingRealization mL₁ mL₂ mB₁ mB₂ mc₀ mc₁ mc₂ mc₃)
    (hm : 3 ≤ m)
    (hL₁ : beforeLocal₁.Homotopic mL₁)
    (hL₂ : beforeLocal₂.Homotopic mL₂)
    (hB₁ : afterBand₁.Homotopic mB₁)
    (hB₂ : afterBand₂.Homotopic mB₂)
    (hc₀ : connector₀.Homotopic mc₀)
    (hc₁ : connector₁.Homotopic mc₁)
    (hc₂ : connector₂.Homotopic mc₂)
    (hc₃ : connector₃.Homotopic mc₃) :
    pathLoopClassZ2
      (((beforeLocal₁.symm.trans connector₁).trans
          (afterBand₁.trans connector₂.symm)).trans
        ((beforeLocal₂.symm.trans connector₃).trans
          (afterBand₂.trans connector₀.symm))) = 1 := by
  have hloop :
      (((beforeLocal₁.symm.trans connector₁).trans
          (afterBand₁.trans connector₂.symm)).trans
        ((beforeLocal₂.symm.trans connector₃).trans
          (afterBand₂.trans connector₀.symm))).Homotopic
      (((mL₁.symm.trans mc₁).trans (mB₁.trans mc₂.symm)).trans
        ((mL₂.symm.trans mc₃).trans (mB₂.trans mc₀.symm))) :=
    Path.Homotopic.hcomp
      (Path.Homotopic.hcomp (Path.Homotopic.hcomp hL₁.symm₂ hc₁)
        (Path.Homotopic.hcomp hB₁ hc₂.symm₂))
      (Path.Homotopic.hcomp (Path.Homotopic.hcomp hL₂.symm₂ hc₃)
        (Path.Homotopic.hcomp hB₂ hc₀.symm₂))
  rw [pathLoopClassZ2_congr hloop]
  exact R.band_class_eq hm

/-- **Assembly adapter.**  A complete `SaddleFrameBandSpliceData` from the
decomposition and transport fields (the fiber-arc decomposition of the
three actual orbits and the exterior frame transport, produced by the
parallel construction) plus one band winding realization discharging the
local half-twist. -/
def SaddleFrameBandSpliceData.ofWindingRealization {n : ℕ}
    {Xbefore Xafter : FramedLevelSet n}
    {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    {afterMark₀ afterMark₁ afterMark₂ afterMark₃
      beforeMark₀ beforeMark₁ beforeMark₂ beforeMark₃ : SOGroup (n + 1)}
    (afterExterior₁ : Path afterMark₀ afterMark₁)
    (afterBand₁ : Path afterMark₁ afterMark₂)
    (afterExterior₂ : Path afterMark₂ afterMark₃)
    (afterBand₂ : Path afterMark₃ afterMark₀)
    (beforeExterior₁ : Path beforeMark₀ beforeMark₁)
    (beforeLocal₁ : Path beforeMark₁ beforeMark₀)
    (beforeExterior₂ : Path beforeMark₂ beforeMark₃)
    (beforeLocal₂ : Path beforeMark₃ beforeMark₂)
    (connector₀ : Path beforeMark₀ afterMark₀)
    (connector₁ : Path beforeMark₁ afterMark₁)
    (connector₂ : Path beforeMark₂ afterMark₂)
    (connector₃ : Path beforeMark₃ afterMark₃)
    (after_class : Vafter.orbitFrameClass Ohat =
      pathLoopClassZ2
        ((afterExterior₁.trans afterBand₁).trans
          (afterExterior₂.trans afterBand₂)))
    (before₁_class : Vbefore.orbitFrameClass O₁ =
      pathLoopClassZ2 (beforeExterior₁.trans beforeLocal₁))
    (before₂_class : Vbefore.orbitFrameClass O₂ =
      pathLoopClassZ2 (beforeExterior₂.trans beforeLocal₂))
    (exterior₁_transport : afterExterior₁.Homotopic
      ((connector₀.symm.trans beforeExterior₁).trans connector₁))
    (exterior₂_transport : afterExterior₂.Homotopic
      ((connector₂.symm.trans beforeExterior₂).trans connector₃))
    (R : SaddleBandWindingRealization beforeLocal₁ beforeLocal₂
      afterBand₁ afterBand₂ connector₀ connector₁ connector₂ connector₃) :
    SaddleFrameBandSpliceData Vbefore Vafter O₁ O₂ Ohat where
  afterMark₀ := afterMark₀
  afterMark₁ := afterMark₁
  afterMark₂ := afterMark₂
  afterMark₃ := afterMark₃
  beforeMark₀ := beforeMark₀
  beforeMark₁ := beforeMark₁
  beforeMark₂ := beforeMark₂
  beforeMark₃ := beforeMark₃
  afterExterior₁ := afterExterior₁
  afterBand₁ := afterBand₁
  afterExterior₂ := afterExterior₂
  afterBand₂ := afterBand₂
  beforeExterior₁ := beforeExterior₁
  beforeLocal₁ := beforeLocal₁
  beforeExterior₂ := beforeExterior₂
  beforeLocal₂ := beforeLocal₂
  connector₀ := connector₀
  connector₁ := connector₁
  connector₂ := connector₂
  connector₃ := connector₃
  after_class := after_class
  before₁_class := before₁_class
  before₂_class := before₂_class
  exterior₁_transport := exterior₁_transport
  exterior₂_transport := exterior₂_transport
  band_class := R.band_class_eq hn

/-! ## The standard model instance

The model saddle band ledger of formula (13): the frame angle is `−θ` at
circle position `θ` and radially constant, so the four arcs of the band
comparison loop are the four quarter turns of `saddleQuarterIncrement`
(traversed with the block angle decreasing), and the connectors are
angle-constant.  The affine realization below records exactly this ledger,
transported by arbitrary chart frames. -/

/-- The affine angle segment from `a` to `b`. -/
def segmentPath (a b : ℝ) : Path a b where
  toFun t := a + (t : ℝ) * (b - a)
  continuous_toFun :=
    continuous_const.add (continuous_subtype_val.mul continuous_const)
  source' := by
    show a + ((0 : I) : ℝ) * (b - a) = a
    rw [Set.Icc.coe_zero]
    ring
  target' := by
    show a + ((1 : I) : ℝ) * (b - a) = b
    rw [Set.Icc.coe_one]
    ring

/-- The standard model band winding realization: the four arcs are affine
quarter turns of the block angle (the four-quarter ledger of the model
saddle frame, with the angle decreasing as the loop encircles the critical
point once counterclockwise), the connectors are angle-constant (the model
frame is radially invariant along the flow lines), and the total winding is
`−1`. -/
def standardModelSaddleBandRealization (U V : SOGroup m) :
    SaddleBandWindingRealization
      ((so2CosetPath U V (segmentPath 0 (-(Real.pi / 2)))).symm)
      ((so2CosetPath U V
        (segmentPath (-Real.pi) (-(3 * Real.pi / 2)))).symm)
      (so2CosetPath U V (segmentPath (-(Real.pi / 2)) (-Real.pi)))
      ((so2CosetPath U V
          (segmentPath (-(3 * Real.pi / 2)) (-(2 * Real.pi)))).cast rfl
        (so2Coset_zero_eq_neg_two_pi U V))
      (Path.refl (so2Coset U V 0))
      (Path.refl (so2Coset U V (-(Real.pi / 2))))
      (Path.refl (so2Coset U V (-Real.pi)))
      (Path.refl (so2Coset U V (-(3 * Real.pi / 2)))) where
  chartLeft := U
  chartRight := V
  angleMark₀ := 0
  angleMark₁ := -(Real.pi / 2)
  angleMark₂ := -(Real.pi / 2)
  angleMark₃ := -Real.pi
  angleMark₄ := -Real.pi
  angleMark₅ := -(3 * Real.pi / 2)
  angleMark₆ := -(3 * Real.pi / 2)
  angleMark₇ := -(2 * Real.pi)
  angleMark₈ := -(2 * Real.pi)
  angleLocal₁ := segmentPath 0 (-(Real.pi / 2))
  angleConnector₁ := Path.refl (-(Real.pi / 2))
  angleBand₁ := segmentPath (-(Real.pi / 2)) (-Real.pi)
  angleConnector₂ := Path.refl (-Real.pi)
  angleLocal₂ := segmentPath (-Real.pi) (-(3 * Real.pi / 2))
  angleConnector₃ := Path.refl (-(3 * Real.pi / 2))
  angleBand₂ := segmentPath (-(3 * Real.pi / 2)) (-(2 * Real.pi))
  angleConnector₀ := Path.refl (-(2 * Real.pi))
  winding := -1
  winding_odd := ⟨-1, by norm_num⟩
  winding_closed := by
    show -(2 * Real.pi) = 0 + 2 * Real.pi * ((-1 : ℤ) : ℝ)
    push_cast
    ring
  local₁_lift := by
    intro t
    rw [Path.symm_symm]
    rfl
  connector₁_lift := fun _ => rfl
  band₁_lift := fun _ => rfl
  connector₂_lift := fun _ => rfl
  local₂_lift := by
    intro t
    rw [Path.symm_symm]
    rfl
  connector₃_lift := fun _ => rfl
  band₂_lift := fun _ => rfl
  connector₀_lift := fun _ => so2Coset_zero_eq_neg_two_pi U V

/-- The standard model band comparison loop: the eight-piece composite of
the standard model realization, based at the chart frame `U · R(0) · V`. -/
def standardModelBandLoop (U V : SOGroup m) :
    Path (so2Coset U V 0) (so2Coset U V 0) :=
  (((so2CosetPath U V (segmentPath 0 (-(Real.pi / 2)))).symm.symm.trans
      (Path.refl (so2Coset U V (-(Real.pi / 2))))).trans
    ((so2CosetPath U V (segmentPath (-(Real.pi / 2)) (-Real.pi))).trans
      (Path.refl (so2Coset U V (-Real.pi))).symm)).trans
    (((so2CosetPath U V
          (segmentPath (-Real.pi) (-(3 * Real.pi / 2)))).symm.symm.trans
        (Path.refl (so2Coset U V (-(3 * Real.pi / 2))))).trans
      (((so2CosetPath U V
            (segmentPath (-(3 * Real.pi / 2)) (-(2 * Real.pi)))).cast rfl
          (so2Coset_zero_eq_neg_two_pi U V)).trans
        (Path.refl (so2Coset U V 0)).symm))

/-- **The model half-twist computation**: the standard model band comparison
loop has stable class `1`, after transport by arbitrary chart frames. -/
theorem standardModelBandLoop_class_eq_one (hm : 3 ≤ m) (U V : SOGroup m) :
    pathLoopClassZ2 (standardModelBandLoop U V) = 1 :=
  (standardModelSaddleBandRealization U V).band_class_eq hm

end Submission
