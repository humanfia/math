import Submission.ProductionMorseSaddleFullChartPolarLift
import Submission.ProductionMorseSaddleChartBandExistence

/-!
# Assembling the band chart reading from its eight arcs

`SaddleFlowBandMarking.ambientBandCurve` is the explicit closed circuit

```
(((L₁ ∙ c₁) ∙ (B₁ ∙ c₂)) ∙ ((L₂ ∙ c₃) ∙ (B₂ ∙ c₀)))
```

of eight arcs of spatially regular ambient points: the two before-orbit
complementary arcs `L₁`, `L₂`, the two after-orbit complementary arcs `B₁`,
`B₂`, and the four critical-slab flow lines `c₀ … c₃` through the marked cuts.

A `FullChartWindingLoop` on it asks for *one* continuous chart reading of the
whole circuit with total angle increment `2 π`.  This file reduces that to
eight *independent* readings with matching endpoint data:

* `ChartReads M z w` — the polar path `w : Path p q` in `ℝ × ℝ` reads the
  ambient path `z` in the chart of `M`: its radius stays in `(0, M.radius)` and
  its chart image is `z` pointwise.  This is the exact analogue of
  `AmbientFrames` for chart readings, and carries the same calculus
  (`ChartReads.trans`, `.symm`, `.subpath`, `.cast`, `.loopWrap`).

* `chartReads_polarPath` — the way to *produce* a reading: from a nonvanishing
  chart map `η` of parameter norm `< M.radius` with `M.localPoint ∘ η = z`, the
  canonical polar lift `polarPath η` reads `z`.  So a piece of the circuit needs
  only a chart *membership*, not an angle: the angle is then the canonical one,
  and its endpoint values are what the ledger has to add up.

* `BandChartPolar` — the eight readings together with nine polar marks
  `p₀ … p₈`, the radius closing condition `p₈.1 = p₀.1` and the single turn
  `p₈.2 = p₀.2 + 2 π`.

* `BandChartPolar.toFullChartWindingLoop` — the assembly.  Since the polar
  paths are concatenated along the very same binary tree as the ambient arcs,
  no gluing on a closed cover is needed: `Path.trans` is the gluing.

Together with `FullChartWindingLoop.ofPolar` this removes both the canonical
logarithm and the seven-piece bookkeeping from the saddle band residual: what
remains is exactly eight chart placements and one angle ledger.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

variable {n : ℕ}

/-! ## Chart readings of ambient paths -/

section Reads

variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}

/-- **A polar chart reading of an ambient path.**  The path `w` of polar chart
coordinates has radius strictly between `0` and the event radius, and its chart
image is the ambient path `z` pointwise. -/
def ChartReads (M : StandardMorseEventAt (n := n) C center)
    {x y : ↥C.toLevelCobordismData.regularPoints} (z : Path x y)
    {p q : ℝ × ℝ} (w : Path p q) : Prop :=
  ∀ u : I, (0 < (w u).1 ∧ (w u).1 < M.radius) ∧
    M.localPoint (definiteCircleParam (w u).1 (w u).2) =
      ((z u : ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))

namespace ChartReads

variable {M : StandardMorseEventAt (n := n) C center}

theorem trans {x y z : ↥C.toLevelCobordismData.regularPoints}
    {p q r : ℝ × ℝ} {a : Path x y} {b : Path y z} {v : Path p q} {w : Path q r}
    (ha : ChartReads M a v) (hb : ChartReads M b w) :
    ChartReads M (a.trans b) (v.trans w) := by
  intro u
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact ha _
  · exact hb _

theorem symm {x y : ↥C.toLevelCobordismData.regularPoints} {p q : ℝ × ℝ}
    {a : Path x y} {v : Path p q} (ha : ChartReads M a v) :
    ChartReads M a.symm v.symm := fun u => ha _

theorem subpath {x y : ↥C.toLevelCobordismData.regularPoints} {p q : ℝ × ℝ}
    {a : Path x y} {v : Path p q} (ha : ChartReads M a v) (c₀ c₁ : I) :
    ChartReads M (a.subpath c₀ c₁) (v.subpath c₀ c₁) := fun u => ha _

theorem cast {x y x₂ y₂ : ↥C.toLevelCobordismData.regularPoints}
    {p q p₂ q₂ : ℝ × ℝ} {a : Path x y} {v : Path p q}
    (ha : ChartReads M a v) (hx : x₂ = x) (hy : y₂ = y) (hp : p₂ = p)
    (hq : q₂ = q) :
    ChartReads M (a.cast hx hy) (v.cast hp hq) := fun u => ha u

theorem castRight {x y : ↥C.toLevelCobordismData.regularPoints}
    {p q p₂ q₂ : ℝ × ℝ} {a : Path x y} {v : Path p q}
    (ha : ChartReads M a v) (hp : p₂ = p) (hq : q₂ = q) :
    ChartReads M a (v.cast hp hq) := fun u => ha u

theorem loopWrap {x : ↥C.toLevelCobordismData.regularPoints} {p : ℝ × ℝ}
    {a : Path x x} {v : Path p p} (ha : ChartReads M a v) (c₁ c₀ : I) :
    ChartReads M (Submission.loopWrap a c₁ c₀) (Submission.loopWrap v c₁ c₀) :=
  (ha.subpath c₁ 1).trans
    ((ha.subpath 0 c₀).cast (a.target.trans a.source.symm) rfl
      (v.target.trans v.source.symm) rfl)

/-- A wrapped reading whose polar path is not itself a loop: only the two
endpoint values of the polar path are prescribed. -/
theorem loopWrapRight {x : ↥C.toLevelCobordismData.regularPoints}
    {p₀ p₁ p₂ : ℝ × ℝ} {a : Path x x} {v : Path p₀ p₁} {w : Path p₁ p₂}
    (c₁ c₀ : I) (hv : ChartReads M (a.subpath c₁ 1) v)
    (hw : ChartReads M ((a.subpath 0 c₀).cast (a.target.trans a.source.symm)
      rfl) w) :
    ChartReads M (Submission.loopWrap a c₁ c₀) (v.trans w) :=
  hv.trans hw

end ChartReads

/-! ## Producing a reading from a chart map -/

/-- The canonical polar lift of a nonvanishing chart map, as a path of polar
coordinates. -/
def polarPath (η : C(I, EuclideanSpace ℝ (Fin 2))) (hη : ∀ u : I, η u ≠ 0) :
    Path ((chartRadius η 0, chartAngle η hη 0) : ℝ × ℝ)
      ((chartRadius η 1, chartAngle η hη 1) : ℝ × ℝ) where
  toFun u := (chartRadius η u, chartAngle η hη u)
  continuous_toFun :=
    (chartRadius η).continuous.prodMk (chartAngle η hη).continuous
  source' := rfl
  target' := rfl

@[simp] theorem polarPath_apply (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (hη : ∀ u : I, η u ≠ 0) (u : I) :
    polarPath η hη u = (chartRadius η u, chartAngle η hη u) := rfl

/-- **A chart placement is a chart reading.**  Only the membership of the arc
in the punctured event chart is needed; the angle is then the canonical
logarithm angle of the placement. -/
theorem chartReads_polarPath {M : StandardMorseEventAt (n := n) C center}
    {x y : ↥C.toLevelCobordismData.regularPoints} (z : Path x y)
    (η : C(I, EuclideanSpace ℝ (Fin 2))) (hη : ∀ u : I, η u ≠ 0)
    (hlt : ∀ u : I, ‖η u‖ < M.radius)
    (hchart : ∀ u : I, M.localPoint (η u) =
      ((z u : ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) :
    ChartReads M z (polarPath η hη) := by
  intro u
  refine ⟨⟨chartRadius_pos η hη u, hlt u⟩, ?_⟩
  show M.localPoint (definiteCircleParam (chartRadius η u) (chartAngle η hη u)) = _
  rw [definiteCircleParam_chartRadius_chartAngle η hη u]
  exact hchart u

end Reads

/-! ## The eight-arc chart datum of a saddle band -/

section Band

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

/-- **The eight-arc polar chart datum of a saddle band.**

Nine polar marks and eight polar arcs between consecutive marks, each reading
the corresponding arc of `SaddleFlowBandMarking.ambientBandLoop`, with the
radius closing up and the angle turning exactly once. -/
structure BandChartPolar (M : StandardMorseEventAt (n := n) C center)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) where
  /-- The polar mark at the start of the circuit. -/
  p₀ : ℝ × ℝ
  /-- The polar mark after the first before-orbit complementary arc. -/
  p₁ : ℝ × ℝ
  /-- The polar mark after the first connector. -/
  p₂ : ℝ × ℝ
  /-- The polar mark after the first after-orbit complementary arc. -/
  p₃ : ℝ × ℝ
  /-- The polar mark after the second connector. -/
  p₄ : ℝ × ℝ
  /-- The polar mark after the second before-orbit complementary arc. -/
  p₅ : ℝ × ℝ
  /-- The polar mark after the third connector. -/
  p₆ : ℝ × ℝ
  /-- The polar mark after the second after-orbit complementary arc. -/
  p₇ : ℝ × ℝ
  /-- The polar mark at the end of the circuit. -/
  p₈ : ℝ × ℝ
  /-- Polar arc along the first before-orbit complementary arc. -/
  arcLocal₁ : Path p₀ p₁
  /-- Polar arc along the first connector. -/
  arcConnector₁ : Path p₁ p₂
  /-- Polar arc along the first after-orbit complementary arc. -/
  arcBand₁ : Path p₂ p₃
  /-- Polar arc along the second connector, reversed. -/
  arcConnector₂ : Path p₃ p₄
  /-- Polar arc along the second before-orbit complementary arc. -/
  arcLocal₂ : Path p₄ p₅
  /-- Polar arc along the third connector. -/
  arcConnector₃ : Path p₅ p₆
  /-- Polar arc along the second after-orbit complementary arc. -/
  arcBand₂ : Path p₆ p₇
  /-- Polar arc along the fourth connector, reversed. -/
  arcConnector₀ : Path p₇ p₈
  reads_local₁ : ChartReads M
    (Submission.loopWrap F.ambientBefore₁Loop F.before₁Cut₁
      F.before₁Cut₀).symm arcLocal₁
  reads_connector₁ : ChartReads M F.ambientConnector₁ arcConnector₁
  reads_band₁ : ChartReads M
    (F.ambientAfterLoop.subpath F.afterCut₁ F.afterCut₂) arcBand₁
  reads_connector₂ : ChartReads M F.ambientConnector₂.symm arcConnector₂
  reads_local₂ : ChartReads M
    (Submission.loopWrap F.ambientBefore₂Loop F.before₂Cut₁
      F.before₂Cut₀).symm arcLocal₂
  reads_connector₃ : ChartReads M F.ambientConnector₃ arcConnector₃
  reads_band₂ : ChartReads M
    (Submission.loopWrap F.ambientAfterLoop F.afterCut₃ F.afterCut₀) arcBand₂
  reads_connector₀ : ChartReads M F.ambientConnector₀.symm arcConnector₀
  /-- The chart radius closes up. -/
  radius_closed : p₈.1 = p₀.1
  /-- The chart angle turns exactly once around the saddle centre. -/
  angle_turn : p₈.2 = p₀.2 + 2 * Real.pi

namespace BandChartPolar

variable {M : StandardMorseEventAt (n := n) C center}
variable {F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat}

/-- The concatenated polar path of the whole circuit. -/
def polarLoop (W : BandChartPolar M F) : Path W.p₀ W.p₈ :=
  ((W.arcLocal₁.trans W.arcConnector₁).trans
      (W.arcBand₁.trans W.arcConnector₂)).trans
    ((W.arcLocal₂.trans W.arcConnector₃).trans
      (W.arcBand₂.trans W.arcConnector₀))

theorem reads_polarLoop (W : BandChartPolar M F) :
    ChartReads M F.ambientBandLoop W.polarLoop :=
  ((W.reads_local₁.trans W.reads_connector₁).trans
      (W.reads_band₁.trans W.reads_connector₂)).trans
    ((W.reads_local₂.trans W.reads_connector₃).trans
      (W.reads_band₂.trans W.reads_connector₀))

/-- The chart radius of the circuit. -/
def radMap (W : BandChartPolar M F) : C(I, ℝ) where
  toFun u := (W.polarLoop u).1
  continuous_toFun := continuous_fst.comp W.polarLoop.continuous

/-- The chart angle of the circuit. -/
def angMap (W : BandChartPolar M F) : C(I, ℝ) where
  toFun u := (W.polarLoop u).2
  continuous_toFun := continuous_snd.comp W.polarLoop.continuous

/-- **The assembly.**  Eight chart readings with matching polar marks, a
closing radius and one full turn give a full-chart winding loop on the ambient
band boundary. -/
def toFullChartWindingLoop (W : BandChartPolar M F) :
    FullChartWindingLoop M F.ambientBandCurve := by
  have hall := W.reads_polarLoop
  refine FullChartWindingLoop.ofPolar (M := M) (z := F.ambientBandCurve)
    W.radMap W.angMap (fun u => (hall u).1.1) (fun u => (hall u).1.2)
    (fun u => (hall u).2) ?_ ?_
  · show (W.polarLoop 0).1 = (W.polarLoop 1).1
    rw [W.polarLoop.source, W.polarLoop.target, W.radius_closed]
  · show (W.polarLoop 1).2 = (W.polarLoop 0).2 + 2 * Real.pi
    rw [W.polarLoop.source, W.polarLoop.target, W.angle_turn]

end BandChartPolar

end Band

end Submission
