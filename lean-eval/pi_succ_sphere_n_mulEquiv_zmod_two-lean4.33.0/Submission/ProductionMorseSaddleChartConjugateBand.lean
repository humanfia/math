import Submission.ProductionMorseSaddleChartFrameBridge
import Submission.SOStableCompleteness

/-!
# The conjugate chart-coset band residual, and the exact cost of the
pointwise one

`ProductionMorseSaddleChartFrameBridge` reduced the saddle frontier to
`ProductionMorseSaddleChartCosetBandInputs`: per embedded saddle chart, a
band marking `B` on the three actual branch orbits whose band boundary
frame loop satisfies

  `∀ t, B.bandComparisonLoop t = so2Coset U V (θ t)`

*pointwise*, for one pair of chart frames `U`, `V` and one odd-winding
angle `θ`.  This file measures exactly what that pointwise demand costs and
supplies the residual that costs nothing more than the geometry actually
proves.

* **What the pointwise lift demands.**
  `SaddleFrameBandMarkingData.marks_mem_range_so2Coset_of_cosetBandLift`:
  a pointwise chart-coset lift forces *all eight* frame marks of the
  marking — the ambient Gram–Schmidt frames at the four before-cuts and the
  four after-cuts of the three actual branch orbits — to lie on the single
  circle `Set.range (so2Coset U V) ⊆ SOGroup (n + 1)`.  Nothing in
  `StandardMorseEventAt` or `EmbeddedShrink` normalizes the ambient frame:
  the chart standardizes the *time function* (`time_model`) and the
  parametrization is an arbitrary smooth embedding, so the frame marks are
  arbitrary points of `SOGroup (n + 1)` and there is no such circle in
  general.  The pointwise residual is therefore strictly stronger than the
  half-twist it was introduced to express.

* **The conjugate lift.**  `SaddleFrameBandMarkingData.ConjugateCosetBandLift`
  asks only that the band boundary frame loop be *path-homotopic to a
  conjugate* of a chart-coset loop of odd winding:

  `B.bandComparisonLoop ≃ (c ∙ so2CosetLoop U V k θ) ∙ c⁻¹`.

  This is the statement the geometry supplies: the band boundary loop is
  deformed onto the model quarter-turn ledger of
  `standardModelSaddleBandRealization`, it is not equal to it on the nose.

* **Exact calibration.**  `conjugateCosetBandLift_iff_splice`: on *every*
  marking the conjugate lift is equivalent to the Theorem 20 splice
  equation for the three orbits.  Neither stronger nor weaker.  The two
  directions use the universal calibration
  `SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop` and the
  completeness of the stable class `basedHomotopic_of_basedClassZ2_eq`.

* **Family level.**  `ProductionMorseSaddleChartConjugateCosetBandInputs` is
  the chart-local family, `..._of_chartCosetBandInputs` shows the committed
  pointwise family implies it, `..._of_chartFrameSpliceInputs` and
  `productionMorseSaddleChartFrameSpliceInputs_of_chartConjugateCosetBandInputs`
  show it is *interchangeable* with the committed chart-local frame splice
  residual, and `productionMorseSaddleSupplies_final_of_chartConjugateCosetBand`
  feeds the complete production saddle frontier from it.

The residual left by this file is therefore the committed
`ProductionMorseSaddleChartFrameSpliceInputs a` itself, in winding
clothing: one odd `SO(2)` block ledger along the boundary of the saddle
band, *up to homotopy*.  By the universal calibration no choice of marking,
cut, transport or parametrization can weaken it further.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open scoped unitInterval

namespace Submission

/-! ## Two small transport lemmas for path homotopies -/

/-- Path homotopy survives an endpoint cast. -/
theorem homotopic_cast {Y : Type*} [TopologicalSpace Y] {y₀ y₁ y₀' y₁' : Y}
    {p q : Path y₀ y₁} (h : p.Homotopic q) (h₀ : y₀' = y₀) (h₁ : y₁' = y₁) :
    (p.cast h₀ h₁).Homotopic (q.cast h₀ h₁) := by
  subst h₀
  subst h₁
  exact h

variable {m : ℕ}

/-- Right translation of `SOGroup m`, as a bundled continuous map. -/
private def rightMul (x : SOGroup m) : C(SOGroup m, SOGroup m) :=
  ⟨fun g => g * x, continuous_id.mul continuous_const⟩

private theorem map_freeToBased_cast {x : SOGroup m} (α : Path x x)
    (hone : x = rightMul x (1 : SOGroup m)) :
    ((freeToBased α.toContinuousMap (pathLoop_closed α)).map
        (rightMul x).continuous).cast hone hone = α := by
  apply Path.ext
  funext t
  show α t * (α.toContinuousMap 0)⁻¹ * x = α t
  have h0 : α.toContinuousMap 0 = x := α.source
  rw [h0]
  group

/-- **Completeness of the stable loop-path class at a fixed base point.**
In the stable range two loop paths based at the same point of `SOGroup m`
with the same `ZMod 2` class are path-homotopic.  This is
`basedHomotopic_of_basedClassZ2_eq` translated from the identity to an
arbitrary base point by right multiplication. -/
theorem pathHomotopic_of_pathLoopClassZ2_eq (hm : 3 ≤ m) {x : SOGroup m}
    {α β : Path x x} (h : pathLoopClassZ2 α = pathLoopClassZ2 β) :
    α.Homotopic β := by
  have hfb := freeToBased_homotopic_of_loopClassZ2_eq hm
    (pathLoop_closed α) (pathLoop_closed β) h
  have hone : x = rightMul x (1 : SOGroup m) := (one_mul x).symm
  have hcast := homotopic_cast (hfb.map (rightMul x)) hone hone
  rwa [map_freeToBased_cast α hone, map_freeToBased_cast β hone] at hcast

/-! ## The chart-coset loop of an angle path -/

/-- The chart-coset loop of an angle path whose total increment is an
integral number of turns. -/
def so2CosetLoop (U V : SOGroup m) {base : ℝ} (k : ℤ)
    (θ : Path base (base + 2 * Real.pi * k)) :
    Path (so2Coset U V base) (so2Coset U V base) :=
  (so2CosetPath U V θ).cast rfl (so2Coset_periodic U V base k).symm

@[simp] theorem so2CosetLoop_apply (U V : SOGroup m) {base : ℝ} (k : ℤ)
    (θ : Path base (base + 2 * Real.pi * k)) (t : I) :
    so2CosetLoop U V k θ t = so2Coset U V (θ t) := rfl

/-- The class of a chart-coset loop is the parity of its winding. -/
theorem pathLoopClassZ2_so2CosetLoop (hm : 3 ≤ m) (U V : SOGroup m)
    {base : ℝ} (k : ℤ) (θ : Path base (base + 2 * Real.pi * k)) :
    pathLoopClassZ2 (so2CosetLoop U V k θ) = (k : ZMod 2) := by
  refine pathLoopClassZ2_so2Coset hm _ U V θ.toContinuousMap k ?_
    (fun t => rfl)
  show θ 1 = θ 0 + 2 * Real.pi * k
  rw [θ.target, θ.source]

/-- The class of a chart-coset loop of odd winding is `1`. -/
theorem pathLoopClassZ2_so2CosetLoop_eq_one (hm : 3 ≤ m) (U V : SOGroup m)
    {base : ℝ} {k : ℤ} (hk : Odd k)
    (θ : Path base (base + 2 * Real.pi * k)) :
    pathLoopClassZ2 (so2CosetLoop U V k θ) = 1 := by
  rw [pathLoopClassZ2_so2CosetLoop hm]
  exact intCast_zmod_two_of_odd hk

/-! ## What a pointwise chart-coset lift demands of the geometry -/

variable {n : ℕ}
variable {Xbefore Xafter : FramedLevelSet n}
variable {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}

set_option linter.unusedSimpArgs false in
/-- **The exact geometric cost of the pointwise chart-coset lift.**  If the
band comparison loop of a marking is pointwise a chart-coset path, then all
eight frame marks of the marking — the ambient Gram–Schmidt frames at the
two cuts of each before orbit and at the four cuts of the after orbit — lie
on the *single circle* `Set.range (so2Coset U V)` of `SOGroup (n + 1)`.

The embedded saddle chart does not supply this.  `StandardMorseEventAt`
standardizes the time function on the chart surface (`time_model`) and
`EmbeddedShrink` adds only injectivity of the parametrization and of its
derivative; the ambient frame `frameAt`, a Gram–Schmidt normalization of
`(τ, ∇g₁, …, ∇gₙ)`, is left arbitrary along the chart hyperbola arcs.  So
the pointwise residual asks the chart for a statement strictly stronger
than the half-twist, and the conjugate residual below is the correct
formulation. -/
theorem SaddleFrameBandMarkingData.marks_mem_range_so2Coset_of_cosetBandLift
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (h : M.CosetBandLift) :
    ∃ U V : SOGroup (n + 1),
      M.before₁FrameLoop M.before₁Cut₀ ∈ Set.range (so2Coset U V) ∧
      M.before₁FrameLoop M.before₁Cut₁ ∈ Set.range (so2Coset U V) ∧
      M.before₂FrameLoop M.before₂Cut₀ ∈ Set.range (so2Coset U V) ∧
      M.before₂FrameLoop M.before₂Cut₁ ∈ Set.range (so2Coset U V) ∧
      M.afterFrameLoop M.afterCut₀ ∈ Set.range (so2Coset U V) ∧
      M.afterFrameLoop M.afterCut₁ ∈ Set.range (so2Coset U V) ∧
      M.afterFrameLoop M.afterCut₂ ∈ Set.range (so2Coset U V) ∧
      M.afterFrameLoop M.afterCut₃ ∈ Set.range (so2Coset U V) := by
  obtain ⟨R⟩ := M.nonempty_bandWinding_of_cosetBandLift h
  refine ⟨R.chartLeft, R.chartRight, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨R.angleMark₀, ?_⟩
    have hlift := R.local₁_lift 0
    simp only [Path.source, Path.target] at hlift
    exact hlift.symm
  · refine ⟨R.angleMark₁, ?_⟩
    have hlift := R.local₁_lift 1
    simp only [Path.source, Path.target] at hlift
    exact hlift.symm
  · refine ⟨R.angleMark₄, ?_⟩
    have hlift := R.connector₂_lift 1
    simp only [Path.source, Path.target] at hlift
    exact hlift.symm
  · refine ⟨R.angleMark₅, ?_⟩
    have hlift := R.local₂_lift 1
    simp only [Path.source, Path.target] at hlift
    exact hlift.symm
  · refine ⟨R.angleMark₇, ?_⟩
    have hlift := R.connector₀_lift 0
    simp only [Path.source, Path.target] at hlift
    exact hlift.symm
  · refine ⟨R.angleMark₂, ?_⟩
    have hlift := R.connector₁_lift 1
    simp only [Path.source, Path.target] at hlift
    exact hlift.symm
  · refine ⟨R.angleMark₃, ?_⟩
    have hlift := R.band₁_lift 1
    simp only [Path.source, Path.target] at hlift
    exact hlift.symm
  · refine ⟨R.angleMark₆, ?_⟩
    have hlift := R.connector₃_lift 1
    simp only [Path.source, Path.target] at hlift
    exact hlift.symm

/-! ## The conjugate chart-coset lift -/

/-- **The conjugate chart-coset lift of a band marking.**  The band
comparison loop is path-homotopic to the conjugate, by one connecting path
in `SOGroup (n + 1)`, of a chart-coset loop of odd winding.

This is the statement the embedded saddle chart produces: the ambient frame
along the boundary of the saddle band is *deformed* onto the four
quarter-turn ledger of `standardModelSaddleBandRealization` (whose winding
is `−1`), it is not equal to it pointwise. -/
def SaddleFrameBandMarkingData.ConjugateCosetBandLift
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat) : Prop :=
  ∃ (U V : SOGroup (n + 1)) (base : ℝ) (k : ℤ)
    (θ : Path base (base + 2 * Real.pi * k))
    (c : Path (M.before₁FrameLoop M.before₁Cut₀) (so2Coset U V base)),
    Odd k ∧
      M.bandComparisonLoop.Homotopic
        ((c.trans (so2CosetLoop U V k θ)).trans c.symm)

/-- A conjugate chart-coset lift evaluates the band comparison class. -/
theorem SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop_of_conjugateCosetBandLift
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (h : M.ConjugateCosetBandLift) :
    pathLoopClassZ2 M.bandComparisonLoop = 1 := by
  obtain ⟨U, V, base, k, θ, c, hk, hhom⟩ := h
  rw [pathLoopClassZ2_congr hhom, pathLoopClassZ2_conj]
  exact pathLoopClassZ2_so2CosetLoop_eq_one hn U V hk θ

/-- **The pointwise lift implies the conjugate one.** -/
theorem SaddleFrameBandMarkingData.conjugateCosetBandLift_of_cosetBandLift
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (h : M.CosetBandLift) : M.ConjugateCosetBandLift := by
  refine ⟨1, 1, 0, 1, segmentPath 0 (0 + 2 * Real.pi * ((1 : ℤ) : ℝ)),
    PathConnectedSpace.somePath _ _, ⟨0, by ring⟩, ?_⟩
  refine pathHomotopic_of_pathLoopClassZ2_eq hn ?_
  rw [M.pathLoopClassZ2_bandComparisonLoop_of_cosetBandLift hn h,
    pathLoopClassZ2_conj, pathLoopClassZ2_so2CosetLoop hn]
  norm_num

/-- **The conjugate lift from the band class.**  Conversely, a marking whose
band comparison loop has stable class `1` carries a conjugate chart-coset
lift: take the standard block circle, any connecting path, and the affine
one-turn angle.  The homotopy exists by completeness of the stable
class. -/
theorem SaddleFrameBandMarkingData.conjugateCosetBandLift_of_bandClass
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (h : pathLoopClassZ2 M.bandComparisonLoop = 1) :
    M.ConjugateCosetBandLift := by
  refine ⟨1, 1, 0, 1, segmentPath 0 (0 + 2 * Real.pi * ((1 : ℤ) : ℝ)),
    PathConnectedSpace.somePath _ _, ⟨0, by ring⟩, ?_⟩
  refine pathHomotopic_of_pathLoopClassZ2_eq hn ?_
  rw [h, pathLoopClassZ2_conj, pathLoopClassZ2_so2CosetLoop hn]
  norm_num

/-- The conjugate lift is exactly the unit band class. -/
theorem SaddleFrameBandMarkingData.conjugateCosetBandLift_iff_bandClass
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat) :
    M.ConjugateCosetBandLift ↔ pathLoopClassZ2 M.bandComparisonLoop = 1 :=
  ⟨M.pathLoopClassZ2_bandComparisonLoop_of_conjugateCosetBandLift hn,
    M.conjugateCosetBandLift_of_bandClass hn⟩

/-- **The half-twist from a conjugate lift.** -/
theorem orbitFrameClass_splice_of_conjugateCosetBandLift
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (h : M.ConjugateCosetBandLift) :
    Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 := by
  have huniv := M.pathLoopClassZ2_bandComparisonLoop
  rw [M.pathLoopClassZ2_bandComparisonLoop_of_conjugateCosetBandLift hn h]
    at huniv
  have hsolve : ∀ x y z : ZMod 2, 1 = x + y + z → z = x + y + 1 := by decide
  exact hsolve _ _ _ huniv

/-- **Exact calibration of the conjugate residual.**  On *every* marking of
three orbits the conjugate chart-coset lift is equivalent to the Theorem 20
splice equation for those orbits.  Consequently the conjugate residual is
neither stronger nor weaker than the committed chart-local frame splice
residual, while the pointwise residual of
`ProductionMorseSaddleChartFrameBridge` is strictly stronger. -/
theorem SaddleFrameBandMarkingData.conjugateCosetBandLift_iff_splice
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat) :
    M.ConjugateCosetBandLift ↔
      Vafter.orbitFrameClass Ohat =
        Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 := by
  refine ⟨orbitFrameClass_splice_of_conjugateCosetBandLift hn M, fun h => ?_⟩
  refine M.conjugateCosetBandLift_of_bandClass hn ?_
  have huniv := M.pathLoopClassZ2_bandComparisonLoop
  rw [h] at huniv
  have hsolve : ∀ x y : ZMod 2, x + y + (x + y + 1) = 1 := by decide
  rw [huniv, hsolve]

/-! ## The chart-local conjugate residual -/

/-- **The chart-local conjugate coset band residual.**  Per embedded saddle
chart, cutting radius `ρ`, level scale `s` and tamed fields on the two
regular slices `± s²`: on whichever side the branch topology selects, a
band marking on the three actual branch orbits whose band boundary frame
loop is homotopic to a conjugate of a chart-coset loop of odd winding.

Compared with the committed `ProductionMorseSaddleChartCosetBandInputs`
this asks only for a homotopy, not a pointwise identity, and by
`SaddleFrameBandMarkingData.conjugateCosetBandLift_iff_splice` it is
exactly the committed chart-local frame splice residual. -/
abbrev ProductionMorseSaddleChartConjugateCosetBandInputs (a : ℕ) :=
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
        B.ConjugateCosetBandLift) ∧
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
        B.ConjugateCosetBandLift)

/-- **The conjugate residual closes the committed chart splice residual.** -/
theorem productionMorseSaddleChartFrameSpliceInputs_of_chartConjugateCosetBandInputs
    {a : ℕ} (K : ProductionMorseSaddleChartConjugateCosetBandInputs a) :
    ProductionMorseSaddleChartFrameSpliceInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨hmerge, hsplit⟩ :=
    K T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  have hdim : 3 ≤ a + 2 + 1 := by omega
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨B, hB⟩ := hmerge hne heq
    exact orbitFrameClass_splice_of_conjugateCosetBandLift hdim B hB
  · obtain ⟨B, hB⟩ := hsplit hne heq
    exact orbitFrameClass_splice_of_conjugateCosetBandLift hdim B hB

/-- **The committed chart splice residual closes the conjugate one.**  The
calibrated marking of `ProductionMorseSaddleBandMarkingExistence` carries
the conjugate lift as soon as the splice equation holds, so the two
chart-local residuals are interchangeable. -/
theorem productionMorseSaddleChartConjugateCosetBandInputs_of_chartFrameSpliceInputs
    {a : ℕ} (K : ProductionMorseSaddleChartFrameSpliceInputs a) :
    ProductionMorseSaddleChartConjugateCosetBandInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨hmerge, hsplit⟩ :=
    K T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  have hdim : 3 ≤ a + 2 + 1 := by omega
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · exact ⟨calibratedSaddleFrameBandMarkingData _ _ _,
      (SaddleFrameBandMarkingData.conjugateCosetBandLift_iff_splice hdim
        _).mpr (hmerge hne heq)⟩
  · exact ⟨calibratedSaddleFrameBandMarkingData _ _ _,
      (SaddleFrameBandMarkingData.conjugateCosetBandLift_iff_splice hdim
        _).mpr (hsplit hne heq)⟩

/-- **The committed pointwise residual implies the conjugate one.** -/
theorem productionMorseSaddleChartConjugateCosetBandInputs_of_chartCosetBandInputs
    {a : ℕ} (K : ProductionMorseSaddleChartCosetBandInputs a) :
    ProductionMorseSaddleChartConjugateCosetBandInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨hmerge, hsplit⟩ :=
    K T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  have hdim : 3 ≤ a + 2 + 1 := by omega
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨B, hB⟩ := hmerge hne heq
    exact ⟨B, B.conjugateCosetBandLift_of_cosetBandLift hdim hB⟩
  · obtain ⟨B, hB⟩ := hsplit hne heq
    exact ⟨B, B.conjugateCosetBandLift_of_cosetBandLift hdim hB⟩

/-- **Final capstone, conjugate route.**  A pairing family plus one
chart-local band marking whose band boundary frame loop is homotopic to a
conjugate of an odd-winding chart-coset loop feed the complete production
saddle frontier. -/
theorem productionMorseSaddleSupplies_final_of_chartConjugateCosetBand
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (K : ProductionMorseSaddleChartConjugateCosetBandInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_final KA
    (productionMorseSaddleChartFrameSpliceInputs_of_chartConjugateCosetBandInputs
      K)

end Submission
