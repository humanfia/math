import Submission.ProductionMorseSaddleChartCosetLift

/-!
# The saddle chart frame bridge: one coset angle instead of eight arc lifts

`Submission.ProductionMorseSaddleBandMarkingExistence` left the production
saddle frontier resting on the chart-local residual
`ProductionMorseSaddleChartBandWindingInputs`: per embedded saddle chart, a
band marking on the three actual branch orbits carrying a full
`SaddleBandWindingRealization` — eight separate angle lifts with matching
endpoints and one odd total winding.

The embedded chart does not produce eight lifts.  It produces one: the
ambient Gram–Schmidt frame along the whole band boundary is
chart-conjugate to the planar model rotation of formula (13), whose block
angle is the chart circle position (`modelFrameUnit_saddle_circle_eq_rotBlock`
of `ProductionMorseSaddleChartCosetLift`).  This file therefore replaces the
eight-lift residual by the single-lift one:

* **The chart-coset lift of a marking.**
  `SaddleFrameBandMarkingData.CosetBandLift M` asserts that there are chart
  frames `U`, `V`, one continuous angle `θ : C(I, ℝ)` and one odd integer
  `k` with `θ 1 = θ 0 + 2πk` such that the band comparison loop of `M` is
  pointwise `so2Coset U V ∘ θ`.  Nothing else — no cut bookkeeping, no
  endpoint matching, no arc-by-arc data.

* **It is enough.**
  `SaddleFrameBandMarkingData.nonempty_bandWinding_of_cosetBandLift`
  distributes the single lift onto the eight dyadic eighths of the band
  comparison word (by `SaddleBandWindingRealization.ofCosetLift`) and
  returns a genuine `BandWinding`.  Consequently the residual
  `ProductionMorseSaddleChartCosetBandInputs` implies the committed
  `ProductionMorseSaddleChartBandWindingInputs`, hence the chart frame
  splice, hence — with a pairing family — the complete production saddle
  frontier (`productionMorseSaddleSupplies_final_of_chartCosetBand`).

* **Direct evaluations.**  For readers who do not want the eight-arc detour,
  `SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop_of_cosetBandLift`
  and `orbitFrameClass_splice_of_cosetBandLift` compute the band class and
  the Theorem 20 splice equation straight from the single lift.

**The residual left by this file** is
`ProductionMorseSaddleChartCosetBandInputs a`: for one embedded saddle
chart, one cutting radius, one level scale and the two slice fields, a band
marking on the three branch orbits whose band boundary frame loop stays in
one chart `SO(2)` coset with odd angle winding.  By the universal
calibration
`SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop` this cannot
be weakened further by any other choice of marking: it is exactly
Pontryagin's Theorem 20 half-twist, stated with no homotopy class and no
arc decomposition, only one angle function on the unit interval.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open scoped unitInterval

namespace Submission

variable {n : ℕ}
variable {Xbefore Xafter : FramedLevelSet n}
variable {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}

/-! ## The chart-coset lift of a band marking -/

/-- **The single chart-coset angle lift of a band marking.**  The band
comparison loop stays inside one chart coset `U · SO(2) · V` and its block
angle admits one continuous lift of odd winding.

Geometrically: the four hyperbola arcs and the four flow connectors of the
saddle band boundary all lie in the embedded chart, where the ambient frame
is the chart transport of the planar formula-(13) rotation; the angle is
the chart circle position and it decreases by four quarter turns
(`saddleQuarterIncrement`) around the critical point. -/
def SaddleFrameBandMarkingData.CosetBandLift
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat) : Prop :=
  ∃ (U V : SOGroup (n + 1)) (θ : C(I, ℝ)) (k : ℤ), Odd k ∧
    θ 1 = θ 0 + 2 * Real.pi * k ∧
    ∀ t : I, M.bandComparisonLoop t = so2Coset U V (θ t)

/-- **The single lift is enough.**  A chart-coset lift of the band
comparison loop of a marking produces a complete band winding realization
on the marking's eight derived arcs: the eight arc angle lifts are the
eight dyadic eighths of the single angle. -/
theorem SaddleFrameBandMarkingData.nonempty_bandWinding_of_cosetBandLift
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (h : M.CosetBandLift) : Nonempty M.BandWinding := by
  obtain ⟨U, V, θ, k, hk, hθ, hlift⟩ := h
  exact ⟨SaddleBandWindingRealization.ofCosetLift U V θ k hk hθ hlift⟩

/-- **Exact calibration of the two residuals.**  Conversely, a band winding
realization on the eight derived arcs of a marking assembles into a single
chart-coset lift.  So the single-lift datum is *neither stronger nor
weaker* than the committed eight-lift datum: nothing is lost by asking the
embedded chart for one angle function only. -/
theorem SaddleFrameBandMarkingData.cosetBandLift_of_bandWinding
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (R : M.BandWinding) : M.CosetBandLift :=
  R.exists_cosetLift

/-- The single-lift residual and the committed eight-lift residual are
equivalent on every marking. -/
theorem SaddleFrameBandMarkingData.cosetBandLift_iff_nonempty_bandWinding
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat) :
    M.CosetBandLift ↔ Nonempty M.BandWinding :=
  ⟨M.nonempty_bandWinding_of_cosetBandLift,
    fun h => M.cosetBandLift_of_bandWinding h.some⟩

/-- **Direct evaluation of the band class.**  A chart-coset lift computes
the stable class of the band comparison loop as the parity of its winding,
here `1`. -/
theorem SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop_of_cosetBandLift
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (h : M.CosetBandLift) :
    pathLoopClassZ2 M.bandComparisonLoop = 1 := by
  obtain ⟨U, V, θ, k, hk, hθ, hlift⟩ := h
  exact pathLoopClassZ2_so2Coset_eq_one hn _ U V θ k hθ hk hlift

/-- **The half-twist from one angle.**  A chart-coset lift on any marking
for three orbits proves the Theorem 20 frame splice equation for those
orbits, by the universal calibration of the band comparison class. -/
theorem orbitFrameClass_splice_of_cosetBandLift
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (M : SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat)
    (h : M.CosetBandLift) :
    Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 :=
  orbitFrameClass_splice_of_bandWinding hn M
    (M.nonempty_bandWinding_of_cosetBandLift h).some

/-! ## The chart-local single-lift residual -/

/-- **The chart-local coset band residual.**  Per embedded saddle chart,
cutting radius `ρ`, level scale `s` and tamed fields on the two regular
slices `± s²`: on whichever side the branch topology selects, a band
marking on the three actual branch orbits whose band boundary frame loop
admits *one* chart-coset angle lift of odd winding.

This is the strictly local statement the embedded chart is expected to
produce.  Compared with the committed
`ProductionMorseSaddleChartBandWindingInputs` it asks for one angle
function instead of eight, with no endpoint bookkeeping. -/
abbrev ProductionMorseSaddleChartCosetBandInputs (a : ℕ) :=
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
        B.CosetBandLift) ∧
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
        B.CosetBandLift)

/-- **The single-lift residual closes the committed winding residual.** -/
theorem productionMorseSaddleChartBandWindingInputs_of_chartCosetBandInputs
    {a : ℕ} (K : ProductionMorseSaddleChartCosetBandInputs a) :
    ProductionMorseSaddleChartBandWindingInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨hmerge, hsplit⟩ :=
    K T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨B, hB⟩ := hmerge hne heq
    exact ⟨B, B.nonempty_bandWinding_of_cosetBandLift hB⟩
  · obtain ⟨B, hB⟩ := hsplit hne heq
    exact ⟨B, B.nonempty_bandWinding_of_cosetBandLift hB⟩

/-- **Family-level calibration.**  The committed chart-local winding
residual also implies the single-lift one, so the two chart-local residuals
are interchangeable. -/
theorem productionMorseSaddleChartCosetBandInputs_of_chartBandWindingInputs
    {a : ℕ} (K : ProductionMorseSaddleChartBandWindingInputs a) :
    ProductionMorseSaddleChartCosetBandInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨hmerge, hsplit⟩ :=
    K T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨B, hB⟩ := hmerge hne heq
    exact ⟨B, B.cosetBandLift_of_bandWinding hB.some⟩
  · obtain ⟨B, hB⟩ := hsplit hne heq
    exact ⟨B, B.cosetBandLift_of_bandWinding hB.some⟩

/-! ## Capstone wirings -/

/-- The chart-local frame splice equation from the single-lift residual. -/
theorem productionMorseSaddleChartFrameSpliceInputs_of_chartCosetBandInputs
    {a : ℕ} (K : ProductionMorseSaddleChartCosetBandInputs a) :
    ProductionMorseSaddleChartFrameSpliceInputs a :=
  productionMorseSaddleChartFrameSpliceInputs_of_chartBandWindingInputs
    (productionMorseSaddleChartBandWindingInputs_of_chartCosetBandInputs K)

/-- The band-marking class inputs from the single-lift residual. -/
theorem productionMorseSaddleBandMarkingClassInputs_of_chartCosetBandInputs
    {a : ℕ} (K : ProductionMorseSaddleChartCosetBandInputs a) :
    ProductionMorseSaddleBandMarkingClassInputs a :=
  productionMorseSaddleBandMarkingClassInputs_of_chartBandWindingInputs
    (productionMorseSaddleChartBandWindingInputs_of_chartCosetBandInputs K)

/-- **Final capstone, single-lift route.**  A pairing family plus one
chart-local band marking whose band boundary frame loop has an odd
`SO(2)`-block angle winding in the embedded chart feed the complete
production saddle frontier.  No frame class equation, no arc-by-arc angle
bookkeeping: one angle function on the unit interval. -/
theorem productionMorseSaddleSupplies_final_of_chartCosetBand
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (K : ProductionMorseSaddleChartCosetBandInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_final_of_chartBandWinding KA
    (productionMorseSaddleChartBandWindingInputs_of_chartCosetBandInputs K)

end Submission
