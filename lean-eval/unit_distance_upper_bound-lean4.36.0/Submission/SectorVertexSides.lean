import Submission.JordanLoops
import Submission.SectorLocalSides

namespace Submission.SectorVertexSides

open Set
open Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Crossing two consecutive local graph branches reverses Jordan side
twice.  Thus the regions below both branches and above both branches have
the same side, while the strip between them has the opposite side.

The hypotheses are deliberately phrased using the graph-band interface
already proved in `SectorLocalSides`; the later vertex model only has to
supply the relevant band memberships. -/
lemma outer_same_boundedSide_of_two_graphs
    (k : SectorIndex)
    {gLower gUpper : ℝ → ℝ}
    (hgLower : Continuous gLower)
    (hgUpper : Continuous gUpper)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {lLower uLower bLower lUpper uUpper bUpper : ℝ}
    (hbLower : 0 < bLower) (hbUpper : 0 < bUpper)
    (hlocalLower :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gLower (Set.Ioo lLower uLower)
              (Set.Ioo (-bLower) bLower),
        (x ∈ Set.range r ↔
          k.crossCoord x = gLower (k.sweepCoord x)))
    (hlocalUpper :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gUpper (Set.Ioo lUpper uUpper)
              (Set.Ioo (-bUpper) bUpper),
        (x ∈ Set.range r ↔
          k.crossCoord x = gUpper (k.sweepCoord x)))
    {xLowerCurve xUpperCurve xBelow xBetween xAbove : Plane}
    (hxLowerCurveRange : xLowerCurve ∈ Set.range r)
    (hxLowerCurveFull :
      xLowerCurve ∈
        Submission.SectorLocalSides.graphBand
          k gLower (Set.Ioo lLower uLower)
            (Set.Ioo (-bLower) bLower))
    (hxUpperCurveRange : xUpperCurve ∈ Set.range r)
    (hxUpperCurveFull :
      xUpperCurve ∈
        Submission.SectorLocalSides.graphBand
          k gUpper (Set.Ioo lUpper uUpper)
            (Set.Ioo (-bUpper) bUpper))
    (hxBelow :
      xBelow ∈
        Submission.SectorLocalSides.graphBand
          k gLower (Set.Ioo lLower uLower)
            (Set.Ioo (-bLower) 0))
    (hxBetweenAboveLower :
      xBetween ∈
        Submission.SectorLocalSides.graphBand
          k gLower (Set.Ioo lLower uLower)
            (Set.Ioo 0 bLower))
    (hxBetweenBelowUpper :
      xBetween ∈
        Submission.SectorLocalSides.graphBand
          k gUpper (Set.Ioo lUpper uUpper)
            (Set.Ioo (-bUpper) 0))
    (hxAbove :
      xAbove ∈
        Submission.SectorLocalSides.graphBand
          k gUpper (Set.Ioo lUpper uUpper)
            (Set.Ioo 0 bUpper)) :
    (xBelow ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xAbove ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r)) ∧
      (xBetween ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xBelow ∉
          Submission.JordanSignedDistance.boundedSide (Set.range r)) ∧
      (xBetween ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xAbove ∉
          Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  have hLower :
      xBetween ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xBelow ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r) :=
    Submission.SectorLocalSides.boundedSide_upper_iff_lower_not_of_mem_range
        k hgLower r hcont hinj hbLower hlocalLower
        hxLowerCurveRange hxLowerCurveFull
        hxBetweenAboveLower hxBelow
  have hUpper :
      xAbove ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xBetween ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r) :=
    Submission.SectorLocalSides.boundedSide_upper_iff_lower_not_of_mem_range
        k hgUpper r hcont hinj hbUpper hlocalUpper
        hxUpperCurveRange hxUpperCurveFull
        hxAbove hxBetweenBelowUpper
  constructor
  · tauto
  constructor
  · exact hLower
  · tauto

/-- The same two-crossing argument when the two samples in the intervening
region are joined by an explicit path in the Jordan-curve complement.  This
form avoids requiring the two local graph boxes to overlap. -/
lemma outer_same_boundedSide_of_two_graphs_of_between_path
    (k : SectorIndex)
    {gLower gUpper : ℝ → ℝ}
    (hgLower : Continuous gLower)
    (hgUpper : Continuous gUpper)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {lLower uLower bLower lUpper uUpper bUpper : ℝ}
    (hbLower : 0 < bLower) (hbUpper : 0 < bUpper)
    (hlocalLower :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gLower (Set.Ioo lLower uLower)
              (Set.Ioo (-bLower) bLower),
        (x ∈ Set.range r ↔
          k.crossCoord x = gLower (k.sweepCoord x)))
    (hlocalUpper :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gUpper (Set.Ioo lUpper uUpper)
              (Set.Ioo (-bUpper) bUpper),
        (x ∈ Set.range r ↔
          k.crossCoord x = gUpper (k.sweepCoord x)))
    {xLowerCurve xUpperCurve xBelow
      xBetweenLower xBetweenUpper xAbove : Plane}
    (hxLowerCurveRange : xLowerCurve ∈ Set.range r)
    (hxLowerCurveFull :
      xLowerCurve ∈
        Submission.SectorLocalSides.graphBand
          k gLower (Set.Ioo lLower uLower)
            (Set.Ioo (-bLower) bLower))
    (hxUpperCurveRange : xUpperCurve ∈ Set.range r)
    (hxUpperCurveFull :
      xUpperCurve ∈
        Submission.SectorLocalSides.graphBand
          k gUpper (Set.Ioo lUpper uUpper)
            (Set.Ioo (-bUpper) bUpper))
    (hxBelow :
      xBelow ∈
        Submission.SectorLocalSides.graphBand
          k gLower (Set.Ioo lLower uLower)
            (Set.Ioo (-bLower) 0))
    (hxBetweenLower :
      xBetweenLower ∈
        Submission.SectorLocalSides.graphBand
          k gLower (Set.Ioo lLower uLower)
            (Set.Ioo 0 bLower))
    (hxBetweenUpper :
      xBetweenUpper ∈
        Submission.SectorLocalSides.graphBand
          k gUpper (Set.Ioo lUpper uUpper)
            (Set.Ioo (-bUpper) 0))
    (hxAbove :
      xAbove ∈
        Submission.SectorLocalSides.graphBand
          k gUpper (Set.Ioo lUpper uUpper)
            (Set.Ioo 0 bUpper))
    (p : Path xBetweenLower xBetweenUpper)
    (hp : Disjoint (Set.range p) (Set.range r)) :
    (xBelow ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xAbove ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r)) ∧
      (xBetweenLower ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xBelow ∉
          Submission.JordanSignedDistance.boundedSide (Set.range r)) ∧
      (xBetweenUpper ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xAbove ∉
          Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  have hLower :
      xBetweenLower ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xBelow ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r) :=
    Submission.SectorLocalSides.boundedSide_upper_iff_lower_not_of_mem_range
        k hgLower r hcont hinj hbLower hlocalLower
        hxLowerCurveRange hxLowerCurveFull
        hxBetweenLower hxBelow
  have hUpper :
      xAbove ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xBetweenUpper ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r) :=
    Submission.SectorLocalSides.boundedSide_upper_iff_lower_not_of_mem_range
        k hgUpper r hcont hinj hbUpper hlocalUpper
        hxUpperCurveRange hxUpperCurveFull
        hxAbove hxBetweenUpper
  have hBetween :
      xBetweenLower ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xBetweenUpper ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) :=
    Submission.JordanLoops.path_endpoints_same_boundedSide_of_disjoint
      r hcont p hp
  constructor
  · tauto
  constructor
  · exact hLower
  · tauto

/-- Two ordered graph charts at a common sweep coordinate give explicit
samples in the three local regions.  The hypotheses that half the graph gap
is smaller than both chart widths are exactly what is needed for the
midpoint sample to lie in both charts. -/
lemma exists_ordered_graph_side_samples_with_memberships
    (k : SectorIndex)
    {gLower gUpper : ℝ → ℝ}
    (hgLower : Continuous gLower)
    (hgUpper : Continuous gUpper)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {lLower uLower bLower lUpper uUpper bUpper u₀ : ℝ}
    (hbLower : 0 < bLower) (hbUpper : 0 < bUpper)
    (huLower : u₀ ∈ Set.Ioo lLower uLower)
    (huUpper : u₀ ∈ Set.Ioo lUpper uUpper)
    (horder : gLower u₀ < gUpper u₀)
    (hgapLower : gUpper u₀ - gLower u₀ < 2 * bLower)
    (hgapUpper : gUpper u₀ - gLower u₀ < 2 * bUpper)
    (hlocalLower :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gLower (Set.Ioo lLower uLower)
              (Set.Ioo (-bLower) bLower),
        (x ∈ Set.range r ↔
          k.crossCoord x = gLower (k.sweepCoord x)))
    (hlocalUpper :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gUpper (Set.Ioo lUpper uUpper)
              (Set.Ioo (-bUpper) bUpper),
        (x ∈ Set.range r ↔
          k.crossCoord x = gUpper (k.sweepCoord x)))
    (hLowerRange :
      k.pointOfCoords u₀ (gLower u₀) ∈ Set.range r)
    (hUpperRange :
      k.pointOfCoords u₀ (gUpper u₀) ∈ Set.range r) :
    ∃ xBelow xBetween xAbove : Plane,
      xBelow ∈
          Submission.SectorLocalSides.graphBand
            k gLower (Set.Ioo lLower uLower)
              (Set.Ioo (-bLower) 0) ∧
      xBetween ∈
          Submission.SectorLocalSides.graphBand
            k gLower (Set.Ioo lLower uLower)
              (Set.Ioo 0 bLower) ∧
      xBetween ∈
          Submission.SectorLocalSides.graphBand
            k gUpper (Set.Ioo lUpper uUpper)
              (Set.Ioo (-bUpper) 0) ∧
      xAbove ∈
          Submission.SectorLocalSides.graphBand
            k gUpper (Set.Ioo lUpper uUpper)
              (Set.Ioo 0 bUpper) ∧
      k.sweepCoord xBelow = u₀ ∧
      k.sweepCoord xBetween = u₀ ∧
      k.sweepCoord xAbove = u₀ ∧
      xBelow ∈ (Set.range r)ᶜ ∧
      xBetween ∈ (Set.range r)ᶜ ∧
      xAbove ∈ (Set.range r)ᶜ ∧
      (xBelow ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xAbove ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r)) ∧
      (xBetween ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xBelow ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) ∧
      (xBetween ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xAbove ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  let xLowerCurve : Plane :=
    k.pointOfCoords u₀ (gLower u₀)
  let xUpperCurve : Plane :=
    k.pointOfCoords u₀ (gUpper u₀)
  let xBelow : Plane :=
    k.pointOfCoords u₀ (gLower u₀ - bLower / 2)
  let xBetween : Plane :=
    k.pointOfCoords u₀ ((gLower u₀ + gUpper u₀) / 2)
  let xAbove : Plane :=
    k.pointOfCoords u₀ (gUpper u₀ + bUpper / 2)
  have hxLowerCurveFull :
      xLowerCurve ∈
        Submission.SectorLocalSides.graphBand
          k gLower (Set.Ioo lLower uLower)
            (Set.Ioo (-bLower) bLower) := by
    constructor
    · simpa [xLowerCurve] using huLower
    · simp only [xLowerCurve, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords, sub_self]
      exact ⟨by linarith, hbLower⟩
  have hxUpperCurveFull :
      xUpperCurve ∈
        Submission.SectorLocalSides.graphBand
          k gUpper (Set.Ioo lUpper uUpper)
            (Set.Ioo (-bUpper) bUpper) := by
    constructor
    · simpa [xUpperCurve] using huUpper
    · simp only [xUpperCurve, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords, sub_self]
      exact ⟨by linarith, hbUpper⟩
  have hxBelow :
      xBelow ∈
        Submission.SectorLocalSides.graphBand
          k gLower (Set.Ioo lLower uLower)
            (Set.Ioo (-bLower) 0) := by
    constructor
    · simpa [xBelow] using huLower
    · simp only [xBelow, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hxBetweenAboveLower :
      xBetween ∈
        Submission.SectorLocalSides.graphBand
          k gLower (Set.Ioo lLower uLower)
            (Set.Ioo 0 bLower) := by
    constructor
    · simpa [xBetween] using huLower
    · simp only [xBetween, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hxBetweenBelowUpper :
      xBetween ∈
        Submission.SectorLocalSides.graphBand
          k gUpper (Set.Ioo lUpper uUpper)
            (Set.Ioo (-bUpper) 0) := by
    constructor
    · simpa [xBetween] using huUpper
    · simp only [xBetween, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hxAbove :
      xAbove ∈
        Submission.SectorLocalSides.graphBand
          k gUpper (Set.Ioo lUpper uUpper)
            (Set.Ioo 0 bUpper) := by
    constructor
    · simpa [xAbove] using huUpper
    · simp only [xAbove, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hxBelowOff : xBelow ∈ (Set.range r)ᶜ :=
    Submission.SectorLocalSides.lowerBand_subset_compl
      k gLower r hlocalLower hbLower hxBelow
  have hxBetweenOff : xBetween ∈ (Set.range r)ᶜ :=
    Submission.SectorLocalSides.upperBand_subset_compl
      k gLower r hlocalLower hbLower hxBetweenAboveLower
  have hxAboveOff : xAbove ∈ (Set.range r)ᶜ :=
    Submission.SectorLocalSides.upperBand_subset_compl
      k gUpper r hlocalUpper hbUpper hxAbove
  have hsides :=
    outer_same_boundedSide_of_two_graphs
      k hgLower hgUpper r hcont hinj hbLower hbUpper
      hlocalLower hlocalUpper
      (by simpa [xLowerCurve] using hLowerRange)
      hxLowerCurveFull
      (by simpa [xUpperCurve] using hUpperRange)
      hxUpperCurveFull hxBelow hxBetweenAboveLower
      hxBetweenBelowUpper hxAbove
  exact
    ⟨xBelow, xBetween, xAbove,
      hxBelow, hxBetweenAboveLower, hxBetweenBelowUpper, hxAbove,
      by simp [xBelow], by simp [xBetween], by simp [xAbove],
      hxBelowOff, hxBetweenOff, hxAboveOff,
      hsides.1, hsides.2.1, hsides.2.2⟩

/-- The side-only projection of
`exists_ordered_graph_side_samples_with_memberships`. -/
lemma exists_ordered_graph_side_samples
    (k : SectorIndex)
    {gLower gUpper : ℝ → ℝ}
    (hgLower : Continuous gLower)
    (hgUpper : Continuous gUpper)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {lLower uLower bLower lUpper uUpper bUpper u₀ : ℝ}
    (hbLower : 0 < bLower) (hbUpper : 0 < bUpper)
    (huLower : u₀ ∈ Set.Ioo lLower uLower)
    (huUpper : u₀ ∈ Set.Ioo lUpper uUpper)
    (horder : gLower u₀ < gUpper u₀)
    (hgapLower : gUpper u₀ - gLower u₀ < 2 * bLower)
    (hgapUpper : gUpper u₀ - gLower u₀ < 2 * bUpper)
    (hlocalLower :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gLower (Set.Ioo lLower uLower)
              (Set.Ioo (-bLower) bLower),
        (x ∈ Set.range r ↔
          k.crossCoord x = gLower (k.sweepCoord x)))
    (hlocalUpper :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gUpper (Set.Ioo lUpper uUpper)
              (Set.Ioo (-bUpper) bUpper),
        (x ∈ Set.range r ↔
          k.crossCoord x = gUpper (k.sweepCoord x)))
    (hLowerRange :
      k.pointOfCoords u₀ (gLower u₀) ∈ Set.range r)
    (hUpperRange :
      k.pointOfCoords u₀ (gUpper u₀) ∈ Set.range r) :
    ∃ xBelow xBetween xAbove : Plane,
      xBelow ∈ (Set.range r)ᶜ ∧
      xBetween ∈ (Set.range r)ᶜ ∧
      xAbove ∈ (Set.range r)ᶜ ∧
      (xBelow ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xAbove ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r)) ∧
      (xBetween ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xBelow ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) ∧
      (xBetween ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xAbove ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  obtain
      ⟨xBelow, xBetween, xAbove,
        _hxBelowBand, _hxBetweenLowerBand, _hxBetweenUpperBand,
        _hxAboveBand, _hxBelowSweep, _hxBetweenSweep, _hxAboveSweep,
        hxBelow, hxBetween, hxAbove,
        hOuter, hMiddleBelow, hMiddleAbove⟩ :=
    exists_ordered_graph_side_samples_with_memberships
      k hgLower hgUpper r hcont hinj
      hbLower hbUpper huLower huUpper horder
      hgapLower hgapUpper hlocalLower hlocalUpper
      hLowerRange hUpperRange
  exact
    ⟨xBelow, xBetween, xAbove,
      hxBelow, hxBetween, hxAbove,
      hOuter, hMiddleBelow, hMiddleAbove⟩

/-- The graph charts and canonical points produced from a locally ordered
pair of Jordan-curve branches. -/
structure OrderedLocalUnionSamples
    (k : SectorIndex) (gLower gUpper : ℝ → ℝ)
    (r : Metric.sphere (0 : Plane) 1 → Plane) (u : ℝ) where
  radius : ℝ
  width : ℝ
  radius_pos : 0 < radius
  width_pos : 0 < width
  lower_model :
    ∀ x ∈
        Submission.SectorLocalSides.graphBand
          k gLower (Set.Ioo (u - radius) (u + radius))
            (Set.Ioo (-width) width),
      (x ∈ Set.range r ↔
        k.crossCoord x = gLower (k.sweepCoord x))
  upper_model :
    ∀ x ∈
        Submission.SectorLocalSides.graphBand
          k gUpper (Set.Ioo (u - radius) (u + radius))
            (Set.Ioo (-width) width),
      (x ∈ Set.range r ↔
        k.crossCoord x = gUpper (k.sweepCoord x))
  below : Plane
  between : Plane
  above : Plane
  below_mem :
    below ∈
      Submission.SectorLocalSides.graphBand
        k gLower (Set.Ioo (u - radius) (u + radius))
          (Set.Ioo (-width) 0)
  between_lower_mem :
    between ∈
      Submission.SectorLocalSides.graphBand
        k gLower (Set.Ioo (u - radius) (u + radius))
          (Set.Ioo 0 width)
  between_upper_mem :
    between ∈
      Submission.SectorLocalSides.graphBand
        k gUpper (Set.Ioo (u - radius) (u + radius))
          (Set.Ioo (-width) 0)
  above_mem :
    above ∈
      Submission.SectorLocalSides.graphBand
        k gUpper (Set.Ioo (u - radius) (u + radius))
          (Set.Ioo 0 width)
  below_sweep : k.sweepCoord below = u
  between_sweep : k.sweepCoord between = u
  above_sweep : k.sweepCoord above = u
  below_off : below ∈ (Set.range r)ᶜ
  between_off : between ∈ (Set.range r)ᶜ
  above_off : above ∈ (Set.range r)ᶜ
  outer_same :
    (below ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      above ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r))
  between_below_opposite :
    (between ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      below ∉
          Submission.JordanSignedDistance.boundedSide (Set.range r))
  between_above_opposite :
    (between ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      above ∉
          Submission.JordanSignedDistance.boundedSide (Set.range r))

/-- Suppose that, in one ball, a Jordan curve is exactly the union of two
continuous graph branches.  If the branches are strictly ordered at one
sweep coordinate and their gap is small compared with a graph box already
known to lie in the ball, then the two individual graph charts overlap.
Consequently there are explicit samples in the three local complementary
regions, with the middle region on the opposite Jordan side from both
outer regions. -/
lemma orderedLocalUnionSamples_nonempty
    (k : SectorIndex)
    {gLower gUpper : ℝ → ℝ}
    (hgLower : Continuous gLower)
    (hgUpper : Continuous gUpper)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {v : Plane} {ε uBase aBase bBase lBound uBound u : ℝ}
    (hbBase : 0 < bBase)
    (huInitial : u ∈ Set.Ioo (uBase - aBase) (uBase + aBase))
    (huOverlap : u ∈ Set.Ioo lBound uBound)
    (horder : gLower u < gUpper u)
    (hgapSmall : gUpper u - gLower u < bBase / 4)
    (hboxBall :
      Submission.SectorLocalSides.graphBand
          k gUpper
          (Set.Ioo (uBase - aBase) (uBase + aBase))
          (Set.Ioo (-bBase) bBase) ⊆
        Metric.ball v ε)
    (hlocalUnion :
      ∀ x ∈ Metric.ball v ε,
        k.sweepCoord x ∈ Set.Ioo lBound uBound →
        (x ∈ Set.range r ↔
          k.crossCoord x = gLower (k.sweepCoord x) ∨
          k.crossCoord x = gUpper (k.sweepCoord x))) :
    ∃ D : OrderedLocalUnionSamples k gLower gUpper r u,
      D.below ∈ Metric.ball v ε ∧
      D.between ∈ Metric.ball v ε ∧
      D.above ∈ Metric.ball v ε := by
  let sep : ℝ → ℝ := fun z => gUpper z - gLower z
  let width : ℝ := 3 * sep u / 4
  have hsep : 0 < sep u := by
    simpa [sep] using sub_pos.mpr horder
  have hwidth : 0 < width := by
    dsimp [width]
    linarith
  have hwidthSep : width < sep u := by
    dsimp [width]
    linarith
  have hgapTwoWidth : sep u < 2 * width := by
    dsimp [width]
    linarith
  have hsepHalf : sep u < bBase / 2 := by
    dsimp [sep] at hgapSmall ⊢
    linarith
  have hwidthBase : width < bBase := by
    linarith
  have hsepContinuous : Continuous sep :=
    hgUpper.sub hgLower
  let good : Set ℝ :=
    Set.Ioo (uBase - aBase) (uBase + aBase) ∩
      (Set.Ioo lBound uBound ∩
        sep ⁻¹' Set.Ioo width (bBase / 2))
  have hgoodOpen : IsOpen good := by
    exact
      isOpen_Ioo.inter
        (isOpen_Ioo.inter
          (isOpen_Ioo.preimage hsepContinuous))
  have huGood : u ∈ good := by
    refine ⟨huInitial, huOverlap, ?_⟩
    change sep u ∈ Set.Ioo width (bBase / 2)
    exact ⟨hwidthSep, hsepHalf⟩
  obtain ⟨η, hη, hηGood⟩ :=
    Metric.isOpen_iff.1 hgoodOpen u huGood
  let U : Set ℝ := Set.Ioo (u - η) (u + η)
  have hUGood : U ⊆ good := by
    intro z hz
    apply hηGood
    simpa only [Real.ball_eq_Ioo] using hz
  have huU : u ∈ U := by
    constructor
    · change u - η < u
      linarith
    · change u < u + η
      linarith
  have hlocalLower :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gLower U (Set.Ioo (-width) width),
        (x ∈ Set.range r ↔
          k.crossCoord x = gLower (k.sweepCoord x)) := by
    intro x hx
    have hxGood := hUGood hx.1
    have hxInitial :
        x ∈
          Submission.SectorLocalSides.graphBand
            k gUpper
            (Set.Ioo (uBase - aBase) (uBase + aBase))
            (Set.Ioo (-bBase) bBase) := by
      refine ⟨hxGood.1, ?_⟩
      have hxSep :
          sep (k.sweepCoord x) ∈
            Set.Ioo width (bBase / 2) :=
        hxGood.2.2
      change
        k.crossCoord x - gUpper (k.sweepCoord x) ∈
          Set.Ioo (-bBase) bBase
      have hidentity :
          k.crossCoord x - gUpper (k.sweepCoord x) =
            (k.crossCoord x - gLower (k.sweepCoord x)) -
              sep (k.sweepCoord x) := by
        simp only [sep]
        ring
      rw [hidentity]
      constructor <;> linarith [hx.2.1, hx.2.2,
        hxSep.1, hxSep.2, hwidthBase]
    have hxBall := hboxBall hxInitial
    have hxUnion :=
      hlocalUnion x hxBall hxGood.2.1
    constructor
    · intro hxr
      rcases hxUnion.1 hxr with hxLower | hxUpper
      · exact hxLower
      · exfalso
        have hxSep :
            sep (k.sweepCoord x) < width := by
          have hdisp := hx.2.2
          rw [hxUpper] at hdisp
          change
            gUpper (k.sweepCoord x) - gLower (k.sweepCoord x) <
              width
          linarith
        exact (not_lt_of_ge hxGood.2.2.1.le) hxSep
    · intro hxLower
      exact hxUnion.2 (Or.inl hxLower)
  have hlocalUpper :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gUpper U (Set.Ioo (-width) width),
        (x ∈ Set.range r ↔
          k.crossCoord x = gUpper (k.sweepCoord x)) := by
    intro x hx
    have hxGood := hUGood hx.1
    have hxInitial :
        x ∈
          Submission.SectorLocalSides.graphBand
            k gUpper
            (Set.Ioo (uBase - aBase) (uBase + aBase))
            (Set.Ioo (-bBase) bBase) := by
      refine ⟨hxGood.1, ?_⟩
      exact
        ⟨(neg_lt_neg hwidthBase).trans hx.2.1,
          hx.2.2.trans hwidthBase⟩
    have hxBall := hboxBall hxInitial
    have hxUnion :=
      hlocalUnion x hxBall hxGood.2.1
    constructor
    · intro hxr
      rcases hxUnion.1 hxr with hxLower | hxUpper
      · exfalso
        have hxSep :
            sep (k.sweepCoord x) < width := by
          have hdisp := hx.2.1
          rw [hxLower] at hdisp
          change
            gUpper (k.sweepCoord x) - gLower (k.sweepCoord x) <
              width
          linarith
        exact (not_lt_of_ge hxGood.2.2.1.le) hxSep
      · exact hxUpper
    · intro hxUpper
      exact hxUnion.2 (Or.inr hxUpper)
  let xLowerCurve : Plane :=
    k.pointOfCoords u (gLower u)
  let xUpperCurve : Plane :=
    k.pointOfCoords u (gUpper u)
  have hxLowerCurveFull :
      xLowerCurve ∈
        Submission.SectorLocalSides.graphBand
          k gLower U (Set.Ioo (-width) width) := by
    refine ⟨by simpa [xLowerCurve] using huU, ?_⟩
    simp only [xLowerCurve, k.sweepCoord_pointOfCoords,
      k.crossCoord_pointOfCoords, sub_self]
    exact ⟨by linarith, hwidth⟩
  have hxUpperCurveFull :
      xUpperCurve ∈
        Submission.SectorLocalSides.graphBand
          k gUpper U (Set.Ioo (-width) width) := by
    refine ⟨by simpa [xUpperCurve] using huU, ?_⟩
    simp only [xUpperCurve, k.sweepCoord_pointOfCoords,
      k.crossCoord_pointOfCoords, sub_self]
    exact ⟨by linarith, hwidth⟩
  have hxLowerRange : xLowerCurve ∈ Set.range r := by
    apply (hlocalLower xLowerCurve hxLowerCurveFull).2
    simp [xLowerCurve]
  have hxUpperRange : xUpperCurve ∈ Set.range r := by
    apply (hlocalUpper xUpperCurve hxUpperCurveFull).2
    simp [xUpperCurve]
  obtain
      ⟨xBelow, xBetween, xAbove,
        hxBelowBand, hxBetweenLowerBand, hxBetweenUpperBand,
        hxAboveBand, hxBelowSweep, hxBetweenSweep, hxAboveSweep,
        hxBelowOff, hxBetweenOff, hxAboveOff,
        hOuter, hMiddleBelow, hMiddleAbove⟩ :=
    exists_ordered_graph_side_samples_with_memberships
      k hgLower hgUpper r hcont hinj
        hwidth hwidth huU huU horder
        (by simpa [sep] using hgapTwoWidth)
        (by simpa [sep] using hgapTwoWidth)
        hlocalLower hlocalUpper
        (by simpa [xLowerCurve] using hxLowerRange)
        (by simpa [xUpperCurve] using hxUpperRange)
  have hxBelowBall : xBelow ∈ Metric.ball v ε := by
    have hxGood := hUGood hxBelowBand.1
    apply hboxBall
    refine ⟨hxGood.1, ?_⟩
    have hxSep :
        sep (k.sweepCoord xBelow) ∈
          Set.Ioo width (bBase / 2) :=
      hxGood.2.2
    change
      k.crossCoord xBelow - gUpper (k.sweepCoord xBelow) ∈
        Set.Ioo (-bBase) bBase
    have hidentity :
        k.crossCoord xBelow - gUpper (k.sweepCoord xBelow) =
          (k.crossCoord xBelow - gLower (k.sweepCoord xBelow)) -
            sep (k.sweepCoord xBelow) := by
      simp only [sep]
      ring
    rw [hidentity]
    constructor <;> linarith [hxBelowBand.2.1, hxBelowBand.2.2,
      hxSep.1, hxSep.2, hwidthBase]
  have hxBetweenBall : xBetween ∈ Metric.ball v ε := by
    have hxGood := hUGood hxBetweenUpperBand.1
    apply hboxBall
    exact
      ⟨hxGood.1,
        ⟨(neg_lt_neg hwidthBase).trans hxBetweenUpperBand.2.1,
          hxBetweenUpperBand.2.2.trans hbBase⟩⟩
  have hxAboveBall : xAbove ∈ Metric.ball v ε := by
    have hxGood := hUGood hxAboveBand.1
    apply hboxBall
    exact
      ⟨hxGood.1,
        ⟨(neg_lt_zero.mpr hbBase).trans hxAboveBand.2.1,
          hxAboveBand.2.2.trans hwidthBase⟩⟩
  exact
    ⟨{
      radius := η
      width := width
      radius_pos := hη
      width_pos := hwidth
      lower_model := by simpa [U] using hlocalLower
      upper_model := by simpa [U] using hlocalUpper
      below := xBelow
      between := xBetween
      above := xAbove
      below_mem := by simpa [U] using hxBelowBand
      between_lower_mem := by simpa [U] using hxBetweenLowerBand
      between_upper_mem := by simpa [U] using hxBetweenUpperBand
      above_mem := by simpa [U] using hxAboveBand
      below_sweep := hxBelowSweep
      between_sweep := hxBetweenSweep
      above_sweep := hxAboveSweep
      below_off := hxBelowOff
      between_off := hxBetweenOff
      above_off := hxAboveOff
      outer_same := hOuter
      between_below_opposite := hMiddleBelow
      between_above_opposite := hMiddleAbove
    }, hxBelowBall, hxBetweenBall, hxAboveBall⟩

/-- The side-only projection of `orderedLocalUnionSamples_nonempty`. -/
lemma exists_ordered_side_samples_of_local_union
    (k : SectorIndex)
    {gLower gUpper : ℝ → ℝ}
    (hgLower : Continuous gLower)
    (hgUpper : Continuous gUpper)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {v : Plane} {ε uBase aBase bBase lBound uBound u : ℝ}
    (hbBase : 0 < bBase)
    (huInitial : u ∈ Set.Ioo (uBase - aBase) (uBase + aBase))
    (huOverlap : u ∈ Set.Ioo lBound uBound)
    (horder : gLower u < gUpper u)
    (hgapSmall : gUpper u - gLower u < bBase / 4)
    (hboxBall :
      Submission.SectorLocalSides.graphBand
          k gUpper
          (Set.Ioo (uBase - aBase) (uBase + aBase))
          (Set.Ioo (-bBase) bBase) ⊆
        Metric.ball v ε)
    (hlocalUnion :
      ∀ x ∈ Metric.ball v ε,
        k.sweepCoord x ∈ Set.Ioo lBound uBound →
        (x ∈ Set.range r ↔
          k.crossCoord x = gLower (k.sweepCoord x) ∨
          k.crossCoord x = gUpper (k.sweepCoord x))) :
    ∃ xBelow xBetween xAbove : Plane,
      xBelow ∈ (Set.range r)ᶜ ∧
      xBetween ∈ (Set.range r)ᶜ ∧
      xAbove ∈ (Set.range r)ᶜ ∧
      (xBelow ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xAbove ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r)) ∧
      (xBetween ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xBelow ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) ∧
      (xBetween ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xAbove ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  let D :=
    (orderedLocalUnionSamples_nonempty
      k hgLower hgUpper r hcont hinj hbBase
      huInitial huOverlap horder hgapSmall hboxBall hlocalUnion).choose
  exact
    ⟨D.below, D.between, D.above,
      D.below_off, D.between_off, D.above_off,
      D.outer_same, D.between_below_opposite,
      D.between_above_opposite⟩

end Submission.SectorVertexSides
