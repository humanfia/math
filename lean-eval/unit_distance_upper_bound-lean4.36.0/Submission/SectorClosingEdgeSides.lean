import Submission.SectorEdgePropagation
import Submission.SectorFundamentalSides
import Submission.SectorCorners
import Submission.SectorDartSides

namespace Submission.SectorClosingEdgeSides

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : SectorIndex)
  (hsector :
    F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
  (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
    Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

include hsector hembedded

/-- A fixed pair of transverse samples on the two sides of the closing
edge of a selected fundamental Jordan cycle. -/
structure SideSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) where
  upper : Plane
  lower : Plane
  chartLeft : ℝ
  chartRight : ℝ
  chartWidth : ℝ
  chartWidth_pos : 0 < chartWidth
  upper_sweep_mem :
    k.sweepCoord upper ∈
      Set.Ioo
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple
              (Submission.SectorCorners.nonTreeEdge
                S F hsupport T e)).1.2.1)
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple
              (Submission.SectorCorners.nonTreeEdge
                S F hsupport T e)).1.2.2)
  lower_sweep_mem :
    k.sweepCoord lower ∈
      Set.Ioo
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple
              (Submission.SectorCorners.nonTreeEdge
                S F hsupport T e)).1.2.1)
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple
              (Submission.SectorCorners.nonTreeEdge
                S F hsupport T e)).1.2.2)
  upper_mem :
    upper ∈
      Submission.SectorLocalSides.graphBand
        k
        (k.circleGraph
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple
              (Submission.SectorCorners.nonTreeEdge
                S F hsupport T e)).1.1)
        (Set.Ioo chartLeft chartRight)
        (Set.Ioo 0 chartWidth)
  lower_mem :
    lower ∈
      Submission.SectorLocalSides.graphBand
        k
        (k.circleGraph
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple
              (Submission.SectorCorners.nonTreeEdge
                S F hsupport T e)).1.1)
        (Set.Ioo chartLeft chartRight)
        (Set.Ioo (-chartWidth) 0)
  local_model :
    ∀ x ∈
        Submission.SectorLocalSides.graphBand
          k
          (k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T e)).1.1)
          (Set.Ioo chartLeft chartRight)
          (Set.Ioo (-chartWidth) chartWidth),
      (x ∈
            Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e) ↔
        k.crossCoord x =
          k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T e)).1.1
            (k.sweepCoord x))
  upper_off :
    upper ∈
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))ᶜ
  lower_off :
    lower ∈
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))ᶜ
  upper_iff_lower_not :
    (upper ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
      lower ∉
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)))

lemma sideSamples_nonempty
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Nonempty (SideSamples S F hsupport hsimple k T e) := by
  let ee :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T e
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ee
  obtain ⟨r, x₀, l, u, b, hr, hcont, hinj, _hlu, hb,
      hx₀Sweep, hx₀Range, hx₀Full, hlocal⟩ :=
    Submission.SectorFundamentalSides.exists_local_graph_model
      S F hsupport hsimple k hsector hembedded T e
  subst r
  have hee :
      ee =
        (⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩ :
          ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) := by
    apply Subtype.ext
    rfl
  rw [← hee] at hx₀Sweep hx₀Full hlocal
  let g : ℝ → ℝ := k.circleGraph a.1.1
  let xUpper : Plane :=
    k.pointOfCoords (k.sweepCoord x₀)
      (g (k.sweepCoord x₀) + b / 2)
  let xLower : Plane :=
    k.pointOfCoords (k.sweepCoord x₀)
      (g (k.sweepCoord x₀) - b / 2)
  have hxUpper :
      xUpper ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l u) (Set.Ioo 0 b) := by
    constructor
    · simpa [xUpper] using hx₀Full.1
    · simp only [xUpper, g, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hxLower :
      xLower ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l u) (Set.Ioo (-b) 0) := by
    constructor
    · simpa [xLower] using hx₀Full.1
    · simp only [xLower, g, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hlocal' :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          k.crossCoord x = g (k.sweepCoord x)) := by
    simpa [g, a, ee] using hlocal
  have hxUpperOff :
      xUpper ∈
        (Set.range
          (Submission.FundamentalWalk.jordanCurve
            S F hsupport hsimple T e))ᶜ :=
    Submission.SectorLocalSides.upperBand_subset_compl
      k g
      (Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e)
      hlocal' hb hxUpper
  have hxLowerOff :
      xLower ∈
        (Set.range
          (Submission.FundamentalWalk.jordanCurve
            S F hsupport hsimple T e))ᶜ :=
    Submission.SectorLocalSides.lowerBand_subset_compl
      k g
      (Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e)
      hlocal' hb hxLower
  have hopposite :
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e))) := by
    exact
      Submission.SectorLocalSides.boundedSide_upper_iff_lower_not_of_mem_range
          k (k.continuous_circleGraph a.1.1)
          (Submission.FundamentalWalk.jordanCurve
            S F hsupport hsimple T e)
          hcont hinj hb hlocal' hx₀Range
          (by simpa [g] using hx₀Full)
          hxUpper hxLower
  exact
    ⟨{
      upper := xUpper
      lower := xLower
      chartLeft := l
      chartRight := u
      chartWidth := b
      chartWidth_pos := hb
      upper_sweep_mem := by simpa [xUpper, a, ee] using hx₀Sweep
      lower_sweep_mem := by simpa [xLower, a, ee] using hx₀Sweep
      upper_mem := by simpa [g, a, ee] using hxUpper
      lower_mem := by simpa [g, a, ee] using hxLower
      local_model := by simpa [g, a, ee] using hlocal'
      upper_off := hxUpperOff
      lower_off := hxLowerOff
      upper_iff_lower_not := hopposite
    }⟩

/-- A fixed closing-edge side-sample pair. -/
noncomputable def sideSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    SideSamples S F hsupport hsimple k T e :=
  Classical.choice
    (sideSamples_nonempty
      S F hsupport hsimple k hsector hembedded T e)

/-- The closing-edge samples in the edge-generic interface shared with
walk-edge samples. -/
def SideSamples.toEdgeSideSamples
    {e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)}
    (A : SideSamples S F hsupport hsimple k T e) :
    Submission.SectorDartSides.EdgeSideSamples
      S F hsupport hsimple k T e
        (Submission.SectorCorners.nonTreeEdge S F hsupport T e) where
  upper := A.upper
  lower := A.lower
  chartLeft := A.chartLeft
  chartRight := A.chartRight
  chartWidth := A.chartWidth
  chartWidth_pos := A.chartWidth_pos
  upper_sweep_mem := A.upper_sweep_mem
  lower_sweep_mem := A.lower_sweep_mem
  upper_mem := A.upper_mem
  lower_mem := A.lower_mem
  local_model := A.local_model
  upper_off := A.upper_off
  lower_off := A.lower_off
  upper_iff_lower_not := A.upper_iff_lower_not

/-- The fixed closing-edge pair in the edge-generic interface. -/
noncomputable def edgeSideSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Submission.SectorDartSides.EdgeSideSamples
      S F hsupport hsimple k T e
        (Submission.SectorCorners.nonTreeEdge S F hsupport T e) :=
  (sideSamples
    S F hsupport hsimple k hsector hembedded T e).toEdgeSideSamples

/-- A positive transverse point in any other chart of the closing edge has
the side label of its fixed positive sample. -/
lemma upper_iff_upperBand
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (A : SideSamples S F hsupport hsimple k T e)
    {l u b : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k
            (k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (Submission.SectorCorners.nonTreeEdge
                    S F hsupport T e)).1.1)
            (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          k.crossCoord x =
            k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (Submission.SectorCorners.nonTreeEdge
                    S F hsupport T e)).1.1
              (k.sweepCoord x)))
    {x : Plane}
    (hxSweep :
      k.sweepCoord x ∈
        Set.Ioo
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T e)).1.2.1)
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T e)).1.2.2))
    (hx :
      x ∈
        Submission.SectorLocalSides.graphBand
          k
          (k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T e)).1.1)
          (Set.Ioo l u) (Set.Ioo 0 b)) :
    (A.upper ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
      x ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  exact
    Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
        S F hsupport hsimple k hsector hembedded T e
        (Submission.SectorCorners.nonTreeEdge S F hsupport T e)
        A.chartWidth_pos hb A.local_model hlocal
        A.upper_sweep_mem hxSweep
        (Or.inl ⟨A.upper_mem, hx⟩)

/-- The negative-side analogue of `upper_iff_upperBand`. -/
lemma lower_iff_lowerBand
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (A : SideSamples S F hsupport hsimple k T e)
    {l u b : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k
            (k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (Submission.SectorCorners.nonTreeEdge
                    S F hsupport T e)).1.1)
            (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          k.crossCoord x =
            k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (Submission.SectorCorners.nonTreeEdge
                    S F hsupport T e)).1.1
              (k.sweepCoord x)))
    {x : Plane}
    (hxSweep :
      k.sweepCoord x ∈
        Set.Ioo
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T e)).1.2.1)
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T e)).1.2.2))
    (hx :
      x ∈
        Submission.SectorLocalSides.graphBand
          k
          (k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T e)).1.1)
          (Set.Ioo l u) (Set.Ioo (-b) 0)) :
    (A.lower ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
      x ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  exact
    Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
        S F hsupport hsimple k hsector hembedded T e
        (Submission.SectorCorners.nonTreeEdge S F hsupport T e)
        A.chartWidth_pos hb A.local_model hlocal
        A.lower_sweep_mem hxSweep
        (Or.inr ⟨A.lower_mem, hx⟩)

end Submission.SectorClosingEdgeSides
