import Submission.FundamentalWalk
import Submission.SectorLocalSides
import Submission.SectorRotation

namespace Submission.SectorForestEdgeSides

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

/-- At any prescribed interior sweep coordinate of a forest edge used by
the selected fundamental walk, the explicit fundamental Jordan curve is
exactly the corresponding circle graph in a sufficiently small coordinate
box. -/
theorem exists_local_graph_model_at
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (u₀ : ℝ)
    (hu₀ :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      u₀ ∈ Set.Ioo
        (k.sweepCoord a.1.2.1) (k.sweepCoord a.1.2.2)) :
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple ed
    ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
      ∃ x₀ : Plane, ∃ l u b : ℝ,
        r =
            Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e ∧
        Continuous r ∧ Function.Injective r ∧
        l < u ∧ 0 < b ∧
        x₀ =
          k.pointOfCoords u₀
            (k.circleGraph a.1.1 u₀) ∧
        x₀ ∈ Set.range r ∧
        x₀ ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph a.1.1)
            (Set.Ioo l u) (Set.Ioo (-b) b) ∧
        (∀ x ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph a.1.1)
            (Set.Ioo l u) (Set.Ioo (-b) b),
          (x ∈ Set.range r ↔
            k.crossCoord x =
              k.circleGraph a.1.1 (k.sweepCoord x))) := by
  dsimp only at hu₀ ⊢
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let L := k.sweepCoord a.1.2.1
  let R := k.sweepCoord a.1.2.2
  have hu₀L : L < u₀ := by
    simpa [L, a, ed] using hu₀.1
  have hu₀R : u₀ < R := by
    simpa [R, a, ed] using hu₀.2
  let u₀Ioo : Set.Ioo L R := ⟨u₀, hu₀L, hu₀R⟩
  let u₀Icc : Set.Icc L R :=
    ⟨u₀, hu₀L.le, hu₀R.le⟩
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ed
  let x₀ : Plane :=
    Submission.SectorSweep.sweepGraph
      P a.1 a.2 k haSector.1 haSector.2 u₀Icc
  have hx₀Sweep : k.sweepCoord x₀ = u₀ := by
    simp [x₀, u₀Icc, L, R]
  have hx₀Graph :
      k.crossCoord x₀ = k.circleGraph a.1.1 u₀ := by
    simpa [x₀, u₀Icc, L, R] using
      Submission.SectorSweep.crossCoord_sweepGraph_eq_circleGraph
        P a.1 a.2 k haSector.1 haSector.2 u₀Icc
  have hx₀Interior : x₀ ∈ arcInterior a.1 := by
    simpa [x₀, u₀Ioo, u₀Icc, L, R] using
      Submission.SectorSweep.sweepGraph_mem_arcInterior
        P a.1 a.2 k haSector.1 haSector.2 u₀Ioo
  have hx₀Carrier : x₀ ∈ arcCarrier a.1 :=
    ⟨hx₀Interior.1, hx₀Interior.2.1.le, hx₀Interior.2.2.le⟩
  have hx₀EdgeRange :
      x₀ ∈
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ed) := by
    rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
    simpa [a, ed, Submission.SectorRotation.edgeWitness] using
      hx₀Carrier
  have hx₀ForestRange :
      x₀ ∈
        Set.range
          (Submission.FundamentalWalk.forestPath
            S F hsupport hsimple T e) := by
    exact
      Submission.FundamentalWalk.range_restrictedEdgePath_subset_forestPath_of_dart_edge_mem
          S F hsupport hsimple T e d hd hx₀EdgeRange
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  have hx₀Range : x₀ ∈ Set.range r := by
    dsimp [r]
    rw [Submission.FundamentalWalk.range_jordanCurve
      S F hsupport hsimple T e]
    exact Or.inl hx₀ForestRange
  let otherRanges : Set Plane :=
    ⋃ f :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport),
      if f = ed then ∅
      else
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple f)
  have hotherCompact : IsCompact otherRanges := by
    dsimp [otherRanges]
    apply isCompact_iUnion
    intro f
    by_cases hfed : f = ed
    · simp [hfed]
    · simp only [hfed, if_false]
      exact isCompact_range
        (Submission.RestrictedDrawing.restrictedEdgePath
          S F hsupport hsimple f).continuous
  have hx₀NotOther : x₀ ∉ otherRanges := by
    intro hx₀Other
    obtain ⟨f, hxf⟩ := Set.mem_iUnion.1 hx₀Other
    by_cases hfed : f = ed
    · simp [hfed] at hxf
    · rw [if_neg hfed] at hxf
      have hcommon :=
        Submission.RestrictedDrawing.common_mem_restrictedEdgePath_ranges
            S F hsupport hsimple hembedded (Ne.symm hfed)
            hx₀EdgeRange hxf
      have hx₀P : x₀ ∈ P := by
        rcases hcommon.1 with h | h
        · rw [h]
          exact ed.1.out.1.1.2
        · rw [h]
          exact ed.1.out.2.1.2
      exact
        Set.disjoint_left.1
          (arcInterior_disjoint_points P a.2)
          hx₀Interior hx₀P
  have hopenOther : IsOpen otherRangesᶜ :=
    hotherCompact.isClosed.isOpen_compl
  obtain ⟨ε, hε, hballOther⟩ :=
    Metric.isOpen_iff.1 hopenOther x₀ hx₀NotOther
  have hx₀Coords :
      k.pointOfCoords u₀ (k.circleGraph a.1.1 u₀) = x₀ := by
    calc
      k.pointOfCoords u₀ (k.circleGraph a.1.1 u₀) =
          k.pointOfCoords
            (k.sweepCoord x₀) (k.crossCoord x₀) := by
        rw [hx₀Sweep, hx₀Graph]
      _ = x₀ := k.pointOfCoords_sweepCoord_crossCoord x₀
  obtain ⟨a₀, ha₀, b, hb, hboxBall⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k (k.continuous_circleGraph a.1.1) u₀ hε
  have hboxBall' :
      Submission.SectorLocalSides.graphBand
          k (k.circleGraph a.1.1)
          (Set.Ioo (u₀ - a₀) (u₀ + a₀))
          (Set.Ioo (-b) b) ⊆
        Metric.ball x₀ ε := by
    simpa [hx₀Coords] using hboxBall
  let δL := (u₀ - L) / 2
  let δR := (R - u₀) / 2
  have hδL : 0 < δL := by
    dsimp [δL]
    linarith
  have hδR : 0 < δR := by
    dsimp [δR]
    linarith
  let width := min a₀ (min δL δR)
  have hwidth : 0 < width :=
    lt_min ha₀ (lt_min hδL hδR)
  have hwidthA : width ≤ a₀ :=
    min_le_left _ _
  have hwidthL : width ≤ δL :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hwidthR : width ≤ δR :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmallBig :
      Set.Ioo (u₀ - width) (u₀ + width) ⊆
        Set.Ioo (u₀ - a₀) (u₀ + a₀) := by
    intro z hz
    rcases hz with ⟨hzL, hzR⟩
    constructor <;> linarith
  have hsmallSweep :
      Set.Ioo (u₀ - width) (u₀ + width) ⊆
        Set.Icc L R := by
    intro z hz
    rcases hz with ⟨hzL, hzR⟩
    constructor <;>
      dsimp [δL, δR] at hwidthL hwidthR <;>
      linarith
  have hsmallBall :
      Submission.SectorLocalSides.graphBand
          k (k.circleGraph a.1.1)
          (Set.Ioo (u₀ - width) (u₀ + width))
          (Set.Ioo (-b) b) ⊆
        Metric.ball x₀ ε := by
    exact
      (Submission.SectorLocalSides.graphBand_mono
        k (k.circleGraph a.1.1) hsmallBig
          (fun _ hz => hz)).trans hboxBall'
  have hx₀Box :
      x₀ ∈
        Submission.SectorLocalSides.graphBand
          k (k.circleGraph a.1.1)
          (Set.Ioo (u₀ - width) (u₀ + width))
          (Set.Ioo (-b) b) := by
    constructor
    · rw [hx₀Sweep]
      exact ⟨by linarith, by linarith⟩
    · rw [hx₀Graph, hx₀Sweep]
      exact ⟨by linarith, by linarith⟩
  refine
    ⟨r, x₀, u₀ - width, u₀ + width, b,
      rfl,
      Submission.FundamentalWalk.jordanCurve_continuous
        S F hsupport hsimple T e,
      Submission.FundamentalWalk.jordanCurve_injective
        S F hsupport hsimple T hembedded e,
      by linarith, hb, hx₀Coords.symm, hx₀Range, hx₀Box, ?_⟩
  intro x hxBox
  have hxSweep :
      k.sweepCoord x ∈ Set.Icc L R :=
    hsmallSweep hxBox.1
  have hxNotOther : x ∉ otherRanges :=
    hballOther (hsmallBall hxBox)
  have hxCarrierIff :
      x ∈ arcCarrier a.1 ↔
        k.crossCoord x =
          k.circleGraph a.1.1 (k.sweepCoord x) :=
    Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
        P a.1 a.2 k haSector.1 haSector.2
        (by simpa [L, R] using hxSweep)
  constructor
  · intro hxr
    have hxAll :
        x ∈
          ⋃ f :
              ↥(Submission.PlanarSparsity.restrictedEdges
                S F hsupport),
            Set.range
              (Submission.RestrictedDrawing.restrictedEdgePath
                S F hsupport hsimple f) :=
      Submission.FundamentalWalk.range_jordanCurve_subset_all_restrictedEdge_ranges
          S F hsupport hsimple T e
          (by simpa [r] using hxr)
    obtain ⟨f, hxf⟩ := Set.mem_iUnion.1 hxAll
    by_cases hfed : f = ed
    · subst f
      apply hxCarrierIff.1
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath
        S F hsupport hsimple ed] at hxf
      simpa [a, ed, Submission.SectorRotation.edgeWitness] using hxf
    · exfalso
      apply hxNotOther
      exact Set.mem_iUnion.2
        ⟨f, by simpa [hfed] using hxf⟩
  · intro hxGraph
    have hxCarrier : x ∈ arcCarrier a.1 :=
      hxCarrierIff.2 hxGraph
    have hxEdgeRange :
        x ∈
          Set.range
            (Submission.RestrictedDrawing.restrictedEdgePath
              S F hsupport hsimple ed) := by
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
      simpa [a, ed, Submission.SectorRotation.edgeWitness] using
        hxCarrier
    have hxForest :
        x ∈
          Set.range
            (Submission.FundamentalWalk.forestPath
              S F hsupport hsimple T e) := by
      exact
        Submission.FundamentalWalk.range_restrictedEdgePath_subset_forestPath_of_dart_edge_mem
            S F hsupport hsimple T e d hd hxEdgeRange
    dsimp [r]
    rw [Submission.FundamentalWalk.range_jordanCurve
      S F hsupport hsimple T e]
    exact Or.inl hxForest

/-- The midpoint specialization used by the one-edge side construction. -/
theorem exists_local_graph_model
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).darts) :
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple ed
    ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
      ∃ x₀ : Plane, ∃ l u b : ℝ,
        r =
            Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e ∧
        Continuous r ∧ Function.Injective r ∧
        l < u ∧ 0 < b ∧
        x₀ ∈ Set.range r ∧
        x₀ ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph a.1.1)
            (Set.Ioo l u) (Set.Ioo (-b) b) ∧
        (∀ x ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph a.1.1)
            (Set.Ioo l u) (Set.Ioo (-b) b),
          (x ∈ Set.range r ↔
            k.crossCoord x =
              k.circleGraph a.1.1 (k.sweepCoord x))) := by
  dsimp only
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let L := k.sweepCoord a.1.2.1
  let R := k.sweepCoord a.1.2.2
  have hLR : L < R := by
    simpa [L, R, a, ed] using
      Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
        S F hsupport hsimple k hsector ed
  let u₀ := (L + R) / 2
  have hu₀ :
      u₀ ∈ Set.Ioo
        (k.sweepCoord a.1.2.1) (k.sweepCoord a.1.2.2) := by
    change L < u₀ ∧ u₀ < R
    dsimp [u₀]
    constructor <;> linarith
  obtain ⟨r, x₀, l, u, b, hr, hcont, hinj, hlu, hb,
      _hx₀Coords, hx₀Range, hx₀Box, hlocal⟩ :=
    exists_local_graph_model_at
      S F hsupport hsimple k hsector hembedded T e d
        (List.mem_map.2 ⟨d, hd, rfl⟩) u₀
        (by simpa [ed, a] using hu₀)
  exact
    ⟨r, x₀, l, u, b, hr, hcont, hinj, hlu, hb,
      hx₀Range, hx₀Box, hlocal⟩

/-- Moving transversely across a forest edge of the fundamental walk
switches between the two complementary sides of the fundamental Jordan
curve. -/
theorem exists_opposite_side_samples_of_edge_mem
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    let r :=
      Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e
    ∃ xUpper xLower : Plane,
      Continuous r ∧ Function.Injective r ∧
      xUpper ∈ (Set.range r)ᶜ ∧
      xLower ∈ (Set.range r)ᶜ ∧
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range r) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide
              (Set.range r)) := by
  dsimp only
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let L := k.sweepCoord a.1.2.1
  let R := k.sweepCoord a.1.2.2
  have hLR : L < R := by
    simpa [L, R, a, ed] using
      Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
        S F hsupport hsimple k hsector ed
  let u₀ := (L + R) / 2
  have hu₀ :
      u₀ ∈ Set.Ioo
        (k.sweepCoord a.1.2.1) (k.sweepCoord a.1.2.2) := by
    change L < u₀ ∧ u₀ < R
    dsimp [u₀]
    constructor <;> linarith
  obtain ⟨r, x₀, l, u, b, hr, hcont, hinj, _hlu, hb,
      _hx₀Coords, hx₀range, hx₀full, hlocal⟩ :=
    exists_local_graph_model_at
      S F hsupport hsimple k hsector hembedded T e d hd u₀
        (by simpa [ed, a] using hu₀)
  subst r
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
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
    · simpa [xUpper] using hx₀full.1
    · simp only [xUpper, g, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hxLower :
      xLower ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l u) (Set.Ioo (-b) 0) := by
    constructor
    · simpa [xLower] using hx₀full.1
    · simp only [xLower, g, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hlocal' :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)) := by
    simpa [g, a, ed] using hlocal
  have hxUpperOff :
      xUpper ∈ (Set.range r)ᶜ :=
    Submission.SectorLocalSides.upperBand_subset_compl
      k g r hlocal' hb hxUpper
  have hxLowerOff :
      xLower ∈ (Set.range r)ᶜ :=
    Submission.SectorLocalSides.lowerBand_subset_compl
      k g r hlocal' hb hxLower
  refine
    ⟨xUpper, xLower, hcont, hinj,
      hxUpperOff, hxLowerOff, ?_⟩
  exact
    Submission.SectorLocalSides.boundedSide_upper_iff_lower_not_of_mem_range
        k (k.continuous_circleGraph a.1.1)
        r hcont hinj hb hlocal' hx₀range
        (by simpa [g] using hx₀full)
        hxUpper hxLower

/-- Dart-list membership is the common specialization used by the
fundamental-walk traversal. -/
theorem exists_opposite_side_samples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).darts) :
    let r :=
      Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e
    ∃ xUpper xLower : Plane,
      Continuous r ∧ Function.Injective r ∧
      xUpper ∈ (Set.range r)ᶜ ∧
      xLower ∈ (Set.range r)ᶜ ∧
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range r) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide
              (Set.range r)) := by
  apply
    exists_opposite_side_samples_of_edge_mem
      S F hsupport hsimple k hsector hembedded T e d
  exact List.mem_map.2 ⟨d, hd, rfl⟩

end Submission.SectorForestEdgeSides
