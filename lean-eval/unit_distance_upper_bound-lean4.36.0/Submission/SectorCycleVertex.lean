import Submission.CycleVertexNeighborhood
import Submission.SectorJoinedGraph
import Submission.SectorTangentOrder
import Submission.SectorVertexSides
import Submission.SectorSweep

namespace Submission.SectorCycleVertex

set_option maxHeartbeats 2000000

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
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

include hsector

/-- If the two cycle branches at a vertex extend in opposite sweep
directions, their union is one continuous joined graph in a sufficiently
small box. -/
theorem exists_joined_edge_graph_model
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (v : ↥S)
    (edLeft edRight :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hvLeftEdge : v ∈ edLeft.1.toFinset)
    (_hvRightEdge : v ∈ edRight.1.toFinset)
    (hLeftDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edLeft v)
    (hRightDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edRight v)
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈ Set.range r ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edLeft) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edRight))) :
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple edLeft
    let b :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple edRight
    let u₀ := k.sweepCoord (v.1 : Plane)
    ∃ l u width : ℝ,
      k.sweepCoord a.1.2.1 < l ∧
      u < k.sweepCoord b.1.2.2 ∧
      l < u₀ ∧ u₀ < u ∧ 0 < width ∧
      Continuous
        (Submission.SectorJoinedGraph.joinAt
          u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1)) ∧
      (v.1 : Plane) ∈ Set.range r ∧
      (v.1 : Plane) ∈
        Submission.SectorLocalSides.graphBand
          k
          (Submission.SectorJoinedGraph.joinAt
            u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1))
          (Set.Ioo l u) (Set.Ioo (-width) width) ∧
      (∀ x ∈
        Submission.SectorLocalSides.graphBand
          k
          (Submission.SectorJoinedGraph.joinAt
            u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1))
          (Set.Ioo l u) (Set.Ioo (-width) width),
        (x ∈ Set.range r ↔
          k.crossCoord x =
            Submission.SectorJoinedGraph.joinAt
              u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1)
                (k.sweepCoord x))) := by
  dsimp only
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edLeft
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edRight
  let u₀ := k.sweepCoord (v.1 : Plane)
  have hvA :
      (v.1 : Plane) = a.1.2.2 := by
    simpa [a] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edLeft v hvLeftEdge hLeftDir
  have hvB :
      (v.1 : Plane) = b.1.2.1 := by
    simpa [b, Submission.SectorRotation.IsLeft] using hRightDir
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edLeft
  have hbSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edRight
  have haSweep :
      k.sweepCoord a.1.2.1 <
        k.sweepCoord a.1.2.2 :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector edLeft
  have hbSweep :
      k.sweepCoord b.1.2.1 <
        k.sweepCoord b.1.2.2 :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector edRight
  have haDist : dist (v.1 : Plane) a.1.1 = 1 := by
    rw [hvA]
    exact
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P a.2)).2.2
  have hbDist : dist (v.1 : Plane) b.1.1 = 1 := by
    rw [hvB]
    exact
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P b.2)).2.2
  have hvalueLeft :
      k.circleGraph a.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord haDist
        (by simpa [hvA] using haSector.2)
  have hvalueRight :
      k.circleGraph b.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord hbDist
        (by simpa [hvB] using hbSector.1)
  have hvalue :
      k.circleGraph a.1.1 u₀ =
        k.circleGraph b.1.1 u₀ :=
    hvalueLeft.trans hvalueRight.symm
  let g :=
    Submission.SectorJoinedGraph.joinAt
      u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1)
  have hgContinuous : Continuous g := by
    exact
      Submission.SectorJoinedGraph.continuous_joinAt
        (k.continuous_circleGraph a.1.1)
        (k.continuous_circleGraph b.1.1) hvalue
  obtain ⟨ε, hε, hlocalBall⟩ := hballModel
  have hvCoords :
      k.pointOfCoords u₀ (g u₀) = (v.1 : Plane) := by
    rw [← k.pointOfCoords_sweepCoord_crossCoord (v.1 : Plane)]
    simp [g, u₀, Submission.SectorJoinedGraph.joinAt, hvalueLeft]
  obtain ⟨a₀, ha₀, width, hwidth, hboxBall⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k hgContinuous u₀ hε
  have hboxBall' :
      Submission.SectorLocalSides.graphBand
          k g (Set.Ioo (u₀ - a₀) (u₀ + a₀))
            (Set.Ioo (-width) width) ⊆
        Metric.ball (v.1 : Plane) ε := by
    simpa [hvCoords] using hboxBall
  let δLeft := (u₀ - k.sweepCoord a.1.2.1) / 2
  let δRight := (k.sweepCoord b.1.2.2 - u₀) / 2
  have hδLeft : 0 < δLeft := by
    dsimp [δLeft, u₀]
    rw [hvA]
    linarith
  have hδRight : 0 < δRight := by
    dsimp [δRight, u₀]
    rw [hvB]
    linarith
  let radius := min a₀ (min δLeft δRight)
  have hradius : 0 < radius :=
    lt_min ha₀ (lt_min hδLeft hδRight)
  have hradiusA : radius ≤ a₀ :=
    min_le_left _ _
  have hradiusLeft : radius ≤ δLeft :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hradiusRight : radius ≤ δRight :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmallBig :
      Set.Ioo (u₀ - radius) (u₀ + radius) ⊆
        Set.Ioo (u₀ - a₀) (u₀ + a₀) := by
    intro z hz
    exact
      ⟨lt_of_le_of_lt (sub_le_sub_left hradiusA u₀) hz.1,
        lt_of_lt_of_le hz.2
          (by simpa [add_comm] using add_le_add_left hradiusA u₀)⟩
  have hsmallBall :
      Submission.SectorLocalSides.graphBand
          k g (Set.Ioo (u₀ - radius) (u₀ + radius))
            (Set.Ioo (-width) width) ⊆
        Metric.ball (v.1 : Plane) ε :=
    (Submission.SectorLocalSides.graphBand_mono
      k g hsmallBig (fun _ hz => hz)).trans hboxBall'
  have hvEdgeLeft :
      (v.1 : Plane) ∈
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple edLeft) := by
    rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
    have hvEndpoint :=
      Submission.SectorRotation.edgeWitness_endpoint
        S F hsupport hsimple edLeft v hvLeftEdge
    rcases hvEndpoint with hvEndpoint | hvEndpoint
    · have hvCarrier :
          (v.1 : Plane) ∈
            arcCarrier
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple edLeft).1 := by
        rw [hvEndpoint]
        exact ⟨
            (Finset.mem_filter.1
              (arcWitness_left_mem_neighbors P
                (Submission.SectorRotation.edgeWitness
                  S F hsupport hsimple edLeft).2)).2.2,
          le_rfl, (arcWitness_angle_lt P
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple edLeft).2).le⟩
      simpa [Submission.SectorRotation.edgeWitness] using hvCarrier
    · have hvCarrier :
          (v.1 : Plane) ∈
            arcCarrier
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple edLeft).1 := by
        rw [hvEndpoint]
        exact ⟨
            (Finset.mem_filter.1
              (arcWitness_right_mem_neighbors P
                (Submission.SectorRotation.edgeWitness
                  S F hsupport hsimple edLeft).2)).2.2,
          (arcWitness_angle_lt P
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple edLeft).2).le, le_rfl⟩
      simpa [Submission.SectorRotation.edgeWitness] using hvCarrier
  have hvRange : (v.1 : Plane) ∈ Set.range r := by
    apply
      (hlocalBall (v.1 : Plane)
        (Metric.mem_ball_self hε)).2
    exact Or.inl hvEdgeLeft
  have hvBox :
      (v.1 : Plane) ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo (u₀ - radius) (u₀ + radius))
            (Set.Ioo (-width) width) := by
    constructor
    · change u₀ ∈ Set.Ioo (u₀ - radius) (u₀ + radius)
      exact ⟨by linarith, by linarith⟩
    · simp [g, u₀, Submission.SectorJoinedGraph.joinAt,
        hvalueLeft, hwidth]
  refine
    ⟨u₀ - radius, u₀ + radius, width,
      ?_, ?_,
      by linarith, by linarith, hwidth,
      hgContinuous,
      hvRange, hvBox, ?_⟩
  · dsimp [δLeft] at hradiusLeft
    linarith
  · dsimp [δRight] at hradiusRight
    linarith
  have hrawLocal :
      ∀ x ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo (u₀ - radius) (u₀ + radius))
            (Set.Ioo (-width) width),
        (x ∈ Set.range r ↔
          (k.sweepCoord x ≤ u₀ ∧
              k.crossCoord x =
                k.circleGraph a.1.1 (k.sweepCoord x)) ∨
            (u₀ < k.sweepCoord x ∧
              k.crossCoord x =
                k.circleGraph b.1.1 (k.sweepCoord x))) := by
    intro x hxBox
    have hxBall := hsmallBall hxBox
    rw [hlocalBall x hxBall]
    have hxLeftLower :
        k.sweepCoord a.1.2.1 ≤ k.sweepCoord x := by
      have hx := hxBox.1.1
      dsimp [δLeft] at hradiusLeft
      linarith
    have hxRightUpper :
        k.sweepCoord x ≤ k.sweepCoord b.1.2.2 := by
      have hx := hxBox.1.2
      dsimp [δRight] at hradiusRight
      linarith
    have hleftRangeIff :
        x ∈
              Set.range
                (Submission.RestrictedDrawing.restrictedEdgePath
                  S F hsupport hsimple edLeft) ↔
          k.sweepCoord x ≤ u₀ ∧
            k.crossCoord x =
              k.circleGraph a.1.1 (k.sweepCoord x) := by
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
      change
        x ∈ arcCarrier a.1 ↔
          k.sweepCoord x ≤ u₀ ∧
            k.crossCoord x =
              k.circleGraph a.1.1 (k.sweepCoord x)
      constructor
      · intro hxCarrier
        have hxSweep :=
          Submission.SectorSweep.sweepCoord_mem_Icc_of_mem_arcCarrier
            P a.1 a.2 k haSector.1 haSector.2 hxCarrier
        refine ⟨?_, ?_⟩
        · simpa [u₀, hvA] using hxSweep.2
        · exact
            (Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
                P a.1 a.2 k haSector.1 haSector.2
                ⟨hxSweep.1, hxSweep.2⟩).1 hxCarrier
      · rintro ⟨hxUpper, hxGraph⟩
        apply
          (Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
              P a.1 a.2 k haSector.1 haSector.2
              ⟨hxLeftLower, by simpa [u₀, hvA] using hxUpper⟩).2
        exact hxGraph
    have hrightRangeIff :
        x ∈
              Set.range
                (Submission.RestrictedDrawing.restrictedEdgePath
                  S F hsupport hsimple edRight) ↔
          u₀ ≤ k.sweepCoord x ∧
            k.crossCoord x =
              k.circleGraph b.1.1 (k.sweepCoord x) := by
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
      change
        x ∈ arcCarrier b.1 ↔
          u₀ ≤ k.sweepCoord x ∧
            k.crossCoord x =
              k.circleGraph b.1.1 (k.sweepCoord x)
      constructor
      · intro hxCarrier
        have hxSweep :=
          Submission.SectorSweep.sweepCoord_mem_Icc_of_mem_arcCarrier
            P b.1 b.2 k hbSector.1 hbSector.2 hxCarrier
        refine ⟨?_, ?_⟩
        · simpa [u₀, hvB] using hxSweep.1
        · exact
            (Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
                P b.1 b.2 k hbSector.1 hbSector.2
                ⟨hxSweep.1, hxSweep.2⟩).1 hxCarrier
      · rintro ⟨hxLower, hxGraph⟩
        apply
          (Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
              P b.1 b.2 k hbSector.1 hbSector.2
              ⟨by simpa [u₀, hvB] using hxLower,
                hxRightUpper⟩).2
        exact hxGraph
    rw [hleftRangeIff, hrightRangeIff]
    constructor
    · intro hx
      rcases hx with hxLeft | hxRight
      · exact Or.inl hxLeft
      · by_cases hsweep : u₀ < k.sweepCoord x
        · exact Or.inr ⟨hsweep, hxRight.2⟩
        · left
          have hsweepEq :
              k.sweepCoord x = u₀ :=
            le_antisymm (le_of_not_gt hsweep) hxRight.1
          refine ⟨hsweepEq.le, ?_⟩
          calc
            k.crossCoord x =
                k.circleGraph b.1.1 u₀ := by
              simpa [hsweepEq] using hxRight.2
            _ = k.circleGraph a.1.1 u₀ := hvalue.symm
            _ = k.circleGraph a.1.1 (k.sweepCoord x) := by
              rw [hsweepEq]
    · rintro (hxLeft | hxRight)
      · exact Or.inl hxLeft
      · exact Or.inr ⟨hxRight.1.le, hxRight.2⟩
  exact
    Submission.SectorJoinedGraph.local_eq_joinAt
      k r hrawLocal

/-- Dart-specialized wrapper around `exists_joined_edge_graph_model`. -/
theorem exists_joined_graph_model
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (v : ↥S) (dLeft dRight : T.graph.Dart)
    (hdLeftFst : dLeft.fst = v)
    (hdRightFst : dRight.fst = v)
    (hLeftDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dLeft) v)
    (hRightDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dRight) v)
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈ Set.range r ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dLeft)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dRight)))) :
    let edLeft :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dLeft
    let edRight :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dRight
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple edLeft
    let b :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple edRight
    let u₀ := k.sweepCoord (v.1 : Plane)
    ∃ l u width : ℝ,
      k.sweepCoord a.1.2.1 < l ∧
      u < k.sweepCoord b.1.2.2 ∧
      l < u₀ ∧ u₀ < u ∧ 0 < width ∧
      Continuous
        (Submission.SectorJoinedGraph.joinAt
          u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1)) ∧
      (v.1 : Plane) ∈ Set.range r ∧
      (v.1 : Plane) ∈
        Submission.SectorLocalSides.graphBand
          k
          (Submission.SectorJoinedGraph.joinAt
            u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1))
          (Set.Ioo l u) (Set.Ioo (-width) width) ∧
      (∀ x ∈
        Submission.SectorLocalSides.graphBand
          k
          (Submission.SectorJoinedGraph.joinAt
            u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1))
          (Set.Ioo l u) (Set.Ioo (-width) width),
        (x ∈ Set.range r ↔
          k.crossCoord x =
            Submission.SectorJoinedGraph.joinAt
              u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1)
                (k.sweepCoord x))) := by
  dsimp only
  apply
    exists_joined_edge_graph_model
      S F hsupport hsimple k hsector r v
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dLeft)
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dRight)
  · simp [Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, hdLeftFst, - SimpleGraph.Dart.sym2Mk_fst_snd]
  · simp [Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, hdRightFst, - SimpleGraph.Dart.sym2Mk_fst_snd]
  · exact hLeftDir
  · exact hRightDir
  · exact hballModel

/-- At an internal vertex where the two fundamental-walk branches point in
opposite sweep directions, their joined local graph chart gives explicit
samples in the two complementary sides of the canonical fundamental Jordan
curve. -/
theorem exists_opposite_side_samples_at_internal_vertex
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2)
    (hLeftDir :
      let D :=
        Submission.FundamentalWalk.internalDarts
          S F hsupport hsimple T e v hv hvFirst hvSecond
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T D.left) v)
    (hRightDir :
      let D :=
        Submission.FundamentalWalk.internalDarts
          S F hsupport hsimple T e v hv hvFirst hvSecond
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T D.right) v) :
    let r :=
      Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e
    ∃ xUpper xLower : Plane,
      xUpper ∈ (Set.range r)ᶜ ∧
      xLower ∈ (Set.range r)ᶜ ∧
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  dsimp only at hLeftDir hRightDir ⊢
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  have hLeftDir' :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T D.left) v := by
    simpa [D] using hLeftDir
  have hRightDir' :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T D.right) v := by
    simpa [D] using hRightDir
  have hball :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈ Set.range r ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T D.left)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T D.right))) := by
    simpa [D, r] using
      Submission.CycleVertexNeighborhood.exists_ball_range_eq_two_incident_edges
          S F hsupport hsimple T e v hv hvFirst hvSecond
  have hmodel :=
    exists_joined_graph_model
      S F hsupport hsimple k hsector T r v D.left D.right
        D.left_fst D.right_fst hLeftDir' hRightDir' hball
  dsimp only at hmodel
  obtain
      ⟨l, u, width, _hlArc, _huArc, _hl, _hu, hwidth, hg,
      hvRange, hvFull, hlocal⟩ := hmodel
  let edLeft :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T D.left
  let edRight :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T D.right
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edLeft
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edRight
  let u₀ := k.sweepCoord (v.1 : Plane)
  let g :=
    Submission.SectorJoinedGraph.joinAt
      u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1)
  have hg' : Continuous g := by
    simpa [g, u₀, a, b, edLeft, edRight, D] using hg
  have hvFull' :
      (v.1 : Plane) ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l u) (Set.Ioo (-width) width) := by
    simpa [g, u₀, a, b, edLeft, edRight, D] using hvFull
  have hlocal' :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo l u) (Set.Ioo (-width) width),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)) := by
    simpa [g, u₀, a, b, edLeft, edRight, D] using hlocal
  have hsamples :=
    Submission.SectorLocalSides.exists_opposite_side_samples_of_local_graph
        k hg' r
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_continuous
              S F hsupport hsimple T e)
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_injective
              S F hsupport hsimple T hembedded e)
        hwidth hlocal' hvRange hvFull'
  simpa [r] using hsamples

/-- The exposed chart and canonical opposite-side samples for a pair of
oppositely directed branches. -/
structure JoinedEdgeSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (edLeft edRight :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) where
  leftBound : ℝ
  rightBound : ℝ
  width : ℝ
  left_endpoint_lt_bound :
    k.sweepCoord
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple edLeft).1.2.1 <
      leftBound
  bound_lt_right_endpoint :
    rightBound <
      k.sweepCoord
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple edRight).1.2.2
  left_lt_vertex :
    leftBound < k.sweepCoord (v.1 : Plane)
  vertex_lt_right :
    k.sweepCoord (v.1 : Plane) < rightBound
  width_pos : 0 < width
  joined_continuous :
    Continuous
      (Submission.SectorJoinedGraph.joinAt
        (k.sweepCoord (v.1 : Plane))
        (k.circleGraph
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple edLeft).1.1)
        (k.circleGraph
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple edRight).1.1))
  model :
    ∀ x ∈
        Submission.SectorLocalSides.graphBand
          k
          (Submission.SectorJoinedGraph.joinAt
            (k.sweepCoord (v.1 : Plane))
            (k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple edLeft).1.1)
            (k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple edRight).1.1))
          (Set.Ioo leftBound rightBound)
          (Set.Ioo (-width) width),
      (x ∈
            Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e) ↔
        k.crossCoord x =
          Submission.SectorJoinedGraph.joinAt
            (k.sweepCoord (v.1 : Plane))
            (k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple edLeft).1.1)
            (k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple edRight).1.1)
            (k.sweepCoord x))
  upper : Plane
  lower : Plane
  upper_mem :
    upper ∈
      Submission.SectorLocalSides.graphBand
        k
        (Submission.SectorJoinedGraph.joinAt
          (k.sweepCoord (v.1 : Plane))
          (k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple edLeft).1.1)
          (k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple edRight).1.1))
        (Set.Ioo leftBound rightBound) (Set.Ioo 0 width)
  lower_mem :
    lower ∈
      Submission.SectorLocalSides.graphBand
        k
        (Submission.SectorJoinedGraph.joinAt
          (k.sweepCoord (v.1 : Plane))
          (k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple edLeft).1.1)
          (k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple edRight).1.1))
        (Set.Ioo leftBound rightBound) (Set.Ioo (-width) 0)
  upper_sweep :
    k.sweepCoord upper = k.sweepCoord (v.1 : Plane)
  lower_sweep :
    k.sweepCoord lower = k.sweepCoord (v.1 : Plane)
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
  opposite :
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

/-- Dart-specialized opposite-direction sample data. -/
abbrev JoinedSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dLeft dRight : T.graph.Dart) :=
  JoinedEdgeSamples S F hsupport hsimple k T e v
    (Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dLeft)
    (Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dRight)

/-- The preceding construction only needs two oppositely directed local
branches and the exact two-branch neighborhood model.  This order-free
interface is used when the selected internal darts occur in the reverse
sweep orientation. -/
theorem joinedEdgeSamples_nonempty
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (edLeft edRight :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hvLeft : v ∈ edLeft.1.toFinset)
    (hvRight : v ∈ edRight.1.toFinset)
    (hLeftDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edLeft v)
    (hRightDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edRight v)
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edLeft) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edRight))) :
    Nonempty
      (JoinedEdgeSamples
        S F hsupport hsimple k T e v edLeft edRight) := by
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  have hmodel :=
    exists_joined_edge_graph_model
      S F hsupport hsimple k hsector r v edLeft edRight
        hvLeft hvRight hLeftDir hRightDir
        (by simpa [r] using hballModel)
  dsimp only at hmodel
  obtain
      ⟨l, u, width, hlArc, huArc, hl, hu, hwidth, hg,
      hvRange, hvFull, hlocal⟩ := hmodel
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edLeft
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edRight
  let u₀ := k.sweepCoord (v.1 : Plane)
  let g :=
    Submission.SectorJoinedGraph.joinAt
      u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1)
  have hg' : Continuous g := by
    simpa [g, u₀, a, b] using hg
  have hvFull' :
      (v.1 : Plane) ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l u) (Set.Ioo (-width) width) := by
    simpa [g, u₀, a, b] using hvFull
  have hlocal' :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo l u) (Set.Ioo (-width) width),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)) := by
    simpa [g, u₀, a, b] using hlocal
  obtain
      ⟨xUpper, xLower, hxUpperBand, hxLowerBand,
        hxUpperSweep, hxLowerSweep,
        hxUpperOff, hxLowerOff, hOpposite⟩ :=
    Submission.SectorLocalSides.exists_opposite_side_samples_of_local_graph_with_memberships
        k hg' r
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_continuous
              S F hsupport hsimple T e)
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_injective
              S F hsupport hsimple T hembedded e)
        hwidth hlocal' hvRange hvFull'
  exact
    ⟨{
      leftBound := l
      rightBound := u
      width := width
      left_endpoint_lt_bound := by
        simpa [a] using hlArc
      bound_lt_right_endpoint := by
        simpa [b] using huArc
      left_lt_vertex := hl
      vertex_lt_right := hu
      width_pos := hwidth
      joined_continuous := by
        simpa [g, u₀, a, b] using hg'
      model := by
        simpa [r, g, u₀, a, b] using hlocal'
      upper := xUpper
      lower := xLower
      upper_mem := by
        simpa [g, u₀, a, b] using hxUpperBand
      lower_mem := by
        simpa [g, u₀, a, b] using hxLowerBand
      upper_sweep := by simpa [u₀] using hxUpperSweep
      lower_sweep := by simpa [u₀] using hxLowerSweep
      upper_off := by simpa [r] using hxUpperOff
      lower_off := by simpa [r] using hxLowerOff
      opposite := by simpa [r] using hOpposite
    }⟩

/-- Dart-specialized wrapper around `joinedEdgeSamples_nonempty`. -/
theorem joinedSamples_nonempty
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dLeft dRight : T.graph.Dart)
    (hdLeftFst : dLeft.fst = v)
    (hdRightFst : dRight.fst = v)
    (hLeftDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dLeft) v)
    (hRightDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dRight) v)
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dLeft)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dRight)))) :
    Nonempty
      (JoinedSamples
        S F hsupport hsimple k T e v dLeft dRight) :=
  joinedEdgeSamples_nonempty
    S F hsupport hsimple k hsector T hembedded e v
      (Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dLeft)
      (Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dRight)
      (by
        simp [Submission.RestrictedDrawing.dartRestrictedEdge,
          SimpleGraph.Dart.edge, Sym2.mem_iff, hdLeftFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
      (by
        simp [Submission.RestrictedDrawing.dartRestrictedEdge,
          SimpleGraph.Dart.edge, Sym2.mem_iff, hdRightFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
      hLeftDir hRightDir hballModel

/-- The side-only projection of `joinedSamples_nonempty`. -/
theorem exists_opposite_side_samples_of_joined_graph_model
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dLeft dRight : T.graph.Dart)
    (hdLeftFst : dLeft.fst = v)
    (hdRightFst : dRight.fst = v)
    (hLeftDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dLeft) v)
    (hRightDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dRight) v)
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dLeft)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dRight)))) :
    let r :=
      Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e
    ∃ xUpper xLower : Plane,
      xUpper ∈ (Set.range r)ᶜ ∧
      xLower ∈ (Set.range r)ᶜ ∧
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  dsimp only
  let D :=
    Classical.choice <|
      joinedSamples_nonempty
        S F hsupport hsimple k hsector T hembedded e v
        dLeft dRight hdLeftFst hdRightFst
        hLeftDir hRightDir hballModel
  exact
    ⟨D.upper, D.lower, D.upper_off, D.lower_off, D.opposite⟩

/-- The reverse opposite-sweep ordering of the two selected internal darts
has the same two-side conclusion, after swapping the local branches. -/
theorem exists_opposite_side_samples_at_internal_vertex_swapped
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2)
    (hLeftDir :
      let D :=
        Submission.FundamentalWalk.internalDarts
          S F hsupport hsimple T e v hv hvFirst hvSecond
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T D.left) v)
    (hRightDir :
      let D :=
        Submission.FundamentalWalk.internalDarts
          S F hsupport hsimple T e v hv hvFirst hvSecond
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T D.right) v) :
    let r :=
      Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e
    ∃ xUpper xLower : Plane,
      xUpper ∈ (Set.range r)ᶜ ∧
      xLower ∈ (Set.range r)ᶜ ∧
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  have hLeftDir' :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T D.left) v := by
    simpa only [D] using hLeftDir
  have hRightDir' :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T D.right) v := by
    simpa only [D] using hRightDir
  have hball :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T D.right)) ∨
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T D.left))) := by
    obtain ⟨ε, hε, hlocal⟩ :=
      Submission.CycleVertexNeighborhood.exists_ball_range_eq_two_incident_edges
        S F hsupport hsimple T e v hv hvFirst hvSecond
    refine ⟨ε, hε, ?_⟩
    intro x hx
    rw [hlocal x hx, or_comm]
  exact
    exists_opposite_side_samples_of_joined_graph_model
      S F hsupport hsimple k hsector T hembedded e v
        D.right D.left D.right_fst D.left_fst
        hRightDir' hLeftDir' hball

/-- The exposed local charts for two outgoing branches.  With increasing
tangent keys, the second branch is the lower graph and the first branch is
the upper graph immediately to the right of their common endpoint. -/
structure CommonLeftEdgeSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (edFirst edSecond :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) where
  coord : ℝ
  first_sweep_mem :
    coord ∈
      Set.Ioo
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple edFirst).1.2.1)
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple edFirst).1.2.2)
  second_sweep_mem :
    coord ∈
      Set.Ioo
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple edSecond).1.2.1)
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple edSecond).1.2.2)
  samples :
    Submission.SectorVertexSides.OrderedLocalUnionSamples
      k
      (k.circleGraph
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple edSecond).1.1)
      (k.circleGraph
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple edFirst).1.1)
      (Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e)
      coord

/-- Dart-specialized outgoing two-branch sample data. -/
abbrev CommonLeftSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (dFirst dSecond : T.graph.Dart) :=
  CommonLeftEdgeSamples S F hsupport hsimple k T e
    (Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dFirst)
    (Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dSecond)

/-- Two outgoing cycle branches with increasing tangent keys form two
strictly ordered graphs immediately after their common vertex.  The sample
coordinate may be required to lie below any prescribed bound to the right
of the vertex. -/
theorem commonLeftEdgeSamples_nonempty_with_bound
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (edFirst edSecond :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hFirstLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edFirst v)
    (hSecondLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edSecond v)
    (hkey :
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v)
    (rightExtra : ℝ)
    (hRightExtra : k.sweepCoord (v.1 : Plane) < rightExtra)
    (ε : ℝ) (hε : 0 < ε)
    (hballModel :
      ∀ x ∈ Metric.ball (v.1 : Plane) ε,
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple edFirst) ∨
            x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple edSecond))) :
    ∃ D :
        CommonLeftEdgeSamples
          S F hsupport hsimple k T e edFirst edSecond,
      D.coord < rightExtra ∧
      (∀ x ∈ Metric.ball (v.1 : Plane) ε,
        k.sweepCoord x ∈
            Set.Ioo (k.sweepCoord (v.1 : Plane))
              (min
                (k.sweepCoord
                  (Submission.SectorRotation.edgeWitness
                    S F hsupport hsimple edFirst).1.2.2)
                (k.sweepCoord
                  (Submission.SectorRotation.edgeWitness
                    S F hsupport hsimple edSecond).1.2.2)) →
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            k.crossCoord x =
                k.circleGraph
                  (Submission.SectorRotation.edgeWitness
                    S F hsupport hsimple edSecond).1.1
                  (k.sweepCoord x) ∨
              k.crossCoord x =
                k.circleGraph
                  (Submission.SectorRotation.edgeWitness
                    S F hsupport hsimple edFirst).1.1
                  (k.sweepCoord x))) ∧
      D.samples.below ∈ Metric.ball (v.1 : Plane) ε ∧
      D.samples.between ∈ Metric.ball (v.1 : Plane) ε ∧
      D.samples.above ∈ Metric.ball (v.1 : Plane) ε := by
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edFirst
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edSecond
  let uBase := k.sweepCoord (v.1 : Plane)
  have hvA : (v.1 : Plane) = a.1.2.1 := by
    simpa [a, Submission.SectorRotation.IsLeft] using
      hFirstLeft
  have hvB : (v.1 : Plane) = b.1.2.1 := by
    simpa [b, Submission.SectorRotation.IsLeft] using
      hSecondLeft
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edFirst
  have hbSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edSecond
  have haSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector edFirst
  have hbSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector edSecond
  have haDist : dist (v.1 : Plane) a.1.1 = 1 := by
    rw [hvA]
    exact
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P a.2)).2.2
  have hbDist : dist (v.1 : Plane) b.1.1 = 1 := by
    rw [hvB]
    exact
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P b.2)).2.2
  have hvalueA :
      k.circleGraph a.1.1 uBase =
        k.crossCoord (v.1 : Plane) := by
    simpa [uBase] using
      k.circleGraph_sweepCoord_eq_crossCoord haDist
        (by simpa [hvA] using haSector.1)
  have hvalueB :
      k.circleGraph b.1.1 uBase =
        k.crossCoord (v.1 : Plane) := by
    simpa [uBase] using
      k.circleGraph_sweepCoord_eq_crossCoord hbDist
        (by simpa [hvB] using hbSector.1)
  have hkey' :
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v := by
    exact hkey
  have hangle :
      angleFrom a.1.1 a.1.2.1 <
        angleFrom b.1.1 b.1.2.1 := by
    simpa [a, b] using
      Submission.SectorRotation.angleFrom_left_lt_of_edgeGermKey_lt
        S F hsupport hsimple edFirst edSecond v
          hFirstLeft hSecondLeft hkey'
  let rightBound :=
    min (k.sweepCoord a.1.2.2)
      (k.sweepCoord b.1.2.2)
  have huBaseRight : uBase < rightBound := by
    apply lt_min
    · simpa [uBase, hvA] using haSweep
    · simpa [uBase, hvB] using hbSweep
  have hvCoords :
      k.pointOfCoords uBase
          (k.circleGraph a.1.1 uBase) =
        (v.1 : Plane) := by
    calc
      k.pointOfCoords uBase
            (k.circleGraph a.1.1 uBase) =
          k.pointOfCoords
            (k.sweepCoord (v.1 : Plane))
            (k.crossCoord (v.1 : Plane)) := by
        rw [hvalueA]
      _ = (v.1 : Plane) :=
        k.pointOfCoords_sweepCoord_crossCoord _
  obtain ⟨aBase, haBase, bBase, hbBase, hboxBall⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k (k.continuous_circleGraph a.1.1) uBase hε
  have hboxBall' :
      Submission.SectorLocalSides.graphBand
          k (k.circleGraph a.1.1)
          (Set.Ioo (uBase - aBase) (uBase + aBase))
          (Set.Ioo (-bBase) bBase) ⊆
        Metric.ball (v.1 : Plane) ε := by
    simpa [hvCoords] using hboxBall
  let gap : ℝ → ℝ :=
    fun z => k.circleGraph a.1.1 z -
      k.circleGraph b.1.1 z
  have hgapContinuous : Continuous gap :=
    (k.continuous_circleGraph a.1.1).sub
      (k.continuous_circleGraph b.1.1)
  have hgapBase : gap uBase = 0 := by
    dsimp [gap]
    rw [hvalueA, hvalueB]
    ring
  have huBaseSmall :
      uBase ∈ gap ⁻¹' Set.Iio (bBase / 4) := by
    change gap uBase < bBase / 4
    rw [hgapBase]
    linarith
  have hsmallOpen :
      IsOpen (gap ⁻¹' Set.Iio (bBase / 4)) :=
    isOpen_Iio.preimage hgapContinuous
  obtain ⟨δ, hδ, hδSmall⟩ :=
    Metric.isOpen_iff.1 hsmallOpen uBase huBaseSmall
  let bound :=
    min (uBase + aBase)
      (min rightBound (min (uBase + δ) rightExtra))
  have huBaseBound : uBase < bound := by
    exact
      lt_min (by linarith)
        (lt_min huBaseRight
          (lt_min (by linarith) (by simpa [uBase] using hRightExtra)))
  obtain ⟨u, huBound, horder⟩ :=
    k.exists_circleGraph_order_right
      haDist hbDist
      (by simpa [hvA] using haSector.1)
      (by simpa [hvB] using hbSector.1)
      (by
        simpa only [← hvA, ← hvB] using hangle)
      huBaseBound
  have huInitial :
      u ∈ Set.Ioo (uBase - aBase) (uBase + aBase) := by
    refine ⟨by linarith [huBound.1, haBase], ?_⟩
    exact huBound.2.trans_le (min_le_left _ _)
  have huOverlap : u ∈ Set.Ioo uBase rightBound := by
    refine ⟨huBound.1, ?_⟩
    exact
      huBound.2.trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
  have huDelta : u ∈ Metric.ball uBase δ := by
    rw [Real.ball_eq_Ioo]
    refine ⟨by linarith [huBound.1, hδ], ?_⟩
    exact
      huBound.2.trans_le
        ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))
  have huExtra : u < rightExtra := by
    exact
      huBound.2.trans_le
        ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))
  have hgapSmall :
      k.circleGraph a.1.1 u -
          k.circleGraph b.1.1 u <
        bBase / 4 := by
    exact hδSmall huDelta
  have hlocalUnion :
      ∀ x ∈ Metric.ball (v.1 : Plane) ε,
        k.sweepCoord x ∈ Set.Ioo uBase rightBound →
        (x ∈ Set.range r ↔
          k.crossCoord x =
              k.circleGraph b.1.1 (k.sweepCoord x) ∨
            k.crossCoord x =
              k.circleGraph a.1.1 (k.sweepCoord x)) := by
    intro x hxBall hxOverlap
    have hxFirstSweep :
        k.sweepCoord x ∈
          Set.Icc
            (k.sweepCoord a.1.2.1)
            (k.sweepCoord a.1.2.2) := by
      constructor
      · simpa [uBase, hvA] using hxOverlap.1.le
      · have hx := hxOverlap.2
        dsimp [rightBound] at hx
        exact (lt_min_iff.mp hx).1.le
    have hxSecondSweep :
        k.sweepCoord x ∈
          Set.Icc
            (k.sweepCoord b.1.2.1)
            (k.sweepCoord b.1.2.2) := by
      constructor
      · simpa [uBase, hvB] using hxOverlap.1.le
      · have hx := hxOverlap.2
        dsimp [rightBound] at hx
        exact (lt_min_iff.mp hx).2.le
    have hfirstRangeIff :
        x ∈
              Set.range
                (Submission.RestrictedDrawing.restrictedEdgePath
                  S F hsupport hsimple edFirst) ↔
          k.crossCoord x =
            k.circleGraph a.1.1 (k.sweepCoord x) := by
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
      change
        x ∈ arcCarrier a.1 ↔
          k.crossCoord x =
            k.circleGraph a.1.1 (k.sweepCoord x)
      exact
        Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
            P a.1 a.2 k haSector.1 haSector.2 hxFirstSweep
    have hsecondRangeIff :
        x ∈
              Set.range
                (Submission.RestrictedDrawing.restrictedEdgePath
                  S F hsupport hsimple edSecond) ↔
          k.crossCoord x =
            k.circleGraph b.1.1 (k.sweepCoord x) := by
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
      change
        x ∈ arcCarrier b.1 ↔
          k.crossCoord x =
            k.circleGraph b.1.1 (k.sweepCoord x)
      exact
        Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
            P b.1 b.2 k hbSector.1 hbSector.2 hxSecondSweep
    rw [hballModel x hxBall, hfirstRangeIff,
      hsecondRangeIff, or_comm]
  have hsamples :=
    Submission.SectorVertexSides.orderedLocalUnionSamples_nonempty
        k
        (k.continuous_circleGraph b.1.1)
        (k.continuous_circleGraph a.1.1)
        r
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_continuous
              S F hsupport hsimple T e)
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_injective
              S F hsupport hsimple T hembedded e)
        hbBase huInitial huOverlap horder hgapSmall
        hboxBall' hlocalUnion
  obtain
      ⟨Dlocal, hBelowBall, hBetweenBall, hAboveBall⟩ :=
    hsamples
  let D :
      CommonLeftEdgeSamples
        S F hsupport hsimple k T e edFirst edSecond :=
    {
      coord := u
      first_sweep_mem := by
        constructor
        · simpa [uBase, hvA] using huOverlap.1
        · exact huOverlap.2.trans_le (min_le_left _ _)
      second_sweep_mem := by
        constructor
        · simpa [uBase, hvB] using huOverlap.1
        · exact huOverlap.2.trans_le (min_le_right _ _)
      samples := by simpa [r, a, b] using Dlocal
    }
  refine
    ⟨D, huExtra, ?_, ?_, ?_, ?_⟩
  · simpa [r, a, b, uBase, rightBound] using
      hlocalUnion
  · simpa [D, r, a, b] using hBelowBall
  · simpa [D, r, a, b] using hBetweenBall
  · simpa [D, r, a, b] using hAboveBall

/-- Dart-specialized wrapper around
`commonLeftEdgeSamples_nonempty_with_bound`. -/
theorem commonLeftSamples_nonempty_with_bound
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hFirstLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dFirst) v)
    (hSecondLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) v)
    (hkey :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond)
    (rightExtra : ℝ)
    (hRightExtra : k.sweepCoord (v.1 : Plane) < rightExtra)
    (ε : ℝ) (hε : 0 < ε)
    (hballModel :
      ∀ x ∈ Metric.ball (v.1 : Plane) ε,
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple
                      (Submission.RestrictedDrawing.dartRestrictedEdge
                        S F hsupport T dFirst)) ∨
            x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dSecond)))) :
    ∃ D :
        CommonLeftSamples
          S F hsupport hsimple k T e dFirst dSecond,
      D.coord < rightExtra := by
  obtain ⟨D, hD, _⟩ :=
    commonLeftEdgeSamples_nonempty_with_bound
      S F hsupport hsimple k hsector T hembedded e v
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dFirst)
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dSecond)
        hFirstLeft hSecondLeft
        (by
          simpa [Submission.SectorRotation.dartGermKey,
            hdFirstFst, hdSecondFst] using hkey)
        rightExtra hRightExtra ε hε hballModel
  exact ⟨D, hD⟩

/-- The unbounded interface used when no third incident branch is present. -/
theorem commonLeftSamples_nonempty
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hFirstLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dFirst) v)
    (hSecondLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) v)
    (hkey :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond)
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dFirst)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dSecond)))) :
    Nonempty
      (CommonLeftSamples S F hsupport hsimple k T e dFirst dSecond) := by
  let edFirst :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dFirst
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edFirst
  have hvA : (v.1 : Plane) = a.1.2.1 := by
    simpa [a, edFirst, Submission.SectorRotation.IsLeft] using
      hFirstLeft
  have hRight :
      k.sweepCoord (v.1 : Plane) < k.sweepCoord a.1.2.2 := by
    rw [hvA]
    exact
      Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
        S F hsupport hsimple k hsector edFirst
  obtain ⟨ε, hε, hlocalBall⟩ := hballModel
  obtain ⟨D, _hBound⟩ :=
    commonLeftSamples_nonempty_with_bound
      S F hsupport hsimple k hsector T hembedded e v
        dFirst dSecond hdFirstFst hdSecondFst
        hFirstLeft hSecondLeft hkey
        (k.sweepCoord a.1.2.2) hRight ε hε hlocalBall
  exact ⟨D⟩

/-- The side-only projection of `commonLeftSamples_nonempty`. -/
theorem exists_ordered_side_samples_of_common_left
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hFirstLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dFirst) v)
    (hSecondLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) v)
    (hkey :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond)
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dFirst)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dSecond)))) :
    let r :=
      Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e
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
  dsimp only
  let D :=
    Classical.choice <|
      commonLeftSamples_nonempty
        S F hsupport hsimple k hsector T hembedded e v
        dFirst dSecond hdFirstFst hdSecondFst
        hFirstLeft hSecondLeft hkey hballModel
  exact
    ⟨D.samples.below, D.samples.between, D.samples.above,
      D.samples.below_off, D.samples.between_off, D.samples.above_off,
      D.samples.outer_same, D.samples.between_below_opposite,
      D.samples.between_above_opposite⟩

/-- The exposed local charts for two incoming branches.  With increasing
tangent keys, the first branch is the lower graph and the second branch is
the upper graph immediately to the left of their common endpoint. -/
structure CommonRightEdgeSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (edFirst edSecond :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) where
  coord : ℝ
  first_sweep_mem :
    coord ∈
      Set.Ioo
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple edFirst).1.2.1)
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple edFirst).1.2.2)
  second_sweep_mem :
    coord ∈
      Set.Ioo
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple edSecond).1.2.1)
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple edSecond).1.2.2)
  samples :
    Submission.SectorVertexSides.OrderedLocalUnionSamples
      k
      (k.circleGraph
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple edFirst).1.1)
      (k.circleGraph
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple edSecond).1.1)
      (Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e)
      coord

/-- Dart-specialized incoming two-branch sample data. -/
abbrev CommonRightSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (dFirst dSecond : T.graph.Dart) :=
  CommonRightEdgeSamples S F hsupport hsimple k T e
    (Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dFirst)
    (Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dSecond)

/-- The incoming analogue of
`commonLeftSamples_nonempty_with_bound`.  The sample coordinate may be
required to lie above any prescribed bound to the left of the vertex. -/
theorem commonRightEdgeSamples_nonempty_with_bound
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (edFirst edSecond :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hvFirst : v ∈ edFirst.1.toFinset)
    (hvSecond : v ∈ edSecond.1.toFinset)
    (hFirstRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edFirst v)
    (hSecondRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edSecond v)
    (hkey :
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v)
    (leftExtra : ℝ)
    (hLeftExtra : leftExtra < k.sweepCoord (v.1 : Plane))
    (ε : ℝ) (hε : 0 < ε)
    (hballModel :
      ∀ x ∈ Metric.ball (v.1 : Plane) ε,
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple edFirst) ∨
            x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple edSecond))) :
    ∃ D :
        CommonRightEdgeSamples
          S F hsupport hsimple k T e edFirst edSecond,
      leftExtra < D.coord ∧
      (∀ x ∈ Metric.ball (v.1 : Plane) ε,
        k.sweepCoord x ∈
            Set.Ioo
              (max
                (k.sweepCoord
                  (Submission.SectorRotation.edgeWitness
                    S F hsupport hsimple edFirst).1.2.1)
                (k.sweepCoord
                  (Submission.SectorRotation.edgeWitness
                    S F hsupport hsimple edSecond).1.2.1))
              (k.sweepCoord (v.1 : Plane)) →
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            k.crossCoord x =
                k.circleGraph
                  (Submission.SectorRotation.edgeWitness
                    S F hsupport hsimple edFirst).1.1
                  (k.sweepCoord x) ∨
              k.crossCoord x =
                k.circleGraph
                  (Submission.SectorRotation.edgeWitness
                    S F hsupport hsimple edSecond).1.1
                  (k.sweepCoord x))) ∧
      D.samples.below ∈ Metric.ball (v.1 : Plane) ε ∧
      D.samples.between ∈ Metric.ball (v.1 : Plane) ε ∧
      D.samples.above ∈ Metric.ball (v.1 : Plane) ε := by
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edFirst
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edSecond
  let uBase := k.sweepCoord (v.1 : Plane)
  have hvA : (v.1 : Plane) = a.1.2.2 := by
    simpa [a] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edFirst v hvFirst hFirstRight
  have hvB : (v.1 : Plane) = b.1.2.2 := by
    simpa [b] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edSecond v hvSecond hSecondRight
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edFirst
  have hbSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edSecond
  have haSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector edFirst
  have hbSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector edSecond
  have haDist : dist (v.1 : Plane) a.1.1 = 1 := by
    rw [hvA]
    exact
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P a.2)).2.2
  have hbDist : dist (v.1 : Plane) b.1.1 = 1 := by
    rw [hvB]
    exact
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P b.2)).2.2
  have hvalueA :
      k.circleGraph a.1.1 uBase =
        k.crossCoord (v.1 : Plane) := by
    simpa [uBase] using
      k.circleGraph_sweepCoord_eq_crossCoord haDist
        (by simpa [hvA] using haSector.2)
  have hvalueB :
      k.circleGraph b.1.1 uBase =
        k.crossCoord (v.1 : Plane) := by
    simpa [uBase] using
      k.circleGraph_sweepCoord_eq_crossCoord hbDist
        (by simpa [hvB] using hbSector.2)
  have hkey' :
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v := by
    exact hkey
  have hangle :
      angleFrom a.1.1 a.1.2.2 <
        angleFrom b.1.1 b.1.2.2 := by
    simpa [a, b] using
      Submission.SectorRotation.angleFrom_right_lt_of_edgeGermKey_lt
        S F hsupport hsimple edFirst edSecond v
          hFirstRight hSecondRight hkey'
  let leftBound :=
    max (k.sweepCoord a.1.2.1)
      (k.sweepCoord b.1.2.1)
  have hleftUBase : leftBound < uBase := by
    apply max_lt
    · simpa [uBase, hvA] using haSweep
    · simpa [uBase, hvB] using hbSweep
  have hvCoords :
      k.pointOfCoords uBase
          (k.circleGraph b.1.1 uBase) =
        (v.1 : Plane) := by
    calc
      k.pointOfCoords uBase
            (k.circleGraph b.1.1 uBase) =
          k.pointOfCoords
            (k.sweepCoord (v.1 : Plane))
            (k.crossCoord (v.1 : Plane)) := by
        rw [hvalueB]
      _ = (v.1 : Plane) :=
        k.pointOfCoords_sweepCoord_crossCoord _
  obtain ⟨aBase, haBase, bBase, hbBase, hboxBall⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k (k.continuous_circleGraph b.1.1) uBase hε
  have hboxBall' :
      Submission.SectorLocalSides.graphBand
          k (k.circleGraph b.1.1)
          (Set.Ioo (uBase - aBase) (uBase + aBase))
          (Set.Ioo (-bBase) bBase) ⊆
        Metric.ball (v.1 : Plane) ε := by
    simpa [hvCoords] using hboxBall
  let gap : ℝ → ℝ :=
    fun z => k.circleGraph b.1.1 z -
      k.circleGraph a.1.1 z
  have hgapContinuous : Continuous gap :=
    (k.continuous_circleGraph b.1.1).sub
      (k.continuous_circleGraph a.1.1)
  have hgapBase : gap uBase = 0 := by
    dsimp [gap]
    rw [hvalueA, hvalueB]
    ring
  have huBaseSmall :
      uBase ∈ gap ⁻¹' Set.Iio (bBase / 4) := by
    change gap uBase < bBase / 4
    rw [hgapBase]
    linarith
  have hsmallOpen :
      IsOpen (gap ⁻¹' Set.Iio (bBase / 4)) :=
    isOpen_Iio.preimage hgapContinuous
  obtain ⟨δ, hδ, hδSmall⟩ :=
    Metric.isOpen_iff.1 hsmallOpen uBase huBaseSmall
  let bound :=
    max (uBase - aBase)
      (max leftBound (max (uBase - δ) leftExtra))
  have hboundUBase : bound < uBase := by
    exact
      max_lt (by linarith)
        (max_lt hleftUBase
          (max_lt (by linarith) (by simpa [uBase] using hLeftExtra)))
  obtain ⟨u, huBound, horder⟩ :=
    k.exists_circleGraph_order_left
      haDist hbDist
      (by simpa [hvA] using haSector.2)
      (by simpa [hvB] using hbSector.2)
      (by
        simpa only [← hvA, ← hvB] using hangle)
      hboundUBase
  have hboundInitial : uBase - aBase ≤ bound :=
    le_max_left _ _
  have hboundLeft : leftBound ≤ bound := by
    exact
      (le_max_left _ _).trans (le_max_right _ _)
  have hboundDelta : uBase - δ ≤ bound := by
    exact
      (le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have hboundExtra : leftExtra ≤ bound := by
    exact
      (le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have huInitial :
      u ∈ Set.Ioo (uBase - aBase) (uBase + aBase) := by
    refine ⟨hboundInitial.trans_lt huBound.1, ?_⟩
    linarith [huBound.2, haBase]
  have huOverlap : u ∈ Set.Ioo leftBound uBase := by
    exact ⟨hboundLeft.trans_lt huBound.1, huBound.2⟩
  have huDelta : u ∈ Metric.ball uBase δ := by
    rw [Real.ball_eq_Ioo]
    exact
      ⟨hboundDelta.trans_lt huBound.1,
        by linarith [huBound.2, hδ]⟩
  have hgapSmall :
      k.circleGraph b.1.1 u -
          k.circleGraph a.1.1 u <
        bBase / 4 := by
    exact hδSmall huDelta
  have hlocalUnion :
      ∀ x ∈ Metric.ball (v.1 : Plane) ε,
        k.sweepCoord x ∈ Set.Ioo leftBound uBase →
        (x ∈ Set.range r ↔
          k.crossCoord x =
              k.circleGraph a.1.1 (k.sweepCoord x) ∨
            k.crossCoord x =
              k.circleGraph b.1.1 (k.sweepCoord x)) := by
    intro x hxBall hxOverlap
    have hxFirstSweep :
        k.sweepCoord x ∈
          Set.Icc
            (k.sweepCoord a.1.2.1)
            (k.sweepCoord a.1.2.2) := by
      constructor
      · have hx := hxOverlap.1
        dsimp [leftBound] at hx
        exact (max_lt_iff.mp hx).1.le
      · simpa [uBase, hvA] using hxOverlap.2.le
    have hxSecondSweep :
        k.sweepCoord x ∈
          Set.Icc
            (k.sweepCoord b.1.2.1)
            (k.sweepCoord b.1.2.2) := by
      constructor
      · have hx := hxOverlap.1
        dsimp [leftBound] at hx
        exact (max_lt_iff.mp hx).2.le
      · simpa [uBase, hvB] using hxOverlap.2.le
    have hfirstRangeIff :
        x ∈
              Set.range
                (Submission.RestrictedDrawing.restrictedEdgePath
                  S F hsupport hsimple edFirst) ↔
          k.crossCoord x =
            k.circleGraph a.1.1 (k.sweepCoord x) := by
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
      change
        x ∈ arcCarrier a.1 ↔
          k.crossCoord x =
            k.circleGraph a.1.1 (k.sweepCoord x)
      exact
        Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
            P a.1 a.2 k haSector.1 haSector.2 hxFirstSweep
    have hsecondRangeIff :
        x ∈
              Set.range
                (Submission.RestrictedDrawing.restrictedEdgePath
                  S F hsupport hsimple edSecond) ↔
          k.crossCoord x =
            k.circleGraph b.1.1 (k.sweepCoord x) := by
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
      change
        x ∈ arcCarrier b.1 ↔
          k.crossCoord x =
            k.circleGraph b.1.1 (k.sweepCoord x)
      exact
        Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
            P b.1 b.2 k hbSector.1 hbSector.2 hxSecondSweep
    rw [hballModel x hxBall, hfirstRangeIff,
      hsecondRangeIff]
  have hsamples :=
    Submission.SectorVertexSides.orderedLocalUnionSamples_nonempty
        k
        (k.continuous_circleGraph a.1.1)
        (k.continuous_circleGraph b.1.1)
        r
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_continuous
              S F hsupport hsimple T e)
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_injective
              S F hsupport hsimple T hembedded e)
        hbBase huInitial huOverlap horder hgapSmall
        hboxBall' hlocalUnion
  obtain
      ⟨Dlocal, hBelowBall, hBetweenBall, hAboveBall⟩ :=
    hsamples
  let D :
      CommonRightEdgeSamples
        S F hsupport hsimple k T e edFirst edSecond :=
    {
      coord := u
      first_sweep_mem := by
        constructor
        · have h := huOverlap.1
          dsimp [leftBound] at h
          exact (max_lt_iff.mp h).1
        · simpa [uBase, hvA] using huOverlap.2
      second_sweep_mem := by
        constructor
        · have h := huOverlap.1
          dsimp [leftBound] at h
          exact (max_lt_iff.mp h).2
        · simpa [uBase, hvB] using huOverlap.2
      samples := by simpa [r, a, b] using Dlocal
    }
  refine
    ⟨D, hboundExtra.trans_lt huBound.1, ?_, ?_, ?_, ?_⟩
  · simpa [r, a, b, uBase, leftBound] using
      hlocalUnion
  · simpa [D, r, a, b] using hBelowBall
  · simpa [D, r, a, b] using hBetweenBall
  · simpa [D, r, a, b] using hAboveBall

/-- Dart-specialized wrapper around
`commonRightEdgeSamples_nonempty_with_bound`. -/
theorem commonRightSamples_nonempty_with_bound
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hFirstRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dFirst) v)
    (hSecondRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) v)
    (hkey :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond)
    (leftExtra : ℝ)
    (hLeftExtra : leftExtra < k.sweepCoord (v.1 : Plane))
    (ε : ℝ) (hε : 0 < ε)
    (hballModel :
      ∀ x ∈ Metric.ball (v.1 : Plane) ε,
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple
                      (Submission.RestrictedDrawing.dartRestrictedEdge
                        S F hsupport T dFirst)) ∨
            x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dSecond)))) :
    ∃ D :
        CommonRightSamples
          S F hsupport hsimple k T e dFirst dSecond,
      leftExtra < D.coord := by
  obtain ⟨D, hD, _⟩ :=
    commonRightEdgeSamples_nonempty_with_bound
      S F hsupport hsimple k hsector T hembedded e v
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dFirst)
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dSecond)
        (by
          simp [Submission.RestrictedDrawing.dartRestrictedEdge,
            SimpleGraph.Dart.edge, Sym2.mem_iff, hdFirstFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
        (by
          simp [Submission.RestrictedDrawing.dartRestrictedEdge,
            SimpleGraph.Dart.edge, Sym2.mem_iff, hdSecondFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
        hFirstRight hSecondRight
        (by
          simpa [Submission.SectorRotation.dartGermKey,
            hdFirstFst, hdSecondFst] using hkey)
        leftExtra hLeftExtra ε hε hballModel
  exact ⟨D, hD⟩

/-- The unbounded incoming interface used by the two-branch transport. -/
theorem commonRightSamples_nonempty
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hFirstRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dFirst) v)
    (hSecondRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) v)
    (hkey :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond)
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dFirst)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dSecond)))) :
    Nonempty
      (CommonRightSamples S F hsupport hsimple k T e dFirst dSecond) := by
  let edFirst :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dFirst
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edFirst
  have hvFirstEdge : v ∈ edFirst.1.toFinset := by
    simp [edFirst, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, hdFirstFst, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hvA : (v.1 : Plane) = a.1.2.2 := by
    simpa [a] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edFirst v hvFirstEdge hFirstRight
  have hLeft :
      k.sweepCoord a.1.2.1 < k.sweepCoord (v.1 : Plane) := by
    rw [hvA]
    exact
      Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
        S F hsupport hsimple k hsector edFirst
  obtain ⟨ε, hε, hlocalBall⟩ := hballModel
  obtain ⟨D, _hBound⟩ :=
    commonRightSamples_nonempty_with_bound
      S F hsupport hsimple k hsector T hembedded e v
        dFirst dSecond hdFirstFst hdSecondFst
        hFirstRight hSecondRight hkey
        (k.sweepCoord a.1.2.1) hLeft ε hε hlocalBall
  exact ⟨D⟩

/-- The side-only projection of `commonRightSamples_nonempty`. -/
theorem exists_ordered_side_samples_of_common_right
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hFirstRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dFirst) v)
    (hSecondRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) v)
    (hkey :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond)
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dFirst)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dSecond)))) :
    let r :=
      Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e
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
  dsimp only
  let D :=
    Classical.choice <|
      commonRightSamples_nonempty
        S F hsupport hsimple k hsector T hembedded e v
        dFirst dSecond hdFirstFst hdSecondFst
        hFirstRight hSecondRight hkey hballModel
  exact
    ⟨D.samples.below, D.samples.between, D.samples.above,
      D.samples.below_off, D.samples.between_off, D.samples.above_off,
      D.samples.outer_same, D.samples.between_below_opposite,
      D.samples.between_above_opposite⟩

omit hsector in
/-- The four possible sweep orientations of the two selected branches at an
internal fundamental-walk vertex.  The first two alternatives are handled by
the joined-graph lemmas above; the last two are the two turning-vertex
configurations handled by the two-graph band argument. -/
lemma internalDarts_direction_cases
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2) :
    let D :=
      Submission.FundamentalWalk.internalDarts
        S F hsupport hsimple T e v hv hvFirst hvSecond
    let left :=
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T D.left) v
    let right :=
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T D.right) v
    (¬left ∧ right) ∨ (left ∧ ¬right) ∨
      (left ∧ right) ∨ (¬left ∧ ¬right) := by
  dsimp only
  by_cases hleft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T
              (Submission.FundamentalWalk.internalDarts
                S F hsupport hsimple T e v hv hvFirst hvSecond).left) v
  · by_cases hright :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T
                (Submission.FundamentalWalk.internalDarts
                  S F hsupport hsimple T e v hv hvFirst hvSecond).right) v
    · exact Or.inr (Or.inr (Or.inl ⟨hleft, hright⟩))
    · exact Or.inr (Or.inl ⟨hleft, hright⟩)
  · by_cases hright :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T
                (Submission.FundamentalWalk.internalDarts
                  S F hsupport hsimple T e v hv hvFirst hvSecond).right) v
    · exact Or.inl ⟨hleft, hright⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hleft, hright⟩))

/-- At every internal vertex of the selected fundamental walk, the two
incident branches separate a pair of sufficiently close complementary
samples.  Opposite sweep orientations use one joined graph, while equal
orientations use the ordered two-graph constructions above. -/
theorem exists_opposite_side_samples_at_any_internal_vertex
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2) :
    let r :=
      Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e
    ∃ xUpper xLower : Plane,
      xUpper ∈ (Set.range r)ᶜ ∧
      xLower ∈ (Set.range r)ᶜ ∧
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  dsimp only
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  have hball :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈ Set.range r ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T D.left)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T D.right))) := by
    simpa [D, r] using
      Submission.CycleVertexNeighborhood.exists_ball_range_eq_two_incident_edges
          S F hsupport hsimple T e v hv hvFirst hvSecond
  have hcases :=
    internalDarts_direction_cases
      S F hsupport hsimple T e v hv hvFirst hvSecond
  dsimp only at hcases
  rcases hcases with hOpp | hRest
  · have hsamples :=
      exists_opposite_side_samples_at_internal_vertex
        S F hsupport hsimple k hsector T hembedded
          e v hv hvFirst hvSecond
          (by simpa [D] using hOpp.1)
          (by simpa [D] using hOpp.2)
    simpa [r] using hsamples
  · rcases hRest with hOpp | hRest
    · have hsamples :=
        exists_opposite_side_samples_at_internal_vertex_swapped
          S F hsupport hsimple k hsector T hembedded
            e v hv hvFirst hvSecond
            (by simpa [D] using hOpp.1)
            (by simpa [D] using hOpp.2)
      simpa [r] using hsamples
    · have hfst : D.left.fst = D.right.fst :=
        D.left_fst.trans D.right_fst.symm
      have hkeyNe :
          Submission.SectorRotation.dartGermKey
              S F hsupport hsimple T D.left ≠
            Submission.SectorRotation.dartGermKey
              S F hsupport hsimple T D.right := by
        intro hkeyEq
        have hdartEq :=
          Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T
              D.left D.right hfst hkeyEq
        exact D.edges_ne (congrArg SimpleGraph.Dart.edge hdartEq)
      rcases lt_or_gt_of_ne hkeyNe with hkey | hkey
      · rcases hRest with hBothLeft | hBothRight
        · obtain
            ⟨xBelow, xBetween, _xAbove,
              hxBelow, hxBetween, _hxAbove,
              _hOuter, hMiddle, _hMiddleAbove⟩ :=
            exists_ordered_side_samples_of_common_left
              S F hsupport hsimple k hsector T hembedded
                e v D.left D.right
                D.left_fst D.right_fst
                (by simpa [D] using hBothLeft.1)
                (by simpa [D] using hBothLeft.2)
                hkey
                (by simpa [r] using hball)
          exact
            ⟨xBetween, xBelow, hxBetween, hxBelow,
              by simpa [r] using hMiddle⟩
        · obtain
            ⟨xBelow, xBetween, _xAbove,
              hxBelow, hxBetween, _hxAbove,
              _hOuter, hMiddle, _hMiddleAbove⟩ :=
            exists_ordered_side_samples_of_common_right
              S F hsupport hsimple k hsector T hembedded
                e v D.left D.right
                D.left_fst D.right_fst
                (by simpa [D] using hBothRight.1)
                (by simpa [D] using hBothRight.2)
                hkey
                (by simpa [r] using hball)
          exact
            ⟨xBetween, xBelow, hxBetween, hxBelow,
              by simpa [r] using hMiddle⟩
      · have hballSwapped :
            ∃ ε > 0,
              ∀ x ∈ Metric.ball (v.1 : Plane) ε,
                (x ∈ Set.range r ↔
                  x ∈
                        Set.range
                          (Submission.RestrictedDrawing.restrictedEdgePath
                            S F hsupport hsimple
                              (Submission.RestrictedDrawing.dartRestrictedEdge
                                  S F hsupport T D.right)) ∨
                    x ∈
                        Set.range
                          (Submission.RestrictedDrawing.restrictedEdgePath
                            S F hsupport hsimple
                              (Submission.RestrictedDrawing.dartRestrictedEdge
                                  S F hsupport T D.left))) := by
          obtain ⟨ε, hε, hballLocal⟩ := hball
          refine ⟨ε, hε, ?_⟩
          intro x hx
          constructor
          · intro hcurve
            rcases (hballLocal x hx).mp hcurve with hleft | hright
            · exact Or.inr hleft
            · exact Or.inl hright
          · intro hpaths
            apply (hballLocal x hx).mpr
            rcases hpaths with hright | hleft
            · exact Or.inr hright
            · exact Or.inl hleft
        rcases hRest with hBothLeft | hBothRight
        · obtain
            ⟨xBelow, xBetween, _xAbove,
              hxBelow, hxBetween, _hxAbove,
              _hOuter, hMiddle, _hMiddleAbove⟩ :=
            exists_ordered_side_samples_of_common_left
              S F hsupport hsimple k hsector T hembedded
                e v D.right D.left
                D.right_fst D.left_fst
                (by simpa [D] using hBothLeft.2)
                (by simpa [D] using hBothLeft.1)
                hkey
                (by simpa [r] using hballSwapped)
          exact
            ⟨xBetween, xBelow, hxBetween, hxBelow,
              by simpa [r] using hMiddle⟩
        · obtain
            ⟨xBelow, xBetween, _xAbove,
              hxBelow, hxBetween, _hxAbove,
              _hOuter, hMiddle, _hMiddleAbove⟩ :=
            exists_ordered_side_samples_of_common_right
              S F hsupport hsimple k hsector T hembedded
                e v D.right D.left
                D.right_fst D.left_fst
                (by simpa [D] using hBothRight.2)
                (by simpa [D] using hBothRight.1)
                hkey
                (by simpa [r] using hballSwapped)
          exact
            ⟨xBetween, xBelow, hxBetween, hxBelow,
              by simpa [r] using hMiddle⟩

end Submission.SectorCycleVertex
