import Submission.SectorNonTreeClassification
import Submission.SectorInternalRotation

namespace Submission.SectorNonTreeCornerMatch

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

private abbrev CurveSide
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (x : Plane) : Prop :=
  x ∈
    Submission.JordanSignedDistance.boundedSide
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))

set_option maxHeartbeats 2000000 in
/-- The forest corner immediately after a virtual non-tree germ has the
same Jordan-side label as the represented non-tree arc at every internal
vertex of the fundamental walk. -/
theorem cornerSide_iff_oneThird_of_internal_next
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (v : ↥S) (hvf : v ∈ f.1.toFinset)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2)
    (corner : T.graph.Dart)
    (hcornerFst : corner.fst = v)
    (hnext :
      ∀ dFirst dSecond : T.graph.Dart,
        dFirst.fst = v →
        dSecond.fst = v →
        Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T dFirst <
          Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T dSecond →
        let key :=
          Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T
        let ff :=
          Submission.SectorCorners.nonTreeEdge S F hsupport T f
        Submission.SectorRotation.edgeGermKey
              S F hsupport hsimple ff v ∈
            Set.Ioo (key dFirst) (key dSecond) ↔
          key corner ∈ Set.Ioc (key dFirst) (key dSecond)) :
    Submission.SectorDartSides.cornerSide
          S F hsupport hsimple k hsector hembedded T e corner ↔
      Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple
              (Submission.SectorCorners.nonTreeEdge
                S F hsupport T f)
              Submission.DrawingPaths.oneThird ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) := by
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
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
                          S F hsupport T D.left)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T D.right))) := by
    simpa [D] using
      Submission.CycleVertexNeighborhood.exists_ball_range_eq_two_incident_edges
          S F hsupport hsimple T e v hv hvFirst hvSecond
  have hballSwap :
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
    obtain ⟨ε, hε, hlocal⟩ := hball
    refine ⟨ε, hε, ?_⟩
    intro x hx
    rw [hlocal x hx, or_comm]
  have hcases :=
    Submission.SectorCycleVertex.internalDarts_direction_cases
      S F hsupport hsimple T e v hv hvFirst hvSecond
  dsimp only at hcases
  rcases hcases with hOpp | hRest
  · have hkey :
        Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T D.left <
          Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T D.right := by
      have h :=
        Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
          S F hsupport hsimple k hsector
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T D.left)
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T D.right) v
            (by simpa [D] using hOpp.1)
            (by simpa [D] using hOpp.2)
      simpa [Submission.SectorRotation.dartGermKey,
        D.left_fst, D.right_fst] using h
    have hforest :=
      (Submission.SectorOppositeRotation.rotation_transport_and_classification_of_opposite
          S F hsupport hsimple k hsector hembedded T
            e v D.left D.right D.left_fst D.right_fst
            D.left_edge_mem D.right_edge_mem D.edges_ne
            D.incident_edge_eq
            (by simpa [D] using hOpp.1)
            (by simpa [D] using hOpp.2) hball).2
        corner hcornerFst
    have hsample :=
      Submission.SectorNonTreeClassification.opposite_sample_classification
          S F hsupport hsimple k hsector hembedded T
            e f hef v hvf D.left D.right
            D.left_fst D.right_fst
            D.left_edge_mem D.right_edge_mem
            (by simpa [D] using hOpp.1)
            (by simpa [D] using hOpp.2) hball
    have horder :=
      hnext D.left D.right D.left_fst D.right_fst hkey
    simpa [CurveSide] using (show
      Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e corner ↔
        CurveSide S F hsupport hsimple T e
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple
              (Submission.SectorCorners.nonTreeEdge
                S F hsupport T f)
              Submission.DrawingPaths.oneThird) by
      tauto)
  · rcases hRest with hOpp | hSame
    · have hkey :
          Submission.SectorRotation.dartGermKey
              S F hsupport hsimple T D.right <
            Submission.SectorRotation.dartGermKey
              S F hsupport hsimple T D.left := by
        have h :=
          Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
            S F hsupport hsimple k hsector
              (Submission.RestrictedDrawing.dartRestrictedEdge
                S F hsupport T D.right)
              (Submission.RestrictedDrawing.dartRestrictedEdge
                S F hsupport T D.left) v
              (by simpa [D] using hOpp.2)
              (by simpa [D] using hOpp.1)
        simpa [Submission.SectorRotation.dartGermKey,
          D.left_fst, D.right_fst] using h
      have hforest :=
        (Submission.SectorOppositeRotation.rotation_transport_and_classification_of_opposite
            S F hsupport hsimple k hsector hembedded T
              e v D.right D.left D.right_fst D.left_fst
              D.right_edge_mem D.left_edge_mem D.edges_ne.symm
              (by
                intro d hdFst hdMem
                rcases D.incident_edge_eq d hdFst hdMem with h | h
                · exact Or.inr h
                · exact Or.inl h)
              (by simpa [D] using hOpp.2)
              (by simpa [D] using hOpp.1) hballSwap).2
          corner hcornerFst
      have hsample :=
        Submission.SectorNonTreeClassification.opposite_sample_classification
            S F hsupport hsimple k hsector hembedded T
              e f hef v hvf D.right D.left
              D.right_fst D.left_fst
              D.right_edge_mem D.left_edge_mem
              (by simpa [D] using hOpp.2)
              (by simpa [D] using hOpp.1) hballSwap
      have horder :=
        hnext D.right D.left D.right_fst D.left_fst hkey
      simpa [CurveSide] using (show
        Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e corner ↔
          CurveSide S F hsupport hsimple T e
            (Submission.RestrictedDrawing.restrictedEdgePath
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T f)
                Submission.DrawingPaths.oneThird) by
        tauto)
    · rcases hSame with hBothLeft | hBothRight
      · have hkeyNe :
            Submission.SectorRotation.dartGermKey
                S F hsupport hsimple T D.left ≠
              Submission.SectorRotation.dartGermKey
                S F hsupport hsimple T D.right := by
          intro hkey
          have hdart :=
            Submission.SectorRotation.dartGermKey_injective_on_star
              S F hsupport hsimple k hsector T
                D.left D.right
                (D.left_fst.trans D.right_fst.symm) hkey
          exact D.edges_ne (congrArg SimpleGraph.Dart.edge hdart)
        rcases lt_or_gt_of_ne hkeyNe with hkey | hkey
        · have hforest :=
            (Submission.SectorTurningRotation.rotation_transport_and_classification_of_commonLeft
                S F hsupport hsimple k hsector hembedded T
                  e v D.left D.right D.left_fst D.right_fst
                  D.left_edge_mem D.right_edge_mem
                  D.incident_edge_eq
                  (by simpa [D] using hBothLeft.1)
                  (by simpa [D] using hBothLeft.2)
                  hkey hball).2 corner hcornerFst
          have hsample :=
            Submission.SectorNonTreeClassification.commonLeft_sample_classification
                S F hsupport hsimple k hsector hembedded T
                  e f hef v hvf D.left D.right
                  D.left_fst D.right_fst
                  D.left_edge_mem D.right_edge_mem
                  (by simpa [D] using hBothLeft.1)
                  (by simpa [D] using hBothLeft.2)
                  hkey hball
          have horder :=
            hnext D.left D.right D.left_fst D.right_fst hkey
          simpa [CurveSide] using (show
            Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e corner ↔
              CurveSide S F hsupport hsimple T e
                (Submission.RestrictedDrawing.restrictedEdgePath
                  S F hsupport hsimple
                    (Submission.SectorCorners.nonTreeEdge
                      S F hsupport T f)
                    Submission.DrawingPaths.oneThird) by
            tauto)
        · have hforest :=
            (Submission.SectorTurningRotation.rotation_transport_and_classification_of_commonLeft
                S F hsupport hsimple k hsector hembedded T
                  e v D.right D.left D.right_fst D.left_fst
                  D.right_edge_mem D.left_edge_mem
                  (by
                    intro d hdFst hdMem
                    rcases D.incident_edge_eq d hdFst hdMem with h | h
                    · exact Or.inr h
                    · exact Or.inl h)
                  (by simpa [D] using hBothLeft.2)
                  (by simpa [D] using hBothLeft.1)
                  hkey hballSwap).2 corner hcornerFst
          have hsample :=
            Submission.SectorNonTreeClassification.commonLeft_sample_classification
                S F hsupport hsimple k hsector hembedded T
                  e f hef v hvf D.right D.left
                  D.right_fst D.left_fst
                  D.right_edge_mem D.left_edge_mem
                  (by simpa [D] using hBothLeft.2)
                  (by simpa [D] using hBothLeft.1)
                  hkey hballSwap
          have horder :=
            hnext D.right D.left D.right_fst D.left_fst hkey
          simpa [CurveSide] using (show
            Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e corner ↔
              CurveSide S F hsupport hsimple T e
                (Submission.RestrictedDrawing.restrictedEdgePath
                  S F hsupport hsimple
                    (Submission.SectorCorners.nonTreeEdge
                      S F hsupport T f)
                    Submission.DrawingPaths.oneThird) by
            tauto)
      · have hkeyNe :
            Submission.SectorRotation.dartGermKey
                S F hsupport hsimple T D.left ≠
              Submission.SectorRotation.dartGermKey
                S F hsupport hsimple T D.right := by
          intro hkey
          have hdart :=
            Submission.SectorRotation.dartGermKey_injective_on_star
              S F hsupport hsimple k hsector T
                D.left D.right
                (D.left_fst.trans D.right_fst.symm) hkey
          exact D.edges_ne (congrArg SimpleGraph.Dart.edge hdart)
        rcases lt_or_gt_of_ne hkeyNe with hkey | hkey
        · have hforest :=
            (Submission.SectorTurningRotation.rotation_transport_and_classification_of_commonRight
                S F hsupport hsimple k hsector hembedded T
                  e v D.left D.right D.left_fst D.right_fst
                  D.left_edge_mem D.right_edge_mem
                  D.incident_edge_eq
                  (by simpa [D] using hBothRight.1)
                  (by simpa [D] using hBothRight.2)
                  hkey hball).2 corner hcornerFst
          have hsample :=
            Submission.SectorNonTreeClassification.commonRight_sample_classification
                S F hsupport hsimple k hsector hembedded T
                  e f hef v hvf D.left D.right
                  D.left_fst D.right_fst
                  D.left_edge_mem D.right_edge_mem
                  (by simpa [D] using hBothRight.1)
                  (by simpa [D] using hBothRight.2)
                  hkey hball
          have horder :=
            hnext D.left D.right D.left_fst D.right_fst hkey
          simpa [CurveSide] using (show
            Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e corner ↔
              CurveSide S F hsupport hsimple T e
                (Submission.RestrictedDrawing.restrictedEdgePath
                  S F hsupport hsimple
                    (Submission.SectorCorners.nonTreeEdge
                      S F hsupport T f)
                    Submission.DrawingPaths.oneThird) by
            tauto)
        · have hforest :=
            (Submission.SectorTurningRotation.rotation_transport_and_classification_of_commonRight
                S F hsupport hsimple k hsector hembedded T
                  e v D.right D.left D.right_fst D.left_fst
                  D.right_edge_mem D.left_edge_mem
                  (by
                    intro d hdFst hdMem
                    rcases D.incident_edge_eq d hdFst hdMem with h | h
                    · exact Or.inr h
                    · exact Or.inl h)
                  (by simpa [D] using hBothRight.2)
                  (by simpa [D] using hBothRight.1)
                  hkey hballSwap).2 corner hcornerFst
          have hsample :=
            Submission.SectorNonTreeClassification.commonRight_sample_classification
                S F hsupport hsimple k hsector hembedded T
                  e f hef v hvf D.right D.left
                  D.right_fst D.left_fst
                  D.right_edge_mem D.left_edge_mem
                  (by simpa [D] using hBothRight.2)
                  (by simpa [D] using hBothRight.1)
                  hkey hballSwap
          have horder :=
            hnext D.right D.left D.right_fst D.left_fst hkey
          simpa [CurveSide] using (show
            Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e corner ↔
              CurveSide S F hsupport hsimple T e
                (Submission.RestrictedDrawing.restrictedEdgePath
                  S F hsupport hsimple
                    (Submission.SectorCorners.nonTreeEdge
                      S F hsupport T f)
                    Submission.DrawingPaths.oneThird) by
            tauto)

end Submission.SectorNonTreeCornerMatch
