import Submission.SectorOppositeRotation
import Submission.SectorTurningRotation

namespace Submission.SectorInternalRotation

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

set_option maxHeartbeats 1000000 in
/-- At every non-endpoint vertex of a fundamental walk, the side after a
forest dart is the side before its tangent-order successor. -/
theorem rotation_transport
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2) :
    ∀ z : T.graph.Dart, z.fst = v →
      let R :=
        Submission.SectorRotation.rotationSystem
          S F hsupport hsimple k hsector T
      (Submission.SectorDartSides.followingCornerSide
            S F hsupport hsimple k hsector hembedded T e z ↔
        Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e
              (R.rotation z)) := by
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
    obtain ⟨ε, hε, hmodel⟩ := hball
    refine ⟨ε, hε, ?_⟩
    intro x hx
    exact
      (hmodel x hx).trans
        ⟨fun h => h.elim Or.inr Or.inl,
          fun h => h.elim Or.inr Or.inl⟩
  have hcases :=
    Submission.SectorCycleVertex.internalDarts_direction_cases
      S F hsupport hsimple T e v hv hvFirst hvSecond
  dsimp only at hcases
  rcases hcases with hOpp | hRest
  · exact
      (Submission.SectorOppositeRotation.rotation_transport_and_classification_of_opposite
        S F hsupport hsimple k hsector hembedded T
          e v D.left D.right D.left_fst D.right_fst
          D.left_edge_mem D.right_edge_mem D.edges_ne
          D.incident_edge_eq
          (by simpa [D] using hOpp.1)
          (by simpa [D] using hOpp.2)
          hball).1
  · rcases hRest with hOpp | hSame
    · exact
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
            (by simpa [D] using hOpp.1)
            hballSwap).1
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
        · exact
            (Submission.SectorTurningRotation.rotation_transport_and_classification_of_commonLeft
                S F hsupport hsimple k hsector hembedded T
                  e v D.left D.right D.left_fst D.right_fst
                  D.left_edge_mem D.right_edge_mem
                  D.incident_edge_eq
                  (by simpa [D] using hBothLeft.1)
                  (by simpa [D] using hBothLeft.2)
                  hkey hball).1
        · exact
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
                  hkey hballSwap).1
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
        · exact
            (Submission.SectorTurningRotation.rotation_transport_and_classification_of_commonRight
                S F hsupport hsimple k hsector hembedded T
                  e v D.left D.right D.left_fst D.right_fst
                  D.left_edge_mem D.right_edge_mem
                  D.incident_edge_eq
                  (by simpa [D] using hBothRight.1)
                  (by simpa [D] using hBothRight.2)
                  hkey hball).1
        · exact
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
                  hkey hballSwap).1

end Submission.SectorInternalRotation
