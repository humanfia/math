import Submission.SectorVertexTransport

namespace Submission.SectorInternalTransport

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

/-- At an internal vertex of the fundamental walk, the two walk branches
identify both complementary tangent-order gaps, independently of their
sweep orientations and of which branch has the smaller tangent key. -/
theorem internalWalk_gap_relations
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
    (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e D.left D.left_edge_mem) ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e D.right D.right_edge_mem)) ∧
    (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e D.right D.right_edge_mem) ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e D.left D.left_edge_mem)) := by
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
  have hballSwapped :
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
  have hcases :=
    Submission.SectorCycleVertex.internalDarts_direction_cases
      S F hsupport hsimple T
        e v hv hvFirst hvSecond
  dsimp only at hcases
  rcases hcases with hOpp | hRest
  · have h :=
      Submission.SectorVertexTransport.oppositeDirection_gap_relations
        S F hsupport hsimple k hsector hembedded T
          e v D.left D.right D.left_fst D.right_fst
          D.left_edge_mem D.right_edge_mem
          (by simpa [D] using hOpp.1)
          (by simpa [D] using hOpp.2)
          (by simpa [r] using hball)
    simpa [CurveSide, D] using h
  · rcases hRest with hOpp | hRest
    · have h :=
        Submission.SectorVertexTransport.oppositeDirection_gap_relations
          S F hsupport hsimple k hsector hembedded T
            e v D.right D.left D.right_fst D.left_fst
            D.right_edge_mem D.left_edge_mem
            (by simpa [D] using hOpp.2)
            (by simpa [D] using hOpp.1)
            (by simpa [r] using hballSwapped)
      exact ⟨by simpa [CurveSide, D] using h.2,
        by simpa [CurveSide, D] using h.1⟩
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
        · have h :=
            Submission.SectorVertexTransport.commonLeft_gap_relations
              S F hsupport hsimple k hsector hembedded T
                e v D.left D.right D.left_fst D.right_fst
                D.left_edge_mem D.right_edge_mem
                (by simpa [D] using hBothLeft.1)
                (by simpa [D] using hBothLeft.2)
                hkey (by simpa [r] using hball)
          simpa [CurveSide, D] using h
        · have h :=
            Submission.SectorVertexTransport.commonRight_gap_relations
              S F hsupport hsimple k hsector hembedded T
                e v D.left D.right D.left_fst D.right_fst
                D.left_edge_mem D.right_edge_mem
                (by simpa [D] using hBothRight.1)
                (by simpa [D] using hBothRight.2)
                hkey (by simpa [r] using hball)
          simpa [CurveSide, D] using h
      · rcases hRest with hBothLeft | hBothRight
        · have h :=
            Submission.SectorVertexTransport.commonLeft_gap_relations
              S F hsupport hsimple k hsector hembedded T
                e v D.right D.left D.right_fst D.left_fst
                D.right_edge_mem D.left_edge_mem
                (by simpa [D] using hBothLeft.2)
                (by simpa [D] using hBothLeft.1)
                hkey (by simpa [r] using hballSwapped)
          exact ⟨by simpa [CurveSide, D] using h.2,
            by simpa [CurveSide, D] using h.1⟩
        · have h :=
            Submission.SectorVertexTransport.commonRight_gap_relations
              S F hsupport hsimple k hsector hembedded T
                e v D.right D.left D.right_fst D.left_fst
                D.right_edge_mem D.left_edge_mem
                (by simpa [D] using hBothRight.2)
                (by simpa [D] using hBothRight.1)
                hkey (by simpa [r] using hballSwapped)
          exact ⟨by simpa [CurveSide, D] using h.2,
            by simpa [CurveSide, D] using h.1⟩

end Submission.SectorInternalTransport
