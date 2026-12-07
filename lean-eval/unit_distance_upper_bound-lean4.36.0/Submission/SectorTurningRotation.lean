import Submission.SectorOuterBranch

namespace Submission.SectorTurningRotation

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

abbrev CurveSide
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (x : Plane) : Prop :=
  x ∈
    Submission.JordanSignedDistance.boundedSide
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))

private lemma not_iff_of_iff_not {A B : Prop}
    (h : A ↔ ¬B) : ¬(A ↔ B) := by
  tauto

private lemma iff_of_same_reference_classification
    {A B M X Y : Prop}
    (hA : (A ↔ M) ↔ X)
    (hB : (B ↔ M) ↔ Y)
    (hXY : X ↔ Y) :
    A ↔ B := by
  tauto

/-- Side labels of forest corners at a turning vertex, expressed by the
closed-open and open-closed tangent-key intervals between its two walk
germs. -/
def BranchIntervalClassification
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (hdFirst :
      dFirst.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) : Prop :=
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let middle : Prop :=
    CurveSide S F hsupport hsimple T e
      (Submission.SectorDartSides.followingSample
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst)
  ∀ q : T.graph.Dart, q.fst = v →
    (((Submission.SectorDartSides.followingCornerSide
            S F hsupport hsimple k hsector hembedded T e q ↔
          middle) ↔
        key q ∈ Set.Ico (key dFirst) (key dSecond)) ∧
      ((Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e q ↔
          middle) ↔
        key q ∈ Set.Ioc (key dFirst) (key dSecond)))

set_option maxHeartbeats 1000000 in
/-- The rotation argument is purely order-theoretic once every hanging
branch has been classified by the open interval between the two walk
germs. -/
theorem rotation_transport_and_classification_of_branch_interval
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hdFirst :
      dFirst.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdSecond :
      dSecond.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hincident :
      ∀ d : T.graph.Dart,
        d.fst = v →
        d.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges →
        d.edge = dFirst.edge ∨ d.edge = dSecond.edge)
    (hkey :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond)
    (hgap :
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.followingSample
              S F hsupport hsimple k hsector hembedded T
                e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.precedingSample
              S F hsupport hsimple k hsector hembedded T
                e dSecond hdSecond)) ∧
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.followingSample
              S F hsupport hsimple k hsector hembedded T
                e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.precedingSample
              S F hsupport hsimple k hsector hembedded T
                e dFirst hdFirst)))
    (hbranch :
      ∀ q : T.graph.Dart, q.fst = v →
        q.edge ∉
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges →
        ((CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T q) ↔
            CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.followingSample
                  S F hsupport hsimple k hsector hembedded T
                    e dFirst hdFirst)) ↔
          Submission.SectorRotation.dartGermKey
                S F hsupport hsimple T q ∈
            Set.Ioo
              (Submission.SectorRotation.dartGermKey
                S F hsupport hsimple T dFirst)
              (Submission.SectorRotation.dartGermKey
                S F hsupport hsimple T dSecond))) :
    (∀ z : T.graph.Dart, z.fst = v →
        let R :=
          Submission.SectorRotation.rotationSystem
            S F hsupport hsimple k hsector T
        (Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e z ↔
          Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation z))) ∧
      BranchIntervalClassification
        S F hsupport hsimple k hsector hembedded T
          e v dFirst dSecond hdFirst := by
  let R :=
    Submission.SectorRotation.rotationSystem
      S F hsupport hsimple k hsector T
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let middle : Prop :=
    CurveSide S F hsupport hsimple T e
      (Submission.SectorDartSides.followingSample
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst)
  have hopposite :=
    Submission.SectorDartSides.preceding_iff_following_not
      S F hsupport hsimple k hsector hembedded T
        e dFirst hdFirst
  have hclassify :
      ∀ q : T.graph.Dart, q.fst = v →
        (((Submission.SectorDartSides.followingCornerSide
                S F hsupport hsimple k hsector hembedded T e q ↔
              middle) ↔
            key q ∈ Set.Ico (key dFirst) (key dSecond)) ∧
          ((Submission.SectorDartSides.cornerSide
                S F hsupport hsimple k hsector hembedded T e q ↔
              middle) ↔
            key q ∈ Set.Ioc (key dFirst) (key dSecond))) := by
    intro q hqFst
    by_cases hqWalk :
        q.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges
    · rcases hincident q hqFst hqWalk with hqFirst | hqSecond
      · have hqEq : q = dFirst := by
          rcases (SimpleGraph.dart_edge_eq_iff q dFirst).1 hqFirst with
            hEq | hEq
          · exact hEq
          · exfalso
            apply dFirst.snd_ne_fst
            calc
              dFirst.snd = q.fst := by simp [hEq]
              _ = v := hqFst
              _ = dFirst.fst := hdFirstFst.symm
        subst q
        have hFollowing :
            Submission.SectorDartSides.followingCornerSide
                  S F hsupport hsimple k hsector hembedded T
                    e dFirst ↔
              middle := by
          simp [Submission.SectorDartSides.followingCornerSide,
            Submission.SectorDartSides.followingCornerSample,
            hdFirst, middle]
        have hCornerNot :
            ¬(Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T
                    e dFirst ↔
              middle) := by
          have hCorner :
              Submission.SectorDartSides.cornerSide
                    S F hsupport hsimple k hsector hembedded T
                      e dFirst ↔
                ¬middle := by
            simpa [Submission.SectorDartSides.cornerSide,
              Submission.SectorDartSides.cornerSample,
              hdFirst, middle, CurveSide] using hopposite
          exact not_iff_of_iff_not hCorner
        exact
          ⟨iff_of_true hFollowing ⟨le_rfl, hkey⟩,
            iff_of_false hCornerNot
              (by
                intro h
                exact (lt_irrefl _) h.1)⟩
      · have hqEq : q = dSecond := by
          rcases (SimpleGraph.dart_edge_eq_iff q dSecond).1 hqSecond with
            hEq | hEq
          · exact hEq
          · exfalso
            apply dSecond.snd_ne_fst
            calc
              dSecond.snd = q.fst := by simp [hEq]
              _ = v := hqFst
              _ = dSecond.fst := hdSecondFst.symm
        subst q
        have hCorner :
            Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T
                    e dSecond ↔
              middle := by
          simpa [Submission.SectorDartSides.cornerSide,
            Submission.SectorDartSides.cornerSample,
            hdSecond, middle, CurveSide] using hgap.1.symm
        have hFollowingNot :
            ¬(Submission.SectorDartSides.followingCornerSide
                  S F hsupport hsimple k hsector hembedded T
                    e dSecond ↔
              middle) := by
          have hFollowing :
              Submission.SectorDartSides.followingCornerSide
                    S F hsupport hsimple k hsector hembedded T
                      e dSecond ↔
                ¬middle := by
            have h := hgap.2.trans hopposite
            simpa [Submission.SectorDartSides.followingCornerSide,
              Submission.SectorDartSides.followingCornerSample,
              hdSecond, middle, CurveSide] using h
          exact not_iff_of_iff_not hFollowing
        exact
          ⟨iff_of_false hFollowingNot
              (by
                intro h
                exact (lt_irrefl _) h.2),
            iff_of_true hCorner ⟨hkey, le_rfl⟩⟩
    · have hCornerBranch :
          Submission.SectorDartSides.cornerSide
                S F hsupport hsimple k hsector hembedded T e q ↔
            CurveSide S F hsupport hsimple T e
              (Submission.SectorDartSides.branchSample
                S F hsupport hsimple T q) := by
        simp [Submission.SectorDartSides.cornerSide,
          Submission.SectorDartSides.cornerSample, hqWalk, CurveSide]
      have hFollowingBranch :
          Submission.SectorDartSides.followingCornerSide
                S F hsupport hsimple k hsector hembedded T e q ↔
            CurveSide S F hsupport hsimple T e
              (Submission.SectorDartSides.branchSample
                S F hsupport hsimple T q) := by
        simp [Submission.SectorDartSides.followingCornerSide,
          Submission.SectorDartSides.followingCornerSample,
          hqWalk, CurveSide]
      have hqFirstNe : key q ≠ key dFirst := by
        intro hEq
        have hDart :=
          Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T
              q dFirst
              (hqFst.trans hdFirstFst.symm)
              (by simpa [key] using hEq)
        apply hqWalk
        simpa [hDart] using hdFirst
      have hqSecondNe : key q ≠ key dSecond := by
        intro hEq
        have hDart :=
          Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T
              q dSecond
              (hqFst.trans hdSecondFst.symm)
              (by simpa [key] using hEq)
        apply hqWalk
        simpa [hDart] using hdSecond
      have hcore := hbranch q hqFst hqWalk
      constructor
      · constructor
        · intro hFollowing
          have hBranch :
              CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T q) ↔
                middle :=
            hFollowingBranch.symm.trans hFollowing
          have hIoo :
              key q ∈ Set.Ioo (key dFirst) (key dSecond) := by
            exact hcore.1 hBranch
          exact ⟨hIoo.1.le, hIoo.2⟩
        · intro hIco
          have hIoo :
              key q ∈ Set.Ioo (key dFirst) (key dSecond) :=
            ⟨lt_of_le_of_ne hIco.1 hqFirstNe.symm, hIco.2⟩
          have hBranch :
              CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T q) ↔
                middle :=
            hcore.2 hIoo
          exact hFollowingBranch.trans hBranch
      · constructor
        · intro hCorner
          have hBranch :
              CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T q) ↔
                middle :=
            hCornerBranch.symm.trans hCorner
          have hIoo :
              key q ∈ Set.Ioo (key dFirst) (key dSecond) := by
            exact hcore.1 hBranch
          exact ⟨hIoo.1, hIoo.2.le⟩
        · intro hIoc
          have hIoo :
              key q ∈ Set.Ioo (key dFirst) (key dSecond) :=
            ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hqSecondNe⟩
          have hBranch :
              CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T q) ↔
                middle :=
            hcore.2 hIoo
          exact hCornerBranch.trans hBranch
  constructor
  · intro z hzFst
    dsimp only
    have hzClass := hclassify z hzFst
    have hrotFst : (R.rotation z).fst = v :=
      (R.fst_rotation z).trans hzFst
    have hrotClass := hclassify (R.rotation z) hrotFst
    have hinterval :
        key z ∈ Set.Ico (key dFirst) (key dSecond) ↔
          key (R.rotation z) ∈ Set.Ioc (key dFirst) (key dSecond) := by
      simpa [R, key] using
        Submission.SectorRotation.dartGermKey_mem_Ico_iff_rotation_mem_Ioc
            S F hsupport hsimple k hsector T
              z dFirst dSecond
              (hdFirstFst.trans hzFst.symm)
              (hdSecondFst.trans hzFst.symm)
    exact
      iff_of_same_reference_classification
        hzClass.1 hrotClass.2 hinterval
  · simpa [BranchIntervalClassification, key, middle] using hclassify

/-- Rotation transport at a turning vertex whose two walk germs are
outgoing in the common sweep coordinate. -/
theorem rotation_transport_and_classification_of_commonLeft
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hdFirst :
      dFirst.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdSecond :
      dSecond.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hincident :
      ∀ d : T.graph.Dart,
        d.fst = v →
        d.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges →
        d.edge = dFirst.edge ∨ d.edge = dSecond.edge)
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
    (∀ z : T.graph.Dart, z.fst = v →
        let R :=
          Submission.SectorRotation.rotationSystem
            S F hsupport hsimple k hsector T
        (Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e z ↔
          Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation z))) ∧
      BranchIntervalClassification
        S F hsupport hsimple k hsector hembedded T
          e v dFirst dSecond hdFirst := by
  have hgap :=
    Submission.SectorVertexTransport.commonLeft_gap_relations
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond hdFirstFst hdSecondFst
        hdFirst hdSecond hFirstLeft hSecondLeft hkey hballModel
  have hopposite :=
    Submission.SectorDartSides.preceding_iff_following_not
      S F hsupport hsimple k hsector hembedded T
        e dFirst hdFirst
  refine
    (rotation_transport_and_classification_of_branch_interval
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond hdFirstFst hdSecondFst
        hdFirst hdSecond hincident hkey hgap ?_)
  intro q hqFst hqWalk
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let middle : Prop :=
    CurveSide S F hsupport hsimple T e
      (Submission.SectorDartSides.followingSample
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst)
  have hqFirstNe : key q ≠ key dFirst := by
    intro hEq
    have hDart :=
      Submission.SectorRotation.dartGermKey_injective_on_star
        S F hsupport hsimple k hsector T q dFirst
          (hqFst.trans hdFirstFst.symm)
          (by simpa [key] using hEq)
    apply hqWalk
    simpa [hDart] using hdFirst
  have hqSecondNe : key q ≠ key dSecond := by
    intro hEq
    have hDart :=
      Submission.SectorRotation.dartGermKey_injective_on_star
        S F hsupport hsimple k hsector T q dSecond
          (hqFst.trans hdSecondFst.symm)
          (by simpa [key] using hEq)
    apply hqWalk
    simpa [hDart] using hdSecond
  by_cases hqLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T q) v
  · rcases lt_or_gt_of_ne hqFirstNe with hqFirst | hfirstQ
    · have hrel :=
        (Submission.SectorTurningBranch.commonLeft_outgoing_branch_relations
            S F hsupport hsimple k hsector hembedded T
              e v dFirst dSecond q
              hdFirstFst hdSecondFst hqFst
              hdFirst hdSecond hqWalk
              hFirstLeft hSecondLeft hqLeft hkey hballModel).1 hqFirst
      have hnot :
          ¬(CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T q) ↔
            middle) := by
        have houter : CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T q) ↔
            ¬middle := by
          exact hrel.trans hopposite
        exact not_iff_of_iff_not houter
      exact iff_of_false hnot (fun h => (not_lt_of_ge hqFirst.le) h.1)
    · rcases lt_or_gt_of_ne hqSecondNe with hqSecond | hsecondQ
      · have hrel :=
          (Submission.SectorTurningBranch.commonLeft_outgoing_branch_relations
              S F hsupport hsimple k hsector hembedded T
                e v dFirst dSecond q
                hdFirstFst hdSecondFst hqFst
                hdFirst hdSecond hqWalk
                hFirstLeft hSecondLeft hqLeft hkey hballModel).2.1
            hfirstQ hqSecond
        exact
          iff_of_true
            (by simpa [middle] using hrel)
            ⟨hfirstQ, hqSecond⟩
      · have hrel :=
          (Submission.SectorTurningBranch.commonLeft_outgoing_branch_relations
              S F hsupport hsimple k hsector hembedded T
                e v dFirst dSecond q
                hdFirstFst hdSecondFst hqFst
                hdFirst hdSecond hqWalk
                hFirstLeft hSecondLeft hqLeft hkey hballModel).2.2
            hsecondQ
        have hnot :
            ¬(CurveSide S F hsupport hsimple T e
                  (Submission.SectorDartSides.branchSample
                    S F hsupport hsimple T q) ↔
              middle) := by
          have houter :
              CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T q) ↔
                ¬middle :=
            hrel.trans (hgap.2.trans hopposite)
          exact not_iff_of_iff_not houter
        exact
          iff_of_false hnot
            (fun h => (not_lt_of_ge hsecondQ.le) h.2)
  · have hqFirst : key q < key dFirst := by
      have h :=
        Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
          S F hsupport hsimple k hsector
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T q)
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T dFirst)
            v hqLeft hFirstLeft
      simpa [key, Submission.SectorRotation.dartGermKey,
        hqFst, hdFirstFst] using h
    have hrel :=
      Submission.SectorOuterBranch.commonLeft_incoming_branch_outer
        S F hsupport hsimple k hsector hembedded T
          e v dFirst dSecond q
          hdFirstFst hdSecondFst hqFst
          hdFirst hdSecond hqWalk
          hFirstLeft hSecondLeft hqLeft hkey hballModel
    have hnot :
        ¬(CurveSide S F hsupport hsimple T e
              (Submission.SectorDartSides.branchSample
                S F hsupport hsimple T q) ↔
            middle) := by
      have houter :
          CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T q) ↔
            ¬middle :=
        hrel.trans hopposite
      exact not_iff_of_iff_not houter
    exact iff_of_false hnot (fun h => (not_lt_of_ge hqFirst.le) h.1)

/-- Rotation transport at a turning vertex whose two walk germs are
incoming in the common sweep coordinate. -/
theorem rotation_transport_and_classification_of_commonRight
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hdFirst :
      dFirst.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdSecond :
      dSecond.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hincident :
      ∀ d : T.graph.Dart,
        d.fst = v →
        d.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges →
        d.edge = dFirst.edge ∨ d.edge = dSecond.edge)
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
    (∀ z : T.graph.Dart, z.fst = v →
        let R :=
          Submission.SectorRotation.rotationSystem
            S F hsupport hsimple k hsector T
        (Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e z ↔
          Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation z))) ∧
      BranchIntervalClassification
        S F hsupport hsimple k hsector hembedded T
          e v dFirst dSecond hdFirst := by
  have hgap :=
    Submission.SectorVertexTransport.commonRight_gap_relations
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond hdFirstFst hdSecondFst
        hdFirst hdSecond hFirstRight hSecondRight hkey hballModel
  have hopposite :=
    Submission.SectorDartSides.preceding_iff_following_not
      S F hsupport hsimple k hsector hembedded T
        e dFirst hdFirst
  refine
    (rotation_transport_and_classification_of_branch_interval
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond hdFirstFst hdSecondFst
        hdFirst hdSecond hincident hkey hgap ?_)
  intro q hqFst hqWalk
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let middle : Prop :=
    CurveSide S F hsupport hsimple T e
      (Submission.SectorDartSides.followingSample
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst)
  have hqFirstNe : key q ≠ key dFirst := by
    intro hEq
    have hDart :=
      Submission.SectorRotation.dartGermKey_injective_on_star
        S F hsupport hsimple k hsector T q dFirst
          (hqFst.trans hdFirstFst.symm)
          (by simpa [key] using hEq)
    apply hqWalk
    simpa [hDart] using hdFirst
  have hqSecondNe : key q ≠ key dSecond := by
    intro hEq
    have hDart :=
      Submission.SectorRotation.dartGermKey_injective_on_star
        S F hsupport hsimple k hsector T q dSecond
          (hqFst.trans hdSecondFst.symm)
          (by simpa [key] using hEq)
    apply hqWalk
    simpa [hDart] using hdSecond
  by_cases hqLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T q) v
  · have hsecondQ : key dSecond < key q := by
      have h :=
        Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
          S F hsupport hsimple k hsector
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T dSecond)
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T q)
            v hSecondRight hqLeft
      simpa [key, Submission.SectorRotation.dartGermKey,
        hdSecondFst, hqFst] using h
    have hrel :=
      Submission.SectorOuterBranch.commonRight_outgoing_branch_outer
        S F hsupport hsimple k hsector hembedded T
          e v dFirst dSecond q
          hdFirstFst hdSecondFst hqFst
          hdFirst hdSecond hqWalk
          hFirstRight hSecondRight hqLeft hkey hballModel
    have hnot :
        ¬(CurveSide S F hsupport hsimple T e
              (Submission.SectorDartSides.branchSample
                S F hsupport hsimple T q) ↔
            middle) := by
      have houter :
          CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T q) ↔
            ¬middle :=
        hrel.trans (hgap.2.trans hopposite)
      exact not_iff_of_iff_not houter
    exact
      iff_of_false hnot
        (fun h => (not_lt_of_ge hsecondQ.le) h.2)
  · rcases lt_or_gt_of_ne hqFirstNe with hqFirst | hfirstQ
    · have hrel :=
        (Submission.SectorTurningBranch.commonRight_incoming_branch_relations
            S F hsupport hsimple k hsector hembedded T
              e v dFirst dSecond q
              hdFirstFst hdSecondFst hqFst
              hdFirst hdSecond hqWalk
              hFirstRight hSecondRight hqLeft hkey hballModel).1 hqFirst
      have hnot :
          ¬(CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T q) ↔
            middle) := by
        have houter : CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T q) ↔
            ¬middle := by
          exact hrel.trans hopposite
        exact not_iff_of_iff_not houter
      exact iff_of_false hnot (fun h => (not_lt_of_ge hqFirst.le) h.1)
    · rcases lt_or_gt_of_ne hqSecondNe with hqSecond | hsecondQ
      · have hrel :=
          (Submission.SectorTurningBranch.commonRight_incoming_branch_relations
              S F hsupport hsimple k hsector hembedded T
                e v dFirst dSecond q
                hdFirstFst hdSecondFst hqFst
                hdFirst hdSecond hqWalk
                hFirstRight hSecondRight hqLeft hkey hballModel).2.1
            hfirstQ hqSecond
        exact
          iff_of_true
            (by simpa [middle] using hrel)
            ⟨hfirstQ, hqSecond⟩
      · have hrel :=
          (Submission.SectorTurningBranch.commonRight_incoming_branch_relations
              S F hsupport hsimple k hsector hembedded T
                e v dFirst dSecond q
                hdFirstFst hdSecondFst hqFst
                hdFirst hdSecond hqWalk
                hFirstRight hSecondRight hqLeft hkey hballModel).2.2
            hsecondQ
        have hnot :
            ¬(CurveSide S F hsupport hsimple T e
                  (Submission.SectorDartSides.branchSample
                    S F hsupport hsimple T q) ↔
              middle) := by
          have houter :
              CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T q) ↔
                ¬middle :=
            hrel.trans (hgap.2.trans hopposite)
          exact not_iff_of_iff_not houter
        exact
          iff_of_false hnot
            (fun h => (not_lt_of_ge hsecondQ.le) h.2)

end Submission.SectorTurningRotation
