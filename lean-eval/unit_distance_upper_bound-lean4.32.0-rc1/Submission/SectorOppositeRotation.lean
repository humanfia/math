import Submission.SectorOppositeBranch

namespace Submission.SectorOppositeRotation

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

/-- Side labels of forest corners when the two curve germs have opposite
sweep directions. -/
def BranchIntervalClassification
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dLeft dRight : T.graph.Dart)
    (hdLeft :
      dLeft.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) : Prop :=
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let middle : Prop :=
    CurveSide S F hsupport hsimple T e
      (Submission.SectorDartSides.followingSample
        S F hsupport hsimple k hsector hembedded T
          e dLeft hdLeft)
  ∀ q : T.graph.Dart, q.fst = v →
    (((Submission.SectorDartSides.followingCornerSide
            S F hsupport hsimple k hsector hembedded T e q ↔
          middle) ↔
        key q ∈ Set.Ico (key dLeft) (key dRight)) ∧
      ((Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e q ↔
          middle) ↔
        key q ∈ Set.Ioc (key dLeft) (key dRight)))

set_option maxHeartbeats 1000000 in
/-- If the two walk germs at a curve vertex point in opposite sweep
directions, taking the next forest germ in tangent order preserves the
geometric side of the intervening corner. -/
theorem rotation_transport_and_classification_of_opposite
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dLeft dRight : T.graph.Dart)
    (hdLeftFst : dLeft.fst = v)
    (hdRightFst : dRight.fst = v)
    (hdLeft :
      dLeft.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdRight :
      dRight.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (_hedgesNe : dLeft.edge ≠ dRight.edge)
    (hincident :
      ∀ d : T.graph.Dart,
        d.fst = v →
        d.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges →
        d.edge = dLeft.edge ∨ d.edge = dRight.edge)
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
          e v dLeft dRight hdLeft := by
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
          e dLeft hdLeft)
  have hkeyLR : key dLeft < key dRight := by
    have h :=
      Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
        S F hsupport hsimple k hsector
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dLeft)
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dRight)
          v hLeftDir hRightDir
    simpa [key, Submission.SectorRotation.dartGermKey,
      hdLeftFst, hdRightFst] using h
  have hgap :=
    Submission.SectorVertexTransport.oppositeDirection_gap_relations
      S F hsupport hsimple k hsector hembedded T
        e v dLeft dRight hdLeftFst hdRightFst
        hdLeft hdRight hLeftDir hRightDir hballModel
  have hopposite :=
    Submission.SectorDartSides.preceding_iff_following_not
      S F hsupport hsimple k hsector hembedded T
        e dLeft hdLeft
  have hclassify :
      ∀ q : T.graph.Dart, q.fst = v →
        (((Submission.SectorDartSides.followingCornerSide
                S F hsupport hsimple k hsector hembedded T e q ↔
              middle) ↔
            key q ∈ Set.Ico (key dLeft) (key dRight)) ∧
          ((Submission.SectorDartSides.cornerSide
                S F hsupport hsimple k hsector hembedded T e q ↔
              middle) ↔
            key q ∈ Set.Ioc (key dLeft) (key dRight))) := by
    intro q hqFst
    by_cases hqWalk :
        q.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges
    · rcases hincident q hqFst hqWalk with hqLeft | hqRight
      · have hqEq : q = dLeft := by
          rcases (SimpleGraph.dart_edge_eq_iff q dLeft).1 hqLeft with
            hEq | hEq
          · exact hEq
          · exfalso
            apply dLeft.snd_ne_fst
            calc
              dLeft.snd = q.fst := by simp [hEq]
              _ = v := hqFst
              _ = dLeft.fst := hdLeftFst.symm
        subst q
        have hFollowing :
            Submission.SectorDartSides.followingCornerSide
                  S F hsupport hsimple k hsector hembedded T
                    e dLeft ↔
              middle := by
          simp [Submission.SectorDartSides.followingCornerSide,
            Submission.SectorDartSides.followingCornerSample,
            hdLeft, middle]
        have hCornerNot :
            ¬(Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T
                    e dLeft ↔
              middle) := by
          have hCorner :
              Submission.SectorDartSides.cornerSide
                    S F hsupport hsimple k hsector hembedded T
                      e dLeft ↔
                ¬middle := by
            simpa [Submission.SectorDartSides.cornerSide,
              Submission.SectorDartSides.cornerSample,
              hdLeft, middle, CurveSide] using hopposite
          exact not_iff_of_iff_not hCorner
        have hIco :
            key dLeft ∈ Set.Ico (key dLeft) (key dRight) :=
          ⟨le_rfl, hkeyLR⟩
        have hNotIoc :
            key dLeft ∉ Set.Ioc (key dLeft) (key dRight) := by
          intro h
          exact (lt_irrefl _) h.1
        exact
          ⟨iff_of_true hFollowing hIco,
            iff_of_false hCornerNot hNotIoc⟩
      · have hqEq : q = dRight := by
          rcases (SimpleGraph.dart_edge_eq_iff q dRight).1 hqRight with
            hEq | hEq
          · exact hEq
          · exfalso
            apply dRight.snd_ne_fst
            calc
              dRight.snd = q.fst := by simp [hEq]
              _ = v := hqFst
              _ = dRight.fst := hdRightFst.symm
        subst q
        have hCorner :
            Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T
                    e dRight ↔
              middle := by
          have h :=
            hgap.1.symm
          simpa [Submission.SectorDartSides.cornerSide,
            Submission.SectorDartSides.cornerSample,
            hdRight, middle, CurveSide] using h
        have hFollowingNot :
            ¬(Submission.SectorDartSides.followingCornerSide
                  S F hsupport hsimple k hsector hembedded T
                    e dRight ↔
              middle) := by
          have hFollowing :
              Submission.SectorDartSides.followingCornerSide
                    S F hsupport hsimple k hsector hembedded T
                      e dRight ↔
                ¬middle := by
            have h := hgap.2.trans hopposite
            simpa [Submission.SectorDartSides.followingCornerSide,
              Submission.SectorDartSides.followingCornerSample,
              hdRight, middle, CurveSide] using h
          exact not_iff_of_iff_not hFollowing
        have hNotIco :
            key dRight ∉ Set.Ico (key dLeft) (key dRight) := by
          intro h
          exact (lt_irrefl _) h.2
        have hIoc :
            key dRight ∈ Set.Ioc (key dLeft) (key dRight) :=
          ⟨hkeyLR, le_rfl⟩
        exact
          ⟨iff_of_false hFollowingNot hNotIco,
            iff_of_true hCorner hIoc⟩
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
      have hqLeftNe : key q ≠ key dLeft := by
        intro hEq
        have hDart :=
          Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T
              q dLeft
              (hqFst.trans hdLeftFst.symm)
              (by simpa [key] using hEq)
        apply hqWalk
        simpa [hDart] using hdLeft
      have hqRightNe : key q ≠ key dRight := by
        intro hEq
        have hDart :=
          Submission.SectorRotation.dartGermKey_injective_on_star
            S F hsupport hsimple k hsector T
              q dRight
              (hqFst.trans hdRightFst.symm)
              (by simpa [key] using hEq)
        apply hqWalk
        simpa [hDart] using hdRight
      by_cases hqDir :
          Submission.SectorRotation.IsLeft
            S F hsupport hsimple
              (Submission.RestrictedDrawing.dartRestrictedEdge
                S F hsupport T q) v
      · have hleftQ : key dLeft < key q := by
          have h :=
            Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
                S F hsupport hsimple k hsector
                  (Submission.RestrictedDrawing.dartRestrictedEdge
                    S F hsupport T dLeft)
                  (Submission.RestrictedDrawing.dartRestrictedEdge
                    S F hsupport T q)
                  v hLeftDir hqDir
          simpa [key, Submission.SectorRotation.dartGermKey,
            hdLeftFst, hqFst] using h
        rcases lt_or_gt_of_ne hqRightNe with hqRight | hrightQ
        · have hrel :=
            (Submission.SectorOppositeBranch.outgoing_branch_relations
              S F hsupport hsimple k hsector hembedded T
                e v dLeft dRight q
                hdLeftFst hdRightFst hqFst
                hdLeft hdRight hqWalk
                hLeftDir hRightDir hqDir hballModel).1 hqRight
          have hBranchMiddle :
              CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T q) ↔
                middle := by
            exact hrel.trans hgap.1.symm
          have hFollowing :
              Submission.SectorDartSides.followingCornerSide
                    S F hsupport hsimple k hsector hembedded T e q ↔
                middle :=
            hFollowingBranch.trans hBranchMiddle
          have hCorner :
              Submission.SectorDartSides.cornerSide
                    S F hsupport hsimple k hsector hembedded T e q ↔
                middle :=
            hCornerBranch.trans hBranchMiddle
          have hIco : key q ∈ Set.Ico (key dLeft) (key dRight) :=
            ⟨hleftQ.le, hqRight⟩
          have hIoc : key q ∈ Set.Ioc (key dLeft) (key dRight) :=
            ⟨hleftQ, hqRight.le⟩
          exact
            ⟨iff_of_true hFollowing hIco,
              iff_of_true hCorner hIoc⟩
        · have hrel :=
            (Submission.SectorOppositeBranch.outgoing_branch_relations
              S F hsupport hsimple k hsector hembedded T
                e v dLeft dRight q
                hdLeftFst hdRightFst hqFst
                hdLeft hdRight hqWalk
                hLeftDir hRightDir hqDir hballModel).2 hrightQ
          have hBranchNot :
              CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T q) ↔
                ¬middle := by
            exact hrel.trans (hgap.2.trans hopposite)
          have hFollowingNot :
              ¬(Submission.SectorDartSides.followingCornerSide
                    S F hsupport hsimple k hsector hembedded T e q ↔
                middle) := by
            exact
              not_iff_of_iff_not
                (hFollowingBranch.trans hBranchNot)
          have hCornerNot :
              ¬(Submission.SectorDartSides.cornerSide
                    S F hsupport hsimple k hsector hembedded T e q ↔
                middle) := by
            exact
              not_iff_of_iff_not
                (hCornerBranch.trans hBranchNot)
          have hNotIco :
              key q ∉ Set.Ico (key dLeft) (key dRight) := by
            intro h
            exact (not_lt_of_ge hrightQ.le) h.2
          have hNotIoc :
              key q ∉ Set.Ioc (key dLeft) (key dRight) := by
            intro h
            exact (not_le_of_gt hrightQ) h.2
          exact
            ⟨iff_of_false hFollowingNot hNotIco,
              iff_of_false hCornerNot hNotIoc⟩
      · have hqRight : key q < key dRight := by
          have h :=
            Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
                S F hsupport hsimple k hsector
                  (Submission.RestrictedDrawing.dartRestrictedEdge
                    S F hsupport T q)
                  (Submission.RestrictedDrawing.dartRestrictedEdge
                    S F hsupport T dRight)
                  v hqDir hRightDir
          simpa [key, Submission.SectorRotation.dartGermKey,
            hqFst, hdRightFst] using h
        rcases lt_or_gt_of_ne hqLeftNe with hqLeft | hleftQ
        · have hrel :=
            (Submission.SectorOppositeBranch.incoming_branch_relations
              S F hsupport hsimple k hsector hembedded T
                e v dLeft dRight q
                hdLeftFst hdRightFst hqFst
                hdLeft hdRight hqWalk
                hLeftDir hRightDir hqDir hballModel).1 hqLeft
          have hBranchNot :
              CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T q) ↔
                ¬middle :=
            hrel.trans hopposite
          have hFollowingNot :
              ¬(Submission.SectorDartSides.followingCornerSide
                    S F hsupport hsimple k hsector hembedded T e q ↔
                middle) := by
            exact
              not_iff_of_iff_not
                (hFollowingBranch.trans hBranchNot)
          have hCornerNot :
              ¬(Submission.SectorDartSides.cornerSide
                    S F hsupport hsimple k hsector hembedded T e q ↔
                middle) := by
            exact
              not_iff_of_iff_not
                (hCornerBranch.trans hBranchNot)
          have hNotIco :
              key q ∉ Set.Ico (key dLeft) (key dRight) := by
            intro h
            exact (not_le_of_gt hqLeft) h.1
          have hNotIoc :
              key q ∉ Set.Ioc (key dLeft) (key dRight) := by
            intro h
            exact (not_lt_of_ge hqLeft.le) h.1
          exact
            ⟨iff_of_false hFollowingNot hNotIco,
              iff_of_false hCornerNot hNotIoc⟩
        · have hrel :=
            (Submission.SectorOppositeBranch.incoming_branch_relations
              S F hsupport hsimple k hsector hembedded T
                e v dLeft dRight q
                hdLeftFst hdRightFst hqFst
                hdLeft hdRight hqWalk
                hLeftDir hRightDir hqDir hballModel).2 hleftQ
          have hBranchMiddle :
              CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T q) ↔
                middle :=
            hrel
          have hFollowing :
              Submission.SectorDartSides.followingCornerSide
                    S F hsupport hsimple k hsector hembedded T e q ↔
                middle :=
            hFollowingBranch.trans hBranchMiddle
          have hCorner :
              Submission.SectorDartSides.cornerSide
                    S F hsupport hsimple k hsector hembedded T e q ↔
                middle :=
            hCornerBranch.trans hBranchMiddle
          have hIco : key q ∈ Set.Ico (key dLeft) (key dRight) :=
            ⟨hleftQ.le, hqRight⟩
          have hIoc : key q ∈ Set.Ioc (key dLeft) (key dRight) :=
            ⟨hleftQ, hqRight.le⟩
          exact
            ⟨iff_of_true hFollowing hIco,
              iff_of_true hCorner hIoc⟩
  constructor
  · intro z hzFst
    dsimp only
    have hzClass := hclassify z hzFst
    have hrotFst : (R.rotation z).fst = v := by
      exact (R.fst_rotation z).trans hzFst
    have hrotClass := hclassify (R.rotation z) hrotFst
    have hinterval :
        key z ∈ Set.Ico (key dLeft) (key dRight) ↔
          key (R.rotation z) ∈ Set.Ioc (key dLeft) (key dRight) := by
      simpa [R, key] using
        Submission.SectorRotation.dartGermKey_mem_Ico_iff_rotation_mem_Ioc
            S F hsupport hsimple k hsector T
              z dLeft dRight
              (hdLeftFst.trans hzFst.symm)
              (hdRightFst.trans hzFst.symm)
    exact
      iff_of_same_reference_classification
        hzClass.1 hrotClass.2 hinterval
  · simpa [BranchIntervalClassification, key, middle] using hclassify

end Submission.SectorOppositeRotation
