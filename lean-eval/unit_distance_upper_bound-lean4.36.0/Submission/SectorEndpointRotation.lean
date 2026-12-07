import Submission.SectorBranchTransport
import Submission.SectorEndpointClassification
import Submission.SectorEndpointOrder

namespace Submission.SectorEndpointRotation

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

private lemma iff_of_not_iff_and_iff_not {A B M : Prop}
    (hA : ¬(A ↔ M))
    (hB : B ↔ ¬M) :
    A ↔ B := by
  tauto

set_option maxHeartbeats 1000000 in
/-- Inserting one cycle edge germ into a one-walk-edge endpoint star
preserves every ordinary corner transport and identifies the two sides of
the exceptional new corner with the two oriented sides of the inserted
edge. -/
theorem endpoint_rotation_transport
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (d₀ dWalk : T.graph.Dart)
    (hd₀ : d₀.fst = v)
    (hdWalkFst : dWalk.fst = v)
    (hdWalk :
      dWalk.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (edClose :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (AClose :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edClose)
    (hvClose : v ∈ edClose.1.toFinset)
    (hCloseNotForest : edClose.1 ∉ T.graph.edgeFinset)
    (hincident :
      ∀ d : T.graph.Dart,
        d.fst = v →
        d.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges →
        d.edge = dWalk.edge)
    (hqNe :
      ∀ d : T.graph.Dart, d.fst = v →
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edClose v ≠
          Submission.SectorRotation.dartGermKey
            S F hsupport hsimple T d)
    (hballModel :
      let edWalk :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dWalk
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edWalk) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edClose))) :
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    let next :=
      Submission.SectorCorners.nextDart
        S F hsupport hsimple k hsector T v
          (Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edClose v)
          d₀ hd₀
    (∀ z : T.graph.Dart, z.fst = v → R.rotation z ≠ next →
        (Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e z ↔
          Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation z))) ∧
      ((Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation.symm next) ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e edClose v AClose)) ∧
        (Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e next ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edClose v AClose))) := by
  dsimp only at hballModel ⊢
  let edWalk :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dWalk
  let AWalk :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e dWalk hdWalk
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let walkKey := key dWalk
  let closeKey :=
    Submission.SectorRotation.edgeGermKey
      S F hsupport hsimple edClose v
  let R :=
    Submission.SectorRotation.rotationSystem
      S F hsupport hsimple k hsector T
  let next :=
    Submission.SectorCorners.nextDart
      S F hsupport hsimple k hsector T v closeKey d₀ hd₀
  have hvWalk : v ∈ edWalk.1.toFinset := by
    simp [edWalk, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, hdWalkFst, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hWalkClose : edWalk ≠ edClose := by
    intro hEq
    apply hCloseNotForest
    have hval : dWalk.edge = edClose.1 :=
      congrArg Subtype.val hEq
    rw [← hval]
    exact SimpleGraph.mem_edgeFinset.2 dWalk.edge_mem
  have hcloseWalk : closeKey ≠ walkKey := by
    simpa [closeKey, walkKey, key] using hqNe dWalk hdWalkFst
  have hnextFst : next.fst = v := by
    simp [next, Submission.SectorCorners.nextDart]
  have hbeforeFst : (R.rotation.symm next).fst = v := by
    have hfst := R.fst_rotation (R.rotation.symm next)
    rw [R.rotation.apply_symm_apply next, hnextFst] at hfst
    exact hfst.symm
  have branchCore
      (edFirst edSecond :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
      (AFirst :
        Submission.SectorDartSides.EdgeSideSamples
          S F hsupport hsimple k T e edFirst)
      (ASecond :
        Submission.SectorDartSides.EdgeSideSamples
          S F hsupport hsimple k T e edSecond)
      (hvFirst : v ∈ edFirst.1.toFinset)
      (hvSecond : v ∈ edSecond.1.toFinset)
      (hFirstCycle : edFirst = edWalk ∨ edFirst = edClose)
      (hSecondCycle : edSecond = edWalk ∨ edSecond = edClose)
      (hFirstSecond :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edFirst v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edSecond v)
      (hball :
        ∃ ε > 0,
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
                        S F hsupport hsimple edSecond)))
      (x : T.graph.Dart) (hxFst : x.fst = v)
      (hxNotWalk :
        x.edge ∉
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges) :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T x
      let sample :=
        Submission.SectorDartSides.branchSample
          S F hsupport hsimple T x
      ((CurveSide S F hsupport hsimple T e sample ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edFirst v AFirst)) ↔
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v ∈
          Set.Ioo
            (Submission.SectorRotation.edgeGermKey
              S F hsupport hsimple edFirst v)
            (Submission.SectorRotation.edgeGermKey
              S F hsupport hsimple edSecond v)) := by
    dsimp only
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T x
    have hv : v ∈ ed.1.toFinset := by
      simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
        SimpleGraph.Dart.edge, Sym2.mem_iff, hxFst, - SimpleGraph.Dart.sym2Mk_fst_snd]
    have hEdFirst : ed ≠ edFirst := by
      intro hEq
      have hval : x.edge = edFirst.1 :=
        congrArg Subtype.val hEq
      rcases hFirstCycle with hFirstWalk | hFirstClose
      · apply hxNotWalk
        rw [hval, hFirstWalk]
        change dWalk.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges
        exact hdWalk
      · apply hCloseNotForest
        rw [← hFirstClose, ← hval]
        exact SimpleGraph.mem_edgeFinset.2 x.edge_mem
    have hEdSecond : ed ≠ edSecond := by
      intro hEq
      have hval : x.edge = edSecond.1 :=
        congrArg Subtype.val hEq
      rcases hSecondCycle with hSecondWalk | hSecondClose
      · apply hxNotWalk
        rw [hval, hSecondWalk]
        change dWalk.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges
        exact hdWalk
      · apply hCloseNotForest
        rw [← hSecondClose, ← hval]
        exact SimpleGraph.mem_edgeFinset.2 x.edge_mem
    have hsample :
        ∀ u,
          let c :=
            Submission.SectorRotation.edgeWitness
              S F hsupport hsimple ed
          u ∈
              Set.Ioo
                (k.sweepCoord c.1.2.1)
                (k.sweepCoord c.1.2.2) →
            (CurveSide S F hsupport hsimple T e
                  (Submission.SectorDartSides.branchSample
                    S F hsupport hsimple T x) ↔
              CurveSide S F hsupport hsimple T e
                (k.pointOfCoords u (k.circleGraph c.1.1 u))) := by
      intro u
      dsimp only
      intro hu
      simpa [ed] using
        Submission.SectorBranchTransport.branchSample_iff_graphPoint
          S F hsupport hsimple k hsector hembedded T
            e x hxNotWalk u (by simpa [ed] using hu)
    exact
      Submission.SectorEndpointClassification.branch_sample_classification
        S F hsupport hsimple k hsector hembedded T e v
          edFirst edSecond ed AFirst ASecond
          (Submission.SectorDartSides.branchSample
            S F hsupport hsimple T x)
          hvFirst hvSecond hv hEdFirst hEdSecond
          hFirstSecond hsample hball
  rcases lt_or_gt_of_ne hcloseWalk.symm with hWalkBefore | hCloseBefore
  · let middle : Prop :=
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.edgeFollowingSample
          S F hsupport hsimple k T e edWalk v AWalk)
    have hgap :=
      Submission.SectorEndpointClassification.cycle_gap_relations
        S F hsupport hsimple k hsector hembedded T e v
          edWalk edClose AWalk AClose hvWalk hvClose
          (by
            simpa [edWalk, walkKey, closeKey, key,
              Submission.SectorRotation.dartGermKey, hdWalkFst] using
              hWalkBefore)
          hballModel
    have hPreWalkNot :
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e edWalk v AWalk) ↔
          ¬middle := by
      simpa [middle, CurveSide] using
        Submission.SectorDartSides.edgePreceding_iff_edgeFollowing_not
          S F hsupport hsimple k T e edWalk v AWalk
    have hclassify :
        ∀ x : T.graph.Dart, x.fst = v →
          (((Submission.SectorDartSides.followingCornerSide
                  S F hsupport hsimple k hsector hembedded T e x ↔
                middle) ↔
              key x ∈ Set.Ico walkKey closeKey) ∧
            ((Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e x ↔
                middle) ↔
              key x ∈ Set.Ioo walkKey closeKey)) := by
      intro x hxFst
      by_cases hxWalk :
          x.edge ∈
            (Submission.FundamentalWalk.forestWalk
              S F hsupport hsimple T e).edges
      · have hxEdge := hincident x hxFst hxWalk
        have hxEq : x = dWalk := by
          rcases (SimpleGraph.dart_edge_eq_iff x dWalk).1 hxEdge with
            hEq | hEq
          · exact hEq
          · exfalso
            apply dWalk.snd_ne_fst
            calc
              dWalk.snd = x.fst := by simp [hEq]
              _ = v := hxFst
              _ = dWalk.fst := hdWalkFst.symm
        subst x
        have hFollowing :
            Submission.SectorDartSides.followingCornerSide
                  S F hsupport hsimple k hsector hembedded T e dWalk ↔
              middle := by
          simp [Submission.SectorDartSides.followingCornerSide,
            Submission.SectorDartSides.followingCornerSample,
            hdWalk, hdWalkFst, middle, AWalk, edWalk,
            Submission.SectorDartSides.followingSample,
            Submission.SectorDartSides.edgeFollowingSample]
        have hCornerNot :
            ¬(Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e dWalk ↔
              middle) := by
          have hCorner :
              Submission.SectorDartSides.cornerSide
                    S F hsupport hsimple k hsector hembedded T e dWalk ↔
                ¬middle := by
            have h :=
              Submission.SectorDartSides.preceding_iff_following_not
                S F hsupport hsimple k hsector hembedded T e
                  dWalk hdWalk
            simpa [Submission.SectorDartSides.cornerSide,
              Submission.SectorDartSides.cornerSample, hdWalk,
              hdWalkFst, middle, AWalk, edWalk,
              Submission.SectorDartSides.precedingSample,
              Submission.SectorDartSides.followingSample,
              Submission.SectorDartSides.edgeFollowingSample,
              CurveSide] using h
          exact not_iff_of_iff_not hCorner
        exact
          ⟨iff_of_true hFollowing ⟨le_rfl, hWalkBefore⟩,
            iff_of_false hCornerNot
              (fun h => (lt_irrefl _) h.1)⟩
      · have hcore :
            ((CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T x) ↔ middle) ↔
              key x ∈ Set.Ioo walkKey closeKey) := by
          simpa [edWalk, middle, key, walkKey, closeKey,
            Submission.SectorRotation.dartGermKey, hxFst, hdWalkFst] using
            branchCore edWalk edClose AWalk AClose hvWalk hvClose
              (Or.inl rfl) (Or.inr rfl)
              (by
                simpa [edWalk, key, walkKey, closeKey,
                  Submission.SectorRotation.dartGermKey, hdWalkFst] using
                  hWalkBefore)
              hballModel x hxFst hxWalk
        have hFollowingBranch :
            Submission.SectorDartSides.followingCornerSide
                  S F hsupport hsimple k hsector hembedded T e x ↔
              CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T x) := by
          simp [Submission.SectorDartSides.followingCornerSide,
            Submission.SectorDartSides.followingCornerSample,
            hxWalk, CurveSide]
        have hCornerBranch :
            Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e x ↔
              CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T x) := by
          simp [Submission.SectorDartSides.cornerSide,
            Submission.SectorDartSides.cornerSample, hxWalk, CurveSide]
        have hxWalkKey : key x ≠ walkKey := by
          intro hEq
          have hxEq :=
            Submission.SectorRotation.dartGermKey_injective_on_star
              S F hsupport hsimple k hsector T x dWalk
                (hxFst.trans hdWalkFst.symm)
                (by simpa [key, walkKey] using hEq)
          apply hxWalk
          simpa [hxEq] using hdWalk
        constructor
        · constructor
          · intro hFollowing
            have hIoo :=
              hcore.1 (hFollowingBranch.symm.trans hFollowing)
            exact ⟨hIoo.1.le, hIoo.2⟩
          · intro hIco
            have hIoo : key x ∈ Set.Ioo walkKey closeKey :=
              ⟨lt_of_le_of_ne hIco.1 hxWalkKey.symm, hIco.2⟩
            exact hFollowingBranch.trans (hcore.2 hIoo)
        · constructor
          · intro hCorner
            exact hcore.1 (hCornerBranch.symm.trans hCorner)
          · intro hIoo
            exact hCornerBranch.trans (hcore.2 hIoo)
    have htransport :
        ∀ z : T.graph.Dart, z.fst = v → R.rotation z ≠ next →
          (Submission.SectorDartSides.followingCornerSide
                S F hsupport hsimple k hsector hembedded T e z ↔
            Submission.SectorDartSides.cornerSide
                S F hsupport hsimple k hsector hembedded T e
                  (R.rotation z)) := by
      intro z hz hnot
      have hzClass := hclassify z hz
      have hrotFst : (R.rotation z).fst = v :=
        (R.fst_rotation z).trans hz
      have hrotClass := hclassify (R.rotation z) hrotFst
      have horder :
          key z ∈ Set.Ico walkKey closeKey ↔
            key (R.rotation z) ∈ Set.Ioo walkKey closeKey := by
        simpa [R, next, key, walkKey, closeKey] using
          Submission.SectorEndpointOrder.dartGermKey_mem_Ico_virtual_iff_rotation_mem_Ioo_virtual
              S F hsupport hsimple k hsector T v closeKey
                d₀ dWalk z hd₀ hdWalkFst hz hWalkBefore
                (by simpa [closeKey, key] using hqNe)
                (by simpa [R, next] using hnot)
      exact
        iff_of_same_reference_classification
          hzClass.1 hrotClass.2 horder
    have hbeforeMem :
        key (R.rotation.symm next) ∈
          Set.Ico walkKey closeKey := by
      simpa [R, next, key, walkKey, closeKey] using
        Submission.SectorEndpointOrder.rotation_symm_nextDart_key_mem_Ico_of_lt_virtual
            S F hsupport hsimple k hsector T v closeKey
              d₀ dWalk hd₀ hdWalkFst hWalkBefore
              (by simpa [closeKey, key] using hqNe)
    have hbeforeSide :
        Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation.symm next) ↔
          middle :=
      (hclassify (R.rotation.symm next) hbeforeFst).1.2 hbeforeMem
    have hbeforeClose :
        Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation.symm next) ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e edClose v AClose) := by
      exact hbeforeSide.trans <| by simpa [middle] using hgap.1
    have hnextSpec :
        (closeKey < key next ∧
            ∀ d : T.graph.Dart, d.fst = v →
              closeKey < key d → key next ≤ key d) ∨
          ((∀ d : T.graph.Dart, d.fst = v → key d ≤ closeKey) ∧
            ∀ d : T.graph.Dart, d.fst = v →
              key next ≤ key d) := by
      simpa [next, key] using
        Submission.SectorEndpointOrder.nextDart_key_spec
          S F hsupport hsimple k hsector T v closeKey d₀ hd₀
    have hnextNot :
        key next ∉ Set.Ioo walkKey closeKey := by
      intro hmem
      rcases hnextSpec with habove | hwrap
      · exact (not_lt_of_ge habove.1.le) hmem.2
      · exact
          (not_lt_of_ge (hwrap.2 dWalk hdWalkFst)) hmem.1
    have hnextCornerNot :
        ¬(Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e next ↔
            middle) := by
      intro hside
      exact hnextNot ((hclassify next hnextFst).2.1 hside)
    have hCloseFollowingNot :
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edClose v AClose) ↔
          ¬middle := by
      exact hgap.2.trans hPreWalkNot
    have hnextClose :
        Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e next ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edClose v AClose) := by
      exact
        iff_of_not_iff_and_iff_not
          hnextCornerNot hCloseFollowingNot
    exact ⟨htransport, hbeforeClose, hnextClose⟩
  · let middle : Prop :=
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.edgeFollowingSample
          S F hsupport hsimple k T e edClose v AClose)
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
                        S F hsupport hsimple edClose) ∨
                x ∈
                    Set.range
                        (Submission.RestrictedDrawing.restrictedEdgePath
                          S F hsupport hsimple edWalk)) := by
      obtain ⟨ε, hε, hmodel⟩ := hballModel
      refine ⟨ε, hε, ?_⟩
      intro x hx
      exact
        (hmodel x hx).trans
          ⟨fun h => h.elim Or.inr Or.inl,
            fun h => h.elim Or.inr Or.inl⟩
    have hgap :=
      Submission.SectorEndpointClassification.cycle_gap_relations
        S F hsupport hsimple k hsector hembedded T e v
          edClose edWalk AClose AWalk hvClose hvWalk
          (by
            simpa [edWalk, walkKey, closeKey, key,
              Submission.SectorRotation.dartGermKey, hdWalkFst] using
              hCloseBefore)
          hballSwap
    have hPreCloseNot :
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e edClose v AClose) ↔
          ¬middle := by
      simpa [middle, CurveSide] using
        Submission.SectorDartSides.edgePreceding_iff_edgeFollowing_not
          S F hsupport hsimple k T e edClose v AClose
    have hclassify :
        ∀ x : T.graph.Dart, x.fst = v →
          (((Submission.SectorDartSides.followingCornerSide
                  S F hsupport hsimple k hsector hembedded T e x ↔
                middle) ↔
              key x ∈ Set.Ioo closeKey walkKey) ∧
            ((Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e x ↔
                middle) ↔
              key x ∈ Set.Ioc closeKey walkKey)) := by
      intro x hxFst
      by_cases hxWalk :
          x.edge ∈
            (Submission.FundamentalWalk.forestWalk
              S F hsupport hsimple T e).edges
      · have hxEdge := hincident x hxFst hxWalk
        have hxEq : x = dWalk := by
          rcases (SimpleGraph.dart_edge_eq_iff x dWalk).1 hxEdge with
            hEq | hEq
          · exact hEq
          · exfalso
            apply dWalk.snd_ne_fst
            calc
              dWalk.snd = x.fst := by simp [hEq]
              _ = v := hxFst
              _ = dWalk.fst := hdWalkFst.symm
        subst x
        have hFollowingNot :
            ¬(Submission.SectorDartSides.followingCornerSide
                  S F hsupport hsimple k hsector hembedded T e dWalk ↔
              middle) := by
          have hFollowing :
              Submission.SectorDartSides.followingCornerSide
                    S F hsupport hsimple k hsector hembedded T e dWalk ↔
                ¬middle := by
            have h := hgap.2.trans hPreCloseNot
            simpa [Submission.SectorDartSides.followingCornerSide,
              Submission.SectorDartSides.followingCornerSample,
              hdWalk, hdWalkFst, middle, AWalk, edWalk,
              Submission.SectorDartSides.followingSample,
              Submission.SectorDartSides.edgeFollowingSample,
              CurveSide] using h
          exact not_iff_of_iff_not hFollowing
        have hCorner :
            Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e dWalk ↔
              middle := by
          have h := hgap.1.symm
          simpa [Submission.SectorDartSides.cornerSide,
            Submission.SectorDartSides.cornerSample, hdWalk,
            hdWalkFst, middle, AWalk, edWalk,
            Submission.SectorDartSides.precedingSample,
            Submission.SectorDartSides.edgePrecedingSample,
            CurveSide] using h
        exact
          ⟨iff_of_false hFollowingNot
              (fun h => (lt_irrefl _) h.2),
            iff_of_true hCorner ⟨hCloseBefore, le_rfl⟩⟩
      · have hcore :
            ((CurveSide S F hsupport hsimple T e
                    (Submission.SectorDartSides.branchSample
                      S F hsupport hsimple T x) ↔ middle) ↔
              key x ∈ Set.Ioo closeKey walkKey) := by
          simpa [edWalk, middle, key, walkKey, closeKey,
            Submission.SectorRotation.dartGermKey, hxFst, hdWalkFst] using
            branchCore edClose edWalk AClose AWalk hvClose hvWalk
              (Or.inr rfl) (Or.inl rfl)
              (by
                simpa [edWalk, key, walkKey, closeKey,
                  Submission.SectorRotation.dartGermKey, hdWalkFst] using
                  hCloseBefore)
              hballSwap x hxFst hxWalk
        have hFollowingBranch :
            Submission.SectorDartSides.followingCornerSide
                  S F hsupport hsimple k hsector hembedded T e x ↔
              CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T x) := by
          simp [Submission.SectorDartSides.followingCornerSide,
            Submission.SectorDartSides.followingCornerSample,
            hxWalk, CurveSide]
        have hCornerBranch :
            Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e x ↔
              CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T x) := by
          simp [Submission.SectorDartSides.cornerSide,
            Submission.SectorDartSides.cornerSample, hxWalk, CurveSide]
        have hxWalkKey : key x ≠ walkKey := by
          intro hEq
          have hxEq :=
            Submission.SectorRotation.dartGermKey_injective_on_star
              S F hsupport hsimple k hsector T x dWalk
                (hxFst.trans hdWalkFst.symm)
                (by simpa [key, walkKey] using hEq)
          apply hxWalk
          simpa [hxEq] using hdWalk
        constructor
        · constructor
          · intro hFollowing
            exact hcore.1 (hFollowingBranch.symm.trans hFollowing)
          · intro hIoo
            exact hFollowingBranch.trans (hcore.2 hIoo)
        · constructor
          · intro hCorner
            have hIoo :=
              hcore.1 (hCornerBranch.symm.trans hCorner)
            exact ⟨hIoo.1, hIoo.2.le⟩
          · intro hIoc
            have hIoo : key x ∈ Set.Ioo closeKey walkKey :=
              ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hxWalkKey⟩
            exact hCornerBranch.trans (hcore.2 hIoo)
    have htransport :
        ∀ z : T.graph.Dart, z.fst = v → R.rotation z ≠ next →
          (Submission.SectorDartSides.followingCornerSide
                S F hsupport hsimple k hsector hembedded T e z ↔
            Submission.SectorDartSides.cornerSide
                S F hsupport hsimple k hsector hembedded T e
                  (R.rotation z)) := by
      intro z hz hnot
      have hzClass := hclassify z hz
      have hrotFst : (R.rotation z).fst = v :=
        (R.fst_rotation z).trans hz
      have hrotClass := hclassify (R.rotation z) hrotFst
      have horder :
          key z ∈ Set.Ioo closeKey walkKey ↔
            key (R.rotation z) ∈ Set.Ioc closeKey walkKey := by
        simpa [R, next, key, walkKey, closeKey] using
          Submission.SectorEndpointOrder.dartGermKey_mem_Ioo_virtual_iff_rotation_mem_Ioc_virtual
              S F hsupport hsimple k hsector T v closeKey
                d₀ dWalk z hd₀ hdWalkFst hz hCloseBefore
                (by simpa [closeKey, key] using hqNe)
                (by simpa [R, next] using hnot)
      exact
        iff_of_same_reference_classification
          hzClass.1 hrotClass.2 horder
    have hselected :=
      Submission.SectorEndpointOrder.nextDart_key_mem_Ioc_and_rotation_symm_not_mem_Ioo_of_virtual_lt
          S F hsupport hsimple k hsector T v closeKey
            d₀ dWalk hd₀ hdWalkFst hCloseBefore
    have hnextMem :
        key next ∈ Set.Ioc closeKey walkKey := by
      simpa [R, next, key, walkKey, closeKey] using hselected.1
    have hbeforeNotMem :
        key (R.rotation.symm next) ∉
          Set.Ioo closeKey walkKey := by
      simpa [R, next, key, walkKey, closeKey] using hselected.2
    have hbeforeNot :
        ¬(Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation.symm next) ↔
            middle) := by
      intro hside
      exact hbeforeNotMem
        ((hclassify (R.rotation.symm next) hbeforeFst).1.1 hside)
    have hbeforeClose :
        Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation.symm next) ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e edClose v AClose) := by
      exact
        iff_of_not_iff_and_iff_not
          hbeforeNot hPreCloseNot
    have hnextSide :
        Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e next ↔
          middle :=
      (hclassify next hnextFst).2.2 hnextMem
    have hnextClose :
        Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e next ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edClose v AClose) := by
      simpa [middle] using hnextSide
    exact ⟨htransport, hbeforeClose, hnextClose⟩

end Submission.SectorEndpointRotation
