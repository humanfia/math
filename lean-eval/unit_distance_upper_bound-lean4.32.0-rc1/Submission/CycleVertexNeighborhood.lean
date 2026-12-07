import Submission.FundamentalWalk

namespace Submission.CycleVertexNeighborhood

open scoped Classical Finset
open Submission.CircleArcs

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

/-- At an internal vertex of the selected fundamental walk, a sufficiently
small neighborhood meets the fundamental Jordan curve in exactly the two
incident walk-edge carriers.  Hanging forest branches are deliberately
absent from this local model. -/
theorem exists_ball_range_eq_two_incident_edges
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
    let edLeft :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T D.left
    let edRight :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T D.right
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
                    S F hsupport hsimple edRight)) := by
  dsimp only
  let D :=
    Submission.FundamentalWalk.internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond
  let edLeft :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T D.left
  let edRight :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T D.right
  let ee :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
    ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
  let w :=
    Submission.FundamentalWalk.forestWalk
      S F hsupport hsimple T e
  have hwalkIncident :
      ∀ f :
          ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport),
        f.1 ∈ w.edges →
        (v.1 : Plane) ∈
            Set.range
              (Submission.RestrictedDrawing.restrictedEdgePath
                S F hsupport hsimple f) →
        f = edLeft ∨ f = edRight := by
    intro f hfWalk hvf
    have hvEndpoints :=
      Submission.RestrictedDrawing.mem_points_of_mem_restrictedEdgePath_range
          S F hsupport hsimple f hvf v.1.2
    change
      f.1 ∈ w.darts.map SimpleGraph.Dart.edge at hfWalk
    obtain ⟨d, hdMem, hdEdge⟩ := List.mem_map.1 hfWalk
    have hout :
        (f.1.out.1 = d.fst ∧ f.1.out.2 = d.snd) ∨
          (f.1.out.1 = d.snd ∧ f.1.out.2 = d.fst) := by
      have hedge :
          s(f.1.out.1, f.1.out.2) =
            s(d.fst, d.snd) := by
        rw [Sym2.mk, f.1.out_eq]
        exact hdEdge.symm
      exact Sym2.eq_iff.mp hedge
    have hconclude
        (g : T.graph.Dart)
        (hgfst : g.fst = v)
        (hgf : g.edge = f.1) :
        f = edLeft ∨ f = edRight := by
      have hgWalk : g.edge ∈ w.edges := by
        rw [hgf]
        change f.1 ∈ w.darts.map SimpleGraph.Dart.edge
        exact List.mem_map.2 ⟨d, hdMem, hdEdge⟩
      have hside :=
        D.incident_edge_eq g hgfst (by simpa [w] using hgWalk)
      rcases hside with hleft | hright
      · left
        apply Subtype.ext
        exact hgf.symm.trans hleft
      · right
        apply Subtype.ext
        exact hgf.symm.trans hright
    rcases hvEndpoints with hv₁ | hv₂ <;>
      rcases hout with hout | hout
    · apply hconclude d
      · have hvd : v = d.fst :=
          Subtype.ext <| Subtype.ext <|
            hv₁.trans
              (congrArg (fun z : ↥S => (z.1 : Plane)) hout.1)
        exact hvd.symm
      · exact hdEdge
    · apply hconclude d.symm
      · have hvd : v = d.snd :=
          Subtype.ext <| Subtype.ext <|
            hv₁.trans
              (congrArg (fun z : ↥S => (z.1 : Plane)) hout.1)
        exact hvd.symm
      · simpa using hdEdge
    · apply hconclude d.symm
      · have hvd : v = d.snd :=
          Subtype.ext <| Subtype.ext <|
            hv₂.trans
              (congrArg (fun z : ↥S => (z.1 : Plane)) hout.2)
        exact hvd.symm
      · simpa using hdEdge
    · apply hconclude d
      · have hvd : v = d.fst :=
          Subtype.ext <| Subtype.ext <|
            hv₂.trans
              (congrArg (fun z : ↥S => (z.1 : Plane)) hout.2)
        exact hvd.symm
      · exact hdEdge
  let otherRanges : Set Plane :=
    ⋃ f :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport),
      if f = edLeft ∨ f = edRight then ∅
      else if f.1 ∈ w.edges ∨ f = ee then
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple f)
      else ∅
  have hotherCompact : IsCompact otherRanges := by
    dsimp [otherRanges]
    apply isCompact_iUnion
    intro f
    by_cases htarget : f = edLeft ∨ f = edRight
    · simp [htarget]
    · simp only [htarget, if_false]
      by_cases hactive : f.1 ∈ w.edges ∨ f = ee
      · simp only [hactive, if_true]
        exact isCompact_range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple f).continuous
      · simp [hactive]
  have hvNotOther : (v.1 : Plane) ∉ otherRanges := by
    intro hvOther
    obtain ⟨f, hvf⟩ := Set.mem_iUnion.1 hvOther
    by_cases htarget : f = edLeft ∨ f = edRight
    · simp [htarget] at hvf
    · rw [if_neg htarget] at hvf
      by_cases hactive : f.1 ∈ w.edges ∨ f = ee
      · rw [if_pos hactive] at hvf
        rcases hactive with hfWalk | hfee
        · exact htarget (hwalkIncident f hfWalk hvf)
        · subst f
          have hvEndpoints :=
            Submission.RestrictedDrawing.mem_points_of_mem_restrictedEdgePath_range
                S F hsupport hsimple ee hvf v.1.2
          rcases hvEndpoints with hfirst | hsecond
          · apply hvFirst
            apply Subtype.ext
            simpa [ee] using hfirst
          · apply hvSecond
            apply Subtype.ext
            simpa [ee] using hsecond
      · simp [hactive] at hvf
  have hopen : IsOpen otherRangesᶜ :=
    hotherCompact.isClosed.isOpen_compl
  obtain ⟨ε, hε, hballOther⟩ :=
    Metric.isOpen_iff.1 hopen (v.1 : Plane) hvNotOther
  refine ⟨ε, hε, ?_⟩
  intro x hxBall
  have hxNotOther : x ∉ otherRanges :=
    hballOther hxBall
  constructor
  · intro hxr
    rw [Submission.FundamentalWalk.range_jordanCurve
      S F hsupport hsimple T e,
      Submission.FundamentalWalk.range_forestPath
        S F hsupport hsimple T e] at hxr
    rcases hxr with hxForest | hxClosing
    · obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hxForest
      obtain ⟨hdMem, hxd⟩ := Set.mem_iUnion.1 hd
      let fd :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      have hxfd :
          x ∈
            Set.range
              (Submission.RestrictedDrawing.restrictedEdgePath
                S F hsupport hsimple fd) := by
        rw [← Submission.FundamentalWalk.range_dartPath_eq_restrictedEdgePath
            S F hsupport hsimple T d]
        exact hxd
      by_cases hleft : fd = edLeft
      · rw [hleft] at hxfd
        exact Or.inl hxfd
      · by_cases hright : fd = edRight
        · rw [hright] at hxfd
          exact Or.inr hxfd
        · exfalso
          apply hxNotOther
          refine Set.mem_iUnion.2 ⟨fd, ?_⟩
          have htarget : ¬(fd = edLeft ∨ fd = edRight) :=
            not_or_intro hleft hright
          have hactive : fd.1 ∈ w.edges ∨ fd = ee := by
            left
            change d.edge ∈ w.darts.map SimpleGraph.Dart.edge
            exact List.mem_map.2 ⟨d, hdMem, rfl⟩
          simpa [htarget, hactive] using hxfd
    · exfalso
      apply hxNotOther
      refine Set.mem_iUnion.2 ⟨ee, ?_⟩
      have heeLeft : ee ≠ edLeft := by
        intro h
        apply (Finset.mem_sdiff.1 e.2).2
        have hedge : e.1 = D.left.edge :=
          congrArg Subtype.val h
        rw [hedge]
        exact SimpleGraph.mem_edgeFinset.2 D.left.edge_mem
      have heeRight : ee ≠ edRight := by
        intro h
        apply (Finset.mem_sdiff.1 e.2).2
        have hedge : e.1 = D.right.edge :=
          congrArg Subtype.val h
        rw [hedge]
        exact SimpleGraph.mem_edgeFinset.2 D.right.edge_mem
      have htarget : ¬(ee = edLeft ∨ ee = edRight) :=
        not_or_intro heeLeft heeRight
      have hactive : ee.1 ∈ w.edges ∨ ee = ee :=
        Or.inr rfl
      simpa [htarget, hactive,
        Submission.FundamentalWalk.closingPath, ee] using hxClosing
  · intro hx
    rw [Submission.FundamentalWalk.range_jordanCurve
      S F hsupport hsimple T e]
    left
    rcases hx with hxLeft | hxRight
    · exact
        Submission.FundamentalWalk.range_restrictedEdgePath_subset_forestPath_of_dart_edge_mem
            S F hsupport hsimple T e D.left
            D.left_edge_mem
            (by simpa [edLeft] using hxLeft)
    · exact
        Submission.FundamentalWalk.range_restrictedEdgePath_subset_forestPath_of_dart_edge_mem
            S F hsupport hsimple T e D.right
            D.right_edge_mem
            (by simpa [edRight] using hxRight)

end Submission.CycleVertexNeighborhood
