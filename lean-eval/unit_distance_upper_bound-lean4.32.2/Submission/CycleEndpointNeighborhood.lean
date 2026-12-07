import Submission.FundamentalWalk

namespace Submission.CycleEndpointNeighborhood

open scoped Classical Finset
open Submission.CircleArcs

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

/-- The forest dart leaving the first endpoint of the selected fundamental
walk. -/
noncomputable def firstDart
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    T.graph.Dart :=
  let D :=
    Submission.FundamentalWalk.forestHeadTail
      S F hsupport hsimple T e
  ⟨(e.1.out.1, D.mid), D.head⟩

@[simp]
lemma firstDart_fst
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    (firstDart S F hsupport hsimple T e).fst = e.1.out.1 :=
  rfl

lemma firstDart_edge_mem
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    (firstDart S F hsupport hsimple T e).edge ∈
      (Submission.FundamentalWalk.forestWalk
        S F hsupport hsimple T e).edges := by
  let D :=
    Submission.FundamentalWalk.forestHeadTail
      S F hsupport hsimple T e
  rw [D.eq_cons]
  simp [firstDart, D]

/-- The forest dart leaving the second endpoint, obtained from the first
dart of the reversed selected walk. -/
noncomputable def lastDart
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    T.graph.Dart :=
  let D :=
    Submission.FundamentalWalk.headTailOfNe
      (Submission.FundamentalWalk.endpoints_ne
        S F hsupport hsimple T e).symm
      (Submission.FundamentalWalk.forestWalk
        S F hsupport hsimple T e).reverse
  ⟨(e.1.out.2, D.mid), D.head⟩

@[simp]
lemma lastDart_fst
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    (lastDart S F hsupport hsimple T e).fst = e.1.out.2 :=
  rfl

lemma lastDart_edge_mem
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    (lastDart S F hsupport hsimple T e).edge ∈
      (Submission.FundamentalWalk.forestWalk
        S F hsupport hsimple T e).edges := by
  let w :=
    Submission.FundamentalWalk.forestWalk
      S F hsupport hsimple T e
  let D :=
    Submission.FundamentalWalk.headTailOfNe
      (Submission.FundamentalWalk.endpoints_ne
        S F hsupport hsimple T e).symm w.reverse
  have hreverse :
      (lastDart S F hsupport hsimple T e).edge ∈
        w.reverse.edges := by
    rw [D.eq_cons]
    simp [lastDart, D, w]
  rw [SimpleGraph.Walk.edges_reverse] at hreverse
  simpa [w] using hreverse

private theorem exists_ball_range_eq_forest_and_closing
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (d : T.graph.Dart)
    (hdWalk :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hwalkIncident :
      ∀ f :
          ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport),
        f.1 ∈
            (Submission.FundamentalWalk.forestWalk
              S F hsupport hsimple T e).edges →
        (v.1 : Plane) ∈
            Set.range
              (Submission.RestrictedDrawing.restrictedEdgePath
                S F hsupport hsimple f) →
        f =
          Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) :
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    let ee :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
      ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
    ∃ ε > 0,
      ∀ x ∈ Metric.ball (v.1 : Plane) ε,
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple ed) ∨
            x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple ee)) := by
  dsimp only
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let ee :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
    ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
  let w :=
    Submission.FundamentalWalk.forestWalk
      S F hsupport hsimple T e
  let otherRanges : Set Plane :=
    ⋃ f :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport),
      if f = ed ∨ f = ee then ∅
      else if f.1 ∈ w.edges then
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple f)
      else ∅
  have hotherCompact : IsCompact otherRanges := by
    dsimp [otherRanges]
    apply isCompact_iUnion
    intro f
    by_cases htarget : f = ed ∨ f = ee
    · simp [htarget]
    · simp only [htarget, if_false]
      by_cases hactive : f.1 ∈ w.edges
      · simp only [hactive, if_true]
        exact isCompact_range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple f).continuous
      · simp [hactive]
  have hvNotOther : (v.1 : Plane) ∉ otherRanges := by
    intro hvOther
    obtain ⟨f, hvf⟩ := Set.mem_iUnion.1 hvOther
    by_cases htarget : f = ed ∨ f = ee
    · simp [htarget] at hvf
    · rw [if_neg htarget] at hvf
      by_cases hactive : f.1 ∈ w.edges
      · rw [if_pos hactive] at hvf
        exact htarget (Or.inl <| by
          simpa [ed, w] using hwalkIncident f
            (by simpa [w] using hactive) hvf)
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
    · obtain ⟨d', hd'⟩ := Set.mem_iUnion.1 hxForest
      obtain ⟨hd'Mem, hxd'⟩ := Set.mem_iUnion.1 hd'
      let fd :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d'
      have hxfd :
          x ∈
            Set.range
              (Submission.RestrictedDrawing.restrictedEdgePath
                S F hsupport hsimple fd) := by
        rw [← Submission.FundamentalWalk.range_dartPath_eq_restrictedEdgePath
            S F hsupport hsimple T d']
        exact hxd'
      by_cases htarget : fd = ed
      · rw [htarget] at hxfd
        exact Or.inl hxfd
      · exfalso
        apply hxNotOther
        refine Set.mem_iUnion.2 ⟨fd, ?_⟩
        have hactive : fd.1 ∈ w.edges := by
          change d'.edge ∈ w.darts.map SimpleGraph.Dart.edge
          exact List.mem_map.2 ⟨d', hd'Mem, rfl⟩
        have hneClosing : fd ≠ ee := by
          intro h
          apply (Finset.mem_sdiff.1 e.2).2
          have hedge : d'.edge = e.1 :=
            congrArg Subtype.val h
          rw [← hedge]
          exact SimpleGraph.mem_edgeFinset.2 d'.edge_mem
        have hnotTarget : ¬(fd = ed ∨ fd = ee) :=
          not_or_intro htarget hneClosing
        simpa [hnotTarget, hactive] using hxfd
    · exact Or.inr (by
        simpa [ee, Submission.FundamentalWalk.closingPath] using
          hxClosing)
  · intro hx
    rw [Submission.FundamentalWalk.range_jordanCurve
      S F hsupport hsimple T e]
    rcases hx with hxForest | hxClosing
    · left
      exact
        Submission.FundamentalWalk.range_restrictedEdgePath_subset_forestPath_of_dart_edge_mem
            S F hsupport hsimple T e d hdWalk
            (by simpa [ed] using hxForest)
    · right
      simpa [ee, Submission.FundamentalWalk.closingPath] using
        hxClosing

private lemma first_walk_edge_incident
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (f :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hfWalk :
      f.1 ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hfirst :
      (e.1.out.1.1 : Plane) ∈
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple f)) :
    f =
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T
          (firstDart S F hsupport hsimple T e) := by
  let w :=
    Submission.FundamentalWalk.forestWalk
      S F hsupport hsimple T e
  let D :=
    Submission.FundamentalWalk.forestHeadTail
      S F hsupport hsimple T e
  have hfirstEndpoints :=
    Submission.RestrictedDrawing.mem_points_of_mem_restrictedEdgePath_range
        S F hsupport hsimple f hfirst e.1.out.1.1.2
  change f.1 ∈ w.darts.map SimpleGraph.Dart.edge at hfWalk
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
  have hdIncident :
      e.1.out.1 = d.fst ∨ e.1.out.1 = d.snd := by
    rcases hfirstEndpoints with h | h <;>
      rcases hout with hout | hout
    · exact Or.inl <| Subtype.ext <| Subtype.ext
        (h.trans
          (congrArg (fun z : ↥S => (z.1 : Plane)) hout.1))
    · exact Or.inr <| Subtype.ext <| Subtype.ext
        (h.trans
          (congrArg (fun z : ↥S => (z.1 : Plane)) hout.1))
    · exact Or.inr <| Subtype.ext <| Subtype.ext
        (h.trans
          (congrArg (fun z : ↥S => (z.1 : Plane)) hout.2))
    · exact Or.inl <| Subtype.ext <| Subtype.ext
        (h.trans
          (congrArg (fun z : ↥S => (z.1 : Plane)) hout.2))
  have hdEdgeFirst :
      d.edge =
        (firstDart S F hsupport hsimple T e).edge := by
    dsimp [w] at hdMem
    rw [D.eq_cons] at hdMem
    simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hdMem
    rcases hdMem with hhead | htail
    · simpa [firstDart, D] using congrArg SimpleGraph.Dart.edge hhead
    · have hstartTail :
          e.1.out.1 ∈ D.tail.support := by
        rcases hdIncident with h | h
        · exact Eq.mp
            (congrArg (fun z : ↥S => z ∈ D.tail.support) h.symm)
            (D.tail.dart_fst_mem_support_of_mem_darts htail)
        · exact Eq.mp
            (congrArg (fun z : ↥S => z ∈ D.tail.support) h.symm)
            (D.tail.dart_snd_mem_support_of_mem_darts htail)
      have hpath :
          (SimpleGraph.Walk.cons D.head D.tail).IsPath := by
        rw [← D.eq_cons]
        exact
          Submission.FundamentalWalk.forestWalk_isPath
            S F hsupport hsimple T e
      exact False.elim <|
        ((SimpleGraph.Walk.cons_isPath_iff D.head D.tail).1
          hpath).2 hstartTail
  apply Subtype.ext
  exact hdEdge.symm.trans hdEdgeFirst

private lemma last_walk_edge_incident
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (f :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hfWalk :
      f.1 ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hlast :
      (e.1.out.2.1 : Plane) ∈
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple f)) :
    f =
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T
          (lastDart S F hsupport hsimple T e) := by
  let w :=
    Submission.FundamentalWalk.forestWalk
      S F hsupport hsimple T e
  let D :=
    Submission.FundamentalWalk.headTailOfNe
      (Submission.FundamentalWalk.endpoints_ne
        S F hsupport hsimple T e).symm w.reverse
  have hlastEndpoints :=
    Submission.RestrictedDrawing.mem_points_of_mem_restrictedEdgePath_range
        S F hsupport hsimple f hlast e.1.out.2.1.2
  have hfReverse : f.1 ∈ w.reverse.edges := by
    rw [SimpleGraph.Walk.edges_reverse]
    simpa [w] using hfWalk
  change f.1 ∈ w.reverse.darts.map SimpleGraph.Dart.edge at hfReverse
  obtain ⟨d, hdMem, hdEdge⟩ := List.mem_map.1 hfReverse
  have hout :
      (f.1.out.1 = d.fst ∧ f.1.out.2 = d.snd) ∨
        (f.1.out.1 = d.snd ∧ f.1.out.2 = d.fst) := by
    have hedge :
        s(f.1.out.1, f.1.out.2) =
          s(d.fst, d.snd) := by
      rw [Sym2.mk, f.1.out_eq]
      exact hdEdge.symm
    exact Sym2.eq_iff.mp hedge
  have hdIncident :
      e.1.out.2 = d.fst ∨ e.1.out.2 = d.snd := by
    rcases hlastEndpoints with h | h <;>
      rcases hout with hout | hout
    · exact Or.inl <| Subtype.ext <| Subtype.ext
        (h.trans
          (congrArg (fun z : ↥S => (z.1 : Plane)) hout.1))
    · exact Or.inr <| Subtype.ext <| Subtype.ext
        (h.trans
          (congrArg (fun z : ↥S => (z.1 : Plane)) hout.1))
    · exact Or.inr <| Subtype.ext <| Subtype.ext
        (h.trans
          (congrArg (fun z : ↥S => (z.1 : Plane)) hout.2))
    · exact Or.inl <| Subtype.ext <| Subtype.ext
        (h.trans
          (congrArg (fun z : ↥S => (z.1 : Plane)) hout.2))
  have hdEdgeLast :
      d.edge =
        (lastDart S F hsupport hsimple T e).edge := by
    rw [D.eq_cons] at hdMem
    simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hdMem
    rcases hdMem with hhead | htail
    · simpa [lastDart, D, w] using
        congrArg SimpleGraph.Dart.edge hhead
    · have hendTail :
          e.1.out.2 ∈ D.tail.support := by
        rcases hdIncident with h | h
        · exact Eq.mp
            (congrArg (fun z : ↥S => z ∈ D.tail.support) h.symm)
            (D.tail.dart_fst_mem_support_of_mem_darts htail)
        · exact Eq.mp
            (congrArg (fun z : ↥S => z ∈ D.tail.support) h.symm)
            (D.tail.dart_snd_mem_support_of_mem_darts htail)
      have hpath :
          (SimpleGraph.Walk.cons D.head D.tail).IsPath := by
        rw [← D.eq_cons]
        exact
          (Submission.FundamentalWalk.forestWalk_isPath
            S F hsupport hsimple T e).reverse
      exact False.elim <|
        ((SimpleGraph.Walk.cons_isPath_iff D.head D.tail).1
          hpath).2 hendTail
  apply Subtype.ext
  exact hdEdge.symm.trans hdEdgeLast

/-- Near the first endpoint, the fundamental Jordan curve consists exactly
of its first forest branch and its closing non-tree arc. -/
theorem exists_ball_range_eq_first_forest_and_closing
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let d := firstDart S F hsupport hsimple T e
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    let ee :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
      ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
    ∃ ε > 0,
      ∀ x ∈ Metric.ball (e.1.out.1.1 : Plane) ε,
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple ed) ∨
            x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple ee)) := by
  dsimp only
  apply exists_ball_range_eq_forest_and_closing
    S F hsupport hsimple T e e.1.out.1
      (firstDart S F hsupport hsimple T e)
  · exact firstDart_edge_mem S F hsupport hsimple T e
  · exact first_walk_edge_incident S F hsupport hsimple T e

/-- Near the second endpoint, the fundamental Jordan curve consists
exactly of its last forest branch and its closing non-tree arc. -/
theorem exists_ball_range_eq_last_forest_and_closing
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let d := lastDart S F hsupport hsimple T e
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    let ee :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
      ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
    ∃ ε > 0,
      ∀ x ∈ Metric.ball (e.1.out.2.1 : Plane) ε,
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple ed) ∨
            x ∈
                Set.range
                  (Submission.RestrictedDrawing.restrictedEdgePath
                    S F hsupport hsimple ee)) := by
  dsimp only
  apply exists_ball_range_eq_forest_and_closing
    S F hsupport hsimple T e e.1.out.2
      (lastDart S F hsupport hsimple T e)
  · exact lastDart_edge_mem S F hsupport hsimple T e
  · exact last_walk_edge_incident S F hsupport hsimple T e

/-- The first edge of the selected path is its only walk edge incident to
the first endpoint. -/
theorem walk_dart_edge_eq_firstDart_edge
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hdFst : d.fst = e.1.out.1)
    (hdWalk :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    d.edge =
      (firstDart S F hsupport hsimple T e).edge := by
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hvRange :
      (e.1.out.1.1 : Plane) ∈
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ed) := by
    rw [← Submission.FundamentalWalk.range_dartPath_eq_restrictedEdgePath
        S F hsupport hsimple T d]
    refine ⟨0, ?_⟩
    simp [hdFst]
  have hedge :=
    first_walk_edge_incident
      S F hsupport hsimple T e ed
        (by
          change d.edge ∈
            (Submission.FundamentalWalk.forestWalk
              S F hsupport hsimple T e).edges
          exact hdWalk)
        hvRange
  exact congrArg Subtype.val hedge

/-- The last edge of the selected path is its only walk edge incident to
the second endpoint. -/
theorem walk_dart_edge_eq_lastDart_edge
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hdFst : d.fst = e.1.out.2)
    (hdWalk :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    d.edge =
      (lastDart S F hsupport hsimple T e).edge := by
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hvRange :
      (e.1.out.2.1 : Plane) ∈
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ed) := by
    rw [← Submission.FundamentalWalk.range_dartPath_eq_restrictedEdgePath
        S F hsupport hsimple T d]
    refine ⟨0, ?_⟩
    simp [hdFst]
  have hedge :=
    last_walk_edge_incident
      S F hsupport hsimple T e ed
        (by
          change d.edge ∈
            (Submission.FundamentalWalk.forestWalk
              S F hsupport hsimple T e).edges
          exact hdWalk)
        hvRange
  exact congrArg Subtype.val hedge

end Submission.CycleEndpointNeighborhood
