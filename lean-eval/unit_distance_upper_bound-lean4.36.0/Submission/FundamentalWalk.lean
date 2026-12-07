import Submission.RestrictedDrawing

namespace Submission.FundamentalWalk

open scoped Classical Finset
open Submission.CircleArcs

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The first dart and remaining tail of a walk whose endpoints are
distinct.  Retaining the equality with the original walk lets later
geometric arguments refer to its exact dart list. -/
structure HeadTail {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) where
  mid : V
  head : G.Adj u mid
  tail : G.Walk mid v
  eq_cons : w = SimpleGraph.Walk.cons head tail

noncomputable def headTailOfNe
    {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (w : G.Walk u v) : HeadTail w :=
  let h₀ := w.exists_eq_cons_of_ne hne
  let mid := Classical.choose h₀
  let h₁ := Classical.choose_spec h₀
  let head := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  let tail := Classical.choose h₂
  let eq_cons := Classical.choose_spec h₂
  ⟨mid, head, tail, eq_cons⟩

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

include hsimple

private lemma restricted_not_diag :
    ∀ e ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport,
      ¬e.IsDiag :=
  fun _e he =>
    Submission.PlanarSparsity.restrictedEdges_not_isDiag
      S F hsimple hsupport he

/-- The selected simple walk in the forest between the endpoints of a
non-tree edge. -/
noncomputable def forestWalk
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    T.graph.Walk e.1.out.1 e.1.out.2 :=
  Classical.choose <|
    (Submission.ForestContour.forest_reachable_out T
      (Finset.mem_sdiff.1 e.2).1
      (restricted_not_diag S F hsupport hsimple e.1
        (Finset.mem_sdiff.1 e.2).1)).exists_isPath

lemma forestWalk_isPath
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    (forestWalk S F hsupport hsimple T e).IsPath :=
  Classical.choose_spec <|
    (Submission.ForestContour.forest_reachable_out T
      (Finset.mem_sdiff.1 e.2).1
      (restricted_not_diag S F hsupport hsimple e.1
        (Finset.mem_sdiff.1 e.2).1)).exists_isPath

/-- The two outward-oriented forest darts adjacent to an internal vertex
of the selected fundamental walk. -/
structure InternalDarts
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) where
  left : T.graph.Dart
  right : T.graph.Dart
  left_fst : left.fst = v
  right_fst : right.fst = v
  left_edge_mem :
    left.edge ∈ (forestWalk S F hsupport hsimple T e).edges
  right_edge_mem :
    right.edge ∈ (forestWalk S F hsupport hsimple T e).edges
  edges_ne : left.edge ≠ right.edge
  incident_edge_eq :
    ∀ d : T.graph.Dart,
      d.fst = v →
      d.edge ∈ (forestWalk S F hsupport hsimple T e).edges →
      d.edge = left.edge ∨ d.edge = right.edge

/-- Every non-endpoint vertex in the support of the simple forest walk has
the expected pair of distinct incident walk darts. -/
lemma exists_internalDarts
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈ (forestWalk S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2) :
    Nonempty (InternalDarts S F hsupport hsimple T e v) := by
  obtain ⟨q, p, hqPath, hpPath, hqp⟩ :=
    (forestWalk_isPath S F hsupport hsimple T e).mem_support_iff_exists_append.mp
      hv
  let L := headTailOfNe hvFirst q.reverse
  let R := headTailOfNe hvSecond p
  let dLeft : T.graph.Dart :=
    ⟨(v, L.mid), L.head⟩
  let dRight : T.graph.Dart :=
    ⟨(v, R.mid), R.head⟩
  have hleftQ : dLeft.edge ∈ q.edges := by
    have hleftReverse : dLeft.edge ∈ q.reverse.edges := by
      rw [L.eq_cons]
      simp [dLeft]
    rw [SimpleGraph.Walk.edges_reverse] at hleftReverse
    simpa using hleftReverse
  have hrightP : dRight.edge ∈ p.edges := by
    rw [R.eq_cons]
    simp [dRight]
  have hdisjoint : q.edges.Disjoint p.edges := by
    have hnodup :=
      (forestWalk_isPath S F hsupport hsimple T e).isTrail.edges_nodup
    rw [hqp, SimpleGraph.Walk.edges_append] at hnodup
    exact List.disjoint_of_nodup_append hnodup
  have hedgesNe : dLeft.edge ≠ dRight.edge := by
    intro hedge
    exact hdisjoint hleftQ (hedge ▸ hrightP)
  have hleftW :
      dLeft.edge ∈
        (forestWalk S F hsupport hsimple T e).edges := by
    rw [hqp, SimpleGraph.Walk.edges_append]
    exact List.mem_append.2 (Or.inl hleftQ)
  have hrightW :
      dRight.edge ∈
        (forestWalk S F hsupport hsimple T e).edges := by
    rw [hqp, SimpleGraph.Walk.edges_append]
    exact List.mem_append.2 (Or.inr hrightP)
  have hleftOnly :
      ∀ d : T.graph.Dart,
        d.fst = v → d.edge ∈ q.edges →
        d.edge = dLeft.edge := by
    intro d hdFst hdEdge
    have hdReverse : d.edge ∈ q.reverse.edges := by
      rw [SimpleGraph.Walk.edges_reverse]
      simpa using hdEdge
    rw [L.eq_cons] at hdReverse
    simp only [SimpleGraph.Walk.edges_cons,
      List.mem_cons] at hdReverse
    rcases hdReverse with hhead | htail
    · simpa [dLeft] using hhead
    · have hvEdge : v ∈ d.edge := by
        rw [← hdFst]
        simp [SimpleGraph.Dart.edge, Sym2.mem_iff, - SimpleGraph.Dart.sym2Mk_fst_snd]
      have hvTail : v ∈ L.tail.support :=
        L.tail.mem_support_of_mem_edges htail hvEdge
      have hreversePath : q.reverse.IsPath :=
        hqPath.reverse
      have hconsPath :
          (SimpleGraph.Walk.cons L.head L.tail).IsPath := by
        rw [← L.eq_cons]
        exact hreversePath
      exact False.elim <|
        ((SimpleGraph.Walk.cons_isPath_iff L.head L.tail).1
          hconsPath).2 hvTail
  have hrightOnly :
      ∀ d : T.graph.Dart,
        d.fst = v → d.edge ∈ p.edges →
        d.edge = dRight.edge := by
    intro d hdFst hdEdge
    rw [R.eq_cons] at hdEdge
    simp only [SimpleGraph.Walk.edges_cons,
      List.mem_cons] at hdEdge
    rcases hdEdge with hhead | htail
    · simpa [dRight] using hhead
    · have hvEdge : v ∈ d.edge := by
        rw [← hdFst]
        simp [SimpleGraph.Dart.edge, Sym2.mem_iff, - SimpleGraph.Dart.sym2Mk_fst_snd]
      have hvTail : v ∈ R.tail.support :=
        R.tail.mem_support_of_mem_edges htail hvEdge
      have hconsPath :
          (SimpleGraph.Walk.cons R.head R.tail).IsPath := by
        rw [← R.eq_cons]
        exact hpPath
      exact False.elim <|
        ((SimpleGraph.Walk.cons_isPath_iff R.head R.tail).1
          hconsPath).2 hvTail
  have hincident :
      ∀ d : T.graph.Dart,
        d.fst = v →
        d.edge ∈
          (forestWalk S F hsupport hsimple T e).edges →
        d.edge = dLeft.edge ∨ d.edge = dRight.edge := by
    intro d hdFst hdEdge
    rw [hqp, SimpleGraph.Walk.edges_append] at hdEdge
    rcases List.mem_append.1 hdEdge with hdQ | hdP
    · exact Or.inl (hleftOnly d hdFst hdQ)
    · exact Or.inr (hrightOnly d hdFst hdP)
  exact
    ⟨⟨dLeft, dRight, rfl, rfl,
      hleftW, hrightW, hedgesNe, hincident⟩⟩

/-- A chosen pair of adjacent walk darts at an internal support vertex. -/
noncomputable def internalDarts
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∈ (forestWalk S F hsupport hsimple T e).support)
    (hvFirst : v ≠ e.1.out.1)
    (hvSecond : v ≠ e.1.out.2) :
    InternalDarts S F hsupport hsimple T e v :=
  Classical.choice
    (exists_internalDarts
      S F hsupport hsimple T e v hv hvFirst hvSecond)

lemma endpoints_ne
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    e.1.out.1 ≠ e.1.out.2 := by
  intro h
  apply restricted_not_diag S F hsupport hsimple e.1
    (Finset.mem_sdiff.1 e.2).1
  rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
  exact h

/-- The head/tail decomposition of the selected forest walk. -/
noncomputable def forestHeadTail
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    HeadTail (forestWalk S F hsupport hsimple T e) :=
  headTailOfNe (endpoints_ne S F hsupport hsimple T e)
    (forestWalk S F hsupport hsimple T e)

/-- The exact geometric realization of `forestWalk`. -/
noncomputable def forestPath
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Path (e.1.out.1.1 : Plane) (e.1.out.2.1 : Plane) :=
  Submission.DrawingPaths.nonemptyWalkPath
    (fun z : ↥S => (z.1 : Plane))
    (Submission.RestrictedDrawing.dartPath
      S F hsupport hsimple T)
    (forestHeadTail S F hsupport hsimple T e).head
    (forestHeadTail S F hsupport hsimple T e).tail

lemma range_forestPath
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Set.range (forestPath S F hsupport hsimple T e) =
      ⋃ d ∈ (forestWalk S F hsupport hsimple T e).darts,
        Set.range
          (Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T d) := by
  let D := forestHeadTail S F hsupport hsimple T e
  rw [forestPath,
    Submission.DrawingPaths.range_nonemptyWalkPath]
  rw [← D.eq_cons]

lemma range_dartPath_eq_restrictedEdgePath
    (d : T.graph.Dart) :
    Set.range
        (Submission.RestrictedDrawing.dartPath
          S F hsupport hsimple T d) =
      Set.range
        (Submission.RestrictedDrawing.restrictedEdgePath
          S F hsupport hsimple
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T d)) := by
  unfold Submission.RestrictedDrawing.dartPath
  exact Submission.DrawingPaths.range_reorient _ _

/-- The whole carrier of any forest edge occurring in the selected walk
is contained in the geometric forest path, independently of dart
orientation. -/
lemma range_restrictedEdgePath_subset_forestPath_of_dart_edge_mem
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (forestWalk S F hsupport hsimple T e).edges) :
    Set.range
        (Submission.RestrictedDrawing.restrictedEdgePath
          S F hsupport hsimple
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T d)) ⊆
      Set.range (forestPath S F hsupport hsimple T e) := by
  change
    d.edge ∈
      (forestWalk S F hsupport hsimple T e).darts.map
        SimpleGraph.Dart.edge at hd
  obtain ⟨d', hd'Mem, hd'Edge⟩ := List.mem_map.1 hd
  have hrestricted :
      Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d' =
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d := by
    apply Subtype.ext
    exact hd'Edge
  intro x hx
  rw [range_forestPath S F hsupport hsimple T e]
  refine Set.mem_iUnion.2
    ⟨d', Set.mem_iUnion.2 ⟨hd'Mem, ?_⟩⟩
  rw [range_dartPath_eq_restrictedEdgePath
    S F hsupport hsimple T d']
  rw [hrestricted]
  exact hx

/-- If a supporting vertex lies on the geometric realization of the
selected forest path, then the vertex occurs in the underlying walk. -/
lemma mem_support_of_point_mem_forestPath
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      (v.1 : Plane) ∈
        Set.range (forestPath S F hsupport hsimple T e)) :
    v ∈ (forestWalk S F hsupport hsimple T e).support := by
  rw [range_forestPath S F hsupport hsimple T e] at hv
  obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hv
  obtain ⟨hdMem, hvd⟩ := Set.mem_iUnion.1 hd
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hvEdge :
      (v.1 : Plane) ∈
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ed) := by
    rw [← range_dartPath_eq_restrictedEdgePath
      S F hsupport hsimple T d]
    exact hvd
  have hvEndpoints :=
    Submission.RestrictedDrawing.mem_points_of_mem_restrictedEdgePath_range
        S F hsupport hsimple ed hvEdge v.1.2
  have hout :
      (ed.1.out.1 = d.fst ∧ ed.1.out.2 = d.snd) ∨
        (ed.1.out.1 = d.snd ∧ ed.1.out.2 = d.fst) := by
    have hedge :
        s(ed.1.out.1, ed.1.out.2) =
          s(d.fst, d.snd) := by
      rw [Sym2.mk, ed.1.out_eq]
      rfl
    exact Sym2.eq_iff.mp hedge
  rcases hvEndpoints with hv | hv <;>
    rcases hout with hout | hout
  · have hvdFst : v = d.fst := by
      apply Subtype.ext
      apply Subtype.ext
      exact hv.trans
        (congrArg (fun z : ↥S => (z.1 : Plane)) hout.1)
    rw [hvdFst]
    exact
      SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts
        (forestWalk S F hsupport hsimple T e) hdMem
  · have hvdSnd : v = d.snd := by
      apply Subtype.ext
      apply Subtype.ext
      exact hv.trans
        (congrArg (fun z : ↥S => (z.1 : Plane)) hout.1)
    rw [hvdSnd]
    exact
      SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts
        (forestWalk S F hsupport hsimple T e) hdMem
  · have hvdSnd : v = d.snd := by
      apply Subtype.ext
      apply Subtype.ext
      exact hv.trans
        (congrArg (fun z : ↥S => (z.1 : Plane)) hout.2)
    rw [hvdSnd]
    exact
      SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts
        (forestWalk S F hsupport hsimple T e) hdMem
  · have hvdFst : v = d.fst := by
      apply Subtype.ext
      apply Subtype.ext
      exact hv.trans
        (congrArg (fun z : ↥S => (z.1 : Plane)) hout.2)
    rw [hvdFst]
    exact
      SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts
        (forestWalk S F hsupport hsimple T e) hdMem

lemma dartPath_open_avoids_points
    (d : T.graph.Dart) (t : unitInterval)
    (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    Submission.RestrictedDrawing.dartPath
        S F hsupport hsimple T d t ∉ P := by
  unfold Submission.RestrictedDrawing.dartPath
  apply Submission.DrawingPaths.reorient_open_avoids
  intro u hu
  exact
    Submission.RestrictedDrawing.restrictedEdgePath_open_avoids_points
      S F hsupport hsimple
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d) u hu
  exact ht

lemma forestPath_injective
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Function.Injective (forestPath S F hsupport hsimple T e) := by
  let D := forestHeadTail S F hsupport hsimple T e
  have hpath :
      (SimpleGraph.Walk.cons D.head D.tail).IsPath := by
    rw [← D.eq_cons]
    exact forestWalk_isPath S F hsupport hsimple T e
  exact
    Submission.RestrictedDrawing.nonemptyForestWalkPath_injective
      S F hsupport hsimple hembedded T D.head D.tail hpath

/-- The non-tree arc used to close the selected forest path. -/
noncomputable def closingPath
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Path (e.1.out.1.1 : Plane) (e.1.out.2.1 : Plane) :=
  Submission.RestrictedDrawing.restrictedEdgePath
    S F hsupport hsimple
      ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩

/-- The exact forest path and closing arc meet only at their two common
endpoints. -/
lemma forestPath_inter_closingPath
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Set.range (forestPath S F hsupport hsimple T e) ∩
        Set.range (closingPath S F hsupport hsimple T e) ⊆
      {(e.1.out.1.1 : Plane), (e.1.out.2.1 : Plane)} := by
  intro x hx
  rw [range_forestPath S F hsupport hsimple T e] at hx
  simp only [Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx ⊢
  obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hx.1
  obtain ⟨hdmem, hxd⟩ := Set.mem_iUnion.1 hd
  let ee :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
    ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
  have hne :
      ee ≠
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d := by
    intro hed
    have hedge : e.1 = d.edge := congrArg Subtype.val hed
    exact (Finset.mem_sdiff.1 e.2).2 <| by
      rw [hedge]
      exact SimpleGraph.mem_edgeFinset.2 d.edge_mem
  have hcommon :=
    Submission.RestrictedDrawing.common_mem_restrictedEdgePath_ranges
      S F hsupport hsimple hembedded hne hx.2 (by
        rw [← range_dartPath_eq_restrictedEdgePath
          S F hsupport hsimple T d]
        exact hxd)
  exact hcommon.1

/-- The explicit fundamental Jordan curve, retaining the chosen forest
walk rather than only a coarse union-of-forest-edges range bound. -/
noncomputable def jordanCurve
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Metric.sphere (0 : Plane) 1 → Plane :=
  Submission.JordanLoops.twoPathLoop
      (forestPath S F hsupport hsimple T e)
      (closingPath S F hsupport hsimple T e) ∘
    Submission.Transport.sphereEquiv

lemma jordanCurve_continuous
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Continuous (jordanCurve S F hsupport hsimple T e) :=
  (Submission.JordanLoops.continuous_twoPathLoop
      (forestPath S F hsupport hsimple T e)
      (closingPath S F hsupport hsimple T e)).comp
    Submission.Transport.sphereEquiv.continuous

lemma jordanCurve_injective
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Function.Injective (jordanCurve S F hsupport hsimple T e) := by
  apply Function.Injective.comp
  · exact
      Submission.JordanLoops.twoPathLoop_injective
        (forestPath S F hsupport hsimple T e)
        (closingPath S F hsupport hsimple T e)
        (forestPath_injective
          S F hsupport hsimple T hembedded e)
        (Submission.RestrictedDrawing.restrictedEdgePath_injective
          S F hsupport hsimple
            ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩)
        (forestPath_inter_closingPath
          S F hsupport hsimple T hembedded e)
  · exact Submission.Transport.sphereEquiv.injective

lemma range_jordanCurve
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Set.range (jordanCurve S F hsupport hsimple T e) =
      Set.range (forestPath S F hsupport hsimple T e) ∪
        Set.range (closingPath S F hsupport hsimple T e) := by
  calc
    Set.range (jordanCurve S F hsupport hsimple T e) =
        Set.range
          (Submission.JordanLoops.twoPathLoop
            (forestPath S F hsupport hsimple T e)
            (closingPath S F hsupport hsimple T e)) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨z, rfl⟩
        exact ⟨Submission.Transport.sphereEquiv z, rfl⟩
      · rintro _ ⟨z, rfl⟩
        obtain ⟨w, hw⟩ :=
          Submission.Transport.sphereEquiv.surjective z
        exact
          ⟨w, by
            simp only [jordanCurve, Function.comp_apply, hw]⟩
    _ = _ :=
      Submission.JordanLoops.range_twoPathLoop
        (forestPath S F hsupport hsimple T e)
        (closingPath S F hsupport hsimple T e)

/-- Every point of a fundamental Jordan curve lies on one of the
restricted edges of the ambient drawing. -/
lemma range_jordanCurve_subset_all_restrictedEdge_ranges
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Set.range (jordanCurve S F hsupport hsimple T e) ⊆
      ⋃ f :
          ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport),
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple f) := by
  intro x hx
  rw [range_jordanCurve S F hsupport hsimple T e,
    range_forestPath S F hsupport hsimple T e] at hx
  rcases hx with hxForest | hxClosing
  · obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hxForest
    obtain ⟨_hdMem, hxd⟩ := Set.mem_iUnion.1 hd
    refine Set.mem_iUnion.2
      ⟨Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d, ?_⟩
    rw [← range_dartPath_eq_restrictedEdgePath
      S F hsupport hsimple T d]
    exact hxd
  · refine Set.mem_iUnion.2
      ⟨⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩, ?_⟩
    simpa [closingPath] using hxClosing

/-- A supporting vertex outside the support of the selected forest walk is
not a point of its fundamental Jordan curve. -/
lemma point_not_mem_jordanCurve_of_not_mem_support
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∉ (forestWalk S F hsupport hsimple T e).support) :
    (v.1 : Plane) ∉
      Set.range (jordanCurve S F hsupport hsimple T e) := by
  intro hvr
  rw [range_jordanCurve S F hsupport hsimple T e] at hvr
  rcases hvr with hvForest | hvClosing
  · exact hv <|
      mem_support_of_point_mem_forestPath
        S F hsupport hsimple T e v hvForest
  · let ee :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
      ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
    have hvEndpoints :=
      Submission.RestrictedDrawing.mem_points_of_mem_restrictedEdgePath_range
          S F hsupport hsimple ee
          (by simpa [closingPath, ee] using hvClosing) v.1.2
    rcases hvEndpoints with hv₁ | hv₂
    · apply hv
      have hvEq : v = e.1.out.1 := by
        apply Subtype.ext
        simpa [ee] using hv₁
      rw [hvEq]
      exact
        (forestWalk S F hsupport hsimple T e).start_mem_support
    · apply hv
      have hvEq : v = e.1.out.2 := by
        apply Subtype.ext
        simpa [ee] using hv₂
      rw [hvEq]
      exact
        (forestWalk S F hsupport hsimple T e).end_mem_support

/-- An interior point of a forest edge outside the selected fundamental
walk is off the fundamental Jordan curve.  This is the branch-edge case
needed by boundary-side transport. -/
lemma dartPath_open_not_mem_jordanCurve_of_edge_not_mem
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (forestWalk S F hsupport hsimple T e).edges)
    (t : unitInterval) (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    Submission.RestrictedDrawing.dartPath
        S F hsupport hsimple T d t ∉
      Set.range (jordanCurve S F hsupport hsimple T e) := by
  let x : Plane :=
    Submission.RestrictedDrawing.dartPath
      S F hsupport hsimple T d t
  have hxNotP : x ∉ P :=
    dartPath_open_avoids_points
      S F hsupport hsimple T d t ht
  rw [range_jordanCurve S F hsupport hsimple T e,
    range_forestPath S F hsupport hsimple T e]
  intro hx
  rcases hx with hxForest | hxClosing
  · obtain ⟨d', hd'⟩ := Set.mem_iUnion.1 hxForest
    obtain ⟨hd'Mem, hxd'⟩ := Set.mem_iUnion.1 hd'
    have hEdgeNe : d.edge ≠ d'.edge := by
      intro hEdge
      apply hd
      change
        d.edge ∈
          (forestWalk S F hsupport hsimple T e).darts.map
            SimpleGraph.Dart.edge
      exact List.mem_map.2 ⟨d', hd'Mem, hEdge.symm⟩
    have hcommon :=
      Submission.RestrictedDrawing.common_mem_dartPath_ranges
        S F hsupport hsimple hembedded T hEdgeNe
        (show x ∈ Set.range
            (Submission.RestrictedDrawing.dartPath
              S F hsupport hsimple T d) from ⟨t, rfl⟩)
        hxd'
    apply hxNotP
    rcases hcommon.1 with h | h
    · rw [h]
      exact d.fst.1.2
    · rw [h]
      exact d.snd.1.2
  · let dd :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    let ee :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
      ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
    have hde : dd ≠ ee := by
      intro h
      apply (Finset.mem_sdiff.1 e.2).2
      have hedge : d.edge = e.1 := congrArg Subtype.val h
      rw [← hedge]
      exact SimpleGraph.mem_edgeFinset.2 d.edge_mem
    have hxd :
        x ∈ Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple dd) := by
      rw [← range_dartPath_eq_restrictedEdgePath
        S F hsupport hsimple T d]
      exact ⟨t, rfl⟩
    have hcommon :=
      Submission.RestrictedDrawing.common_mem_restrictedEdgePath_ranges
        S F hsupport hsimple hembedded hde hxd
        (by simpa [closingPath, ee] using hxClosing)
    have hout :
        (dd.1.out.1 = d.fst ∧ dd.1.out.2 = d.snd) ∨
          (dd.1.out.1 = d.snd ∧ dd.1.out.2 = d.fst) := by
      have hedge :
          s(dd.1.out.1, dd.1.out.2) =
            s(d.fst, d.snd) := by
        rw [Sym2.mk, dd.1.out_eq]
        rfl
      exact (Sym2.eq_iff.mp hedge)
    apply hxNotP
    rcases hout with hout | hout <;>
      rcases hcommon.1 with h | h
    · rw [h, congrArg (fun z : ↥S => (z.1 : Plane)) hout.1]
      exact d.fst.1.2
    · rw [h, congrArg (fun z : ↥S => (z.1 : Plane)) hout.2]
      exact d.snd.1.2
    · rw [h, congrArg (fun z : ↥S => (z.1 : Plane)) hout.1]
      exact d.snd.1.2
    · rw [h, congrArg (fun z : ↥S => (z.1 : Plane)) hout.2]
      exact d.fst.1.2

/-- All strict-interior points of one hanging forest edge lie on the same
side of the fundamental Jordan curve. -/
lemma dartPath_interior_same_boundedSide_of_edge_not_mem
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (forestWalk S F hsupport hsimple T e).edges)
    (s t : unitInterval)
    (hs : (s : ℝ) ∈ Set.Ioo 0 1)
    (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    Submission.RestrictedDrawing.dartPath
          S F hsupport hsimple T d s ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range (jordanCurve S F hsupport hsimple T e)) ↔
      Submission.RestrictedDrawing.dartPath
          S F hsupport hsimple T d t ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range (jordanCurve S F hsupport hsimple T e)) := by
  let p :=
    Submission.RestrictedDrawing.dartPath
      S F hsupport hsimple T d
  apply
    Submission.JordanLoops.path_endpoints_same_boundedSide_of_disjoint
      (jordanCurve S F hsupport hsimple T e)
      (jordanCurve_continuous S F hsupport hsimple T e)
      (p.subpath s t)
  rw [Set.disjoint_left]
  intro x hx hxr
  rw [Path.range_subpath] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have huOpen : (u : ℝ) ∈ Set.Ioo 0 1 := by
    rcases Set.mem_uIcc.1 hu with hu | hu
    · have hsu : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      have hut : (u : ℝ) ≤ (t : ℝ) := by exact_mod_cast hu.2
      exact ⟨hs.1.trans_le hsu, hut.trans_lt ht.2⟩
    · have htu : (t : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      have hus : (u : ℝ) ≤ (s : ℝ) := by exact_mod_cast hu.2
      exact ⟨ht.1.trans_le htu, hus.trans_lt hs.2⟩
  exact
    (dartPath_open_not_mem_jordanCurve_of_edge_not_mem
      S F hsupport hsimple T hembedded e d hd u huOpen)
      (by simpa only [p] using hxr)

/-- The strict interior of every other non-tree edge is disjoint from the
explicit fundamental Jordan curve. -/
lemma disjoint_open_edge_jordanCurve
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f) :
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    Disjoint
      (pf '' {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1})
      (Set.range (jordanCurve S F hsupport hsimple T e)) := by
  dsimp only
  let ee :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
    ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
  let ff :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
    ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  have hffee : ff ≠ ee := by
    intro h
    apply hef
    exact Subtype.ext (congrArg Subtype.val h).symm
  rw [range_jordanCurve S F hsupport hsimple T e,
    range_forestPath S F hsupport hsimple T e,
    Set.disjoint_left]
  intro x hxf hxr
  rcases hxr with hxForest | hxClosing
  · obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hxForest
    obtain ⟨_hdMem, hxd⟩ := Set.mem_iUnion.1 hd
    have hfd :
        ff ≠
          Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d := by
      intro h
      have hedge : f.1 = d.edge := congrArg Subtype.val h
      exact (Finset.mem_sdiff.1 f.2).2 <| by
        rw [hedge]
        exact SimpleGraph.mem_edgeFinset.2 d.edge_mem
    exact
      Set.disjoint_left.1
        (Submission.RestrictedDrawing.disjoint_open_restrictedEdgePath_range
            S F hsupport hsimple hembedded hfd)
        (by simpa [ff] using hxf)
        (by
          rw [← range_dartPath_eq_restrictedEdgePath
            S F hsupport hsimple T d]
          exact hxd)
  · exact
      Set.disjoint_left.1
        (Submission.RestrictedDrawing.disjoint_open_restrictedEdgePath_range
            S F hsupport hsimple hembedded hffee)
        (by simpa [ff] using hxf)
        (by simpa [closingPath, ee] using hxClosing)

/-- In particular, the two fixed interior samples of another non-tree
edge have the same bounded-side status for the explicit fundamental
curve. -/
lemma middleThird_same_boundedSide
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f) :
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    pf Submission.DrawingPaths.oneThird ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range (jordanCurve S F hsupport hsimple T e)) ↔
      pf Submission.DrawingPaths.twoThirds ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range (jordanCurve S F hsupport hsimple T e)) := by
  dsimp only
  let pf :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  have hmiddle :
      Disjoint
        (Set.range (Submission.DrawingPaths.middleThird pf))
        (Set.range (jordanCurve S F hsupport hsimple T e)) :=
    (disjoint_open_edge_jordanCurve
      S F hsupport hsimple T hembedded e f hef).mono
        (Submission.DrawingPaths.range_middleThird_subset_open pf)
        (fun _ h => h)
  exact
    Submission.JordanLoops.path_endpoints_same_boundedSide_of_disjoint
      (jordanCurve S F hsupport hsimple T e)
      (jordanCurve_continuous S F hsupport hsimple T e)
      (Submission.DrawingPaths.middleThird pf) hmiddle

/-- Any two strict-interior samples of another non-tree edge have the same
bounded-side status for the explicit fundamental curve. -/
lemma open_edge_same_boundedSide
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (s t : unitInterval)
    (hs : (s : ℝ) ∈ Set.Ioo 0 1)
    (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    pf s ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range (jordanCurve S F hsupport hsimple T e)) ↔
      pf t ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range (jordanCurve S F hsupport hsimple T e)) := by
  dsimp only
  let pf :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  apply
    Submission.JordanLoops.path_endpoints_same_boundedSide_of_disjoint
      (jordanCurve S F hsupport hsimple T e)
      (jordanCurve_continuous S F hsupport hsimple T e)
      (pf.subpath s t)
  rw [Set.disjoint_left]
  intro x hx hxr
  rw [Path.range_subpath] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  apply Set.disjoint_left.1
    (disjoint_open_edge_jordanCurve
      S F hsupport hsimple T hembedded e f hef)
  · refine ⟨u, ?_, rfl⟩
    rcases Set.mem_uIcc.1 hu with hu | hu
    · have hsu : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      have hut : (u : ℝ) ≤ (t : ℝ) := by exact_mod_cast hu.2
      exact ⟨hs.1.trans_le hsu, hut.trans_lt ht.2⟩
    · have htu : (t : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      have hus : (u : ℝ) ≤ (s : ℝ) := by exact_mod_cast hu.2
      exact ⟨ht.1.trans_le htu, hus.trans_lt hs.2⟩
  · exact hxr

end Submission.FundamentalWalk
