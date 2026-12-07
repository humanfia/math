import Submission.DrawingPaths
import Submission.ForestContour
import Submission.JordanFrontier
import Submission.JordanLoops
import Submission.PlanarSparsity
import Mathlib.Topology.Subpath

namespace Submission.RestrictedDrawing

open scoped Classical Finset
open Submission.CircleArcs

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)

/-- Recover the original selected edge represented by an edge retyped on
the supporting vertex set. -/
noncomputable def originalEdge
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) :
    ↥F :=
  (Submission.PlanarSparsity.restrictEdgeEquiv S F hsupport).symm e

lemma restrict_originalEdge
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) :
    Submission.PlanarSparsity.restrictEdge S
        (originalEdge S F hsupport e).1
        (hsupport (originalEdge S F hsupport e).1
          (originalEdge S F hsupport e).2) =
      e.1 := by
  have h :=
    Equiv.apply_symm_apply
      (Submission.PlanarSparsity.restrictEdgeEquiv S F hsupport) e
  exact congrArg Subtype.val h

/-- The original circular path represented by an oriented restricted edge. -/
noncomputable def restrictedEdgePath
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) :
    Path (e.1.out.1.1 : Plane) (e.1.out.2.1 : Plane) := by
  let e₀ := originalEdge S F hsupport e
  let p := Submission.DrawingPaths.edgeArcPath P
    ⟨e₀.1, hsimple e₀.2⟩
  apply Submission.DrawingPaths.reorient p
  calc
    s((e₀.1.out.1 : Plane), (e₀.1.out.2 : Plane)) =
        Sym2.map (fun v : ↥P => (v : Plane)) e₀.1 := by
      have h := congrArg (Sym2.map fun v : ↥P => (v : Plane))
        e₀.1.out_eq
      rw [← Prod.eta e₀.1.out, Sym2.map_mk] at h
      exact h
    _ = Sym2.map (fun v : ↥S => (v.1 : Plane)) e.1 := by
      have h := congrArg (Sym2.map fun v : ↥P => (v : Plane))
        (Submission.PlanarSparsity.map_restrictEdge S e₀.1
          (hsupport e₀.1 e₀.2))
      have hmap :
          Sym2.map (fun v : ↥P => (v : Plane)) e₀.1 =
            Sym2.map (fun v : ↥S => (v.1 : Plane))
              (Submission.PlanarSparsity.restrictEdge S e₀.1
                (hsupport e₀.1 e₀.2)) := by
        simpa only [Sym2.map_map, Function.comp_apply] using h.symm
      exact hmap.trans <| congrArg
        (Sym2.map fun v : ↥S => (v.1 : Plane))
        (restrict_originalEdge S F hsupport e)
    _ = s((e.1.out.1.1 : Plane), (e.1.out.2.1 : Plane)) := by
      have h := congrArg (Sym2.map fun v : ↥S => (v.1 : Plane))
        e.1.out_eq
      rw [← Prod.eta e.1.out, Sym2.map_mk] at h
      exact h.symm

lemma range_restrictedEdgePath
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) :
    Set.range (restrictedEdgePath S F hsupport hsimple e) =
      arcCarrier
        (chosenArc P
          ⟨(originalEdge S F hsupport e).1,
            hsimple (originalEdge S F hsupport e).2⟩).1 := by
  unfold restrictedEdgePath
  rw [Submission.DrawingPaths.range_reorient,
    Submission.DrawingPaths.range_edgeArcPath]

lemma restrictedEdgePath_injective
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) :
    Function.Injective
      (restrictedEdgePath S F hsupport hsimple e) := by
  unfold restrictedEdgePath
  apply Submission.DrawingPaths.injective_reorient
  exact Submission.DrawingPaths.edgeArcPath_injective P
    ⟨(originalEdge S F hsupport e).1,
      hsimple (originalEdge S F hsupport e).2⟩

/-- The open part of a restricted edge avoids every point of the ambient
finite point set. -/
lemma restrictedEdgePath_open_avoids_points
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (t : unitInterval) (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    restrictedEdgePath S F hsupport hsimple e t ∉ P := by
  unfold restrictedEdgePath
  apply Submission.DrawingPaths.reorient_open_avoids
  intro u hu
  exact
    Submission.DrawingPaths.edgeArcPath_open_avoids_points P
      ⟨(originalEdge S F hsupport e).1,
        hsimple (originalEdge S F hsupport e).2⟩ u hu
  exact ht

lemma original_endpoint_iff
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (x : Plane) :
    (x = (originalEdge S F hsupport e).1.out.1.1 ∨
        x = (originalEdge S F hsupport e).1.out.2.1) ↔
      (x = e.1.out.1.1 ∨ x = e.1.out.2.1) := by
  have hedge :
      s(((originalEdge S F hsupport e).1.out.1 : ↥P),
          ((originalEdge S F hsupport e).1.out.2 : ↥P)) =
        Sym2.map (fun v : ↥S => v.1) e.1 := by
    rw [Sym2.mk, (originalEdge S F hsupport e).1.out_eq]
    calc
      (originalEdge S F hsupport e).1 =
          Sym2.map (fun v : ↥S => v.1)
            (Submission.PlanarSparsity.restrictEdge S
              (originalEdge S F hsupport e).1
              (hsupport (originalEdge S F hsupport e).1
                (originalEdge S F hsupport e).2)) :=
        (Submission.PlanarSparsity.map_restrictEdge S
          (originalEdge S F hsupport e).1
          (hsupport (originalEdge S F hsupport e).1
            (originalEdge S F hsupport e).2)).symm
      _ = Sym2.map (fun v : ↥S => v.1) e.1 := by
        rw [restrict_originalEdge]
  have hedgePlane :
      s(((originalEdge S F hsupport e).1.out.1 : Plane),
          ((originalEdge S F hsupport e).1.out.2 : Plane)) =
        s((e.1.out.1.1 : Plane), (e.1.out.2.1 : Plane)) := by
    have h := congrArg
      (Sym2.map fun v : ↥P => (v : Plane)) hedge
    rw [Sym2.map_mk, Sym2.map_map] at h
    have he := congrArg
      (Sym2.map fun v : ↥S => (v.1 : Plane)) e.1.out_eq
    rw [Sym2.map_mk] at he
    exact h.trans he.symm
  rw [Sym2.eq_iff] at hedgePlane
  rcases hedgePlane with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp [h₁, h₂]
  · simp [h₁, h₂, or_comm]

/-- A point of the ambient finite set lying on a restricted closed arc is
one of that edge's endpoints. -/
lemma mem_points_of_mem_restrictedEdgePath_range
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    {x : Plane}
    (hxRange :
      x ∈ Set.range
        (restrictedEdgePath S F hsupport hsimple e))
    (hxP : x ∈ P) :
    x = e.1.out.1.1 ∨ x = e.1.out.2.1 := by
  let e₀ := originalEdge S F hsupport e
  let a := chosenArc P ⟨e₀.1, hsimple e₀.2⟩
  have hxCarrier : x ∈ arcCarrier a.1 := by
    simpa [a, e₀, range_restrictedEdgePath] using hxRange
  have hxNeCenter : x ≠ a.1.1 := by
    intro h
    have hdist := hxCarrier.1
    rw [h, dist_self] at hdist
    norm_num at hdist
  have hxNeighbor : x ∈ unitNeighbors P a.1.1 :=
    Finset.mem_filter.2 ⟨hxP, hxNeCenter, hxCarrier.1⟩
  have hxBoundary :
      angleFrom a.1.1 x = angleFrom a.1.1 a.1.2.1 ∨
        angleFrom a.1.1 x = angleFrom a.1.1 a.1.2.2 := by
    rcases hxCarrier.2.1.eq_or_lt with hleft | hleft
    · exact Or.inl hleft.symm
    · rcases hxCarrier.2.2.lt_or_eq with hright | hright
      · exfalso
        exact
          Set.disjoint_left.1
            (arcInterior_disjoint_points P a.2)
            ⟨hxCarrier.1, hleft, hright⟩ hxP
      · exact Or.inr hright
  have hxChosen :
      x = a.1.2.1 ∨ x = a.1.2.2 := by
    rcases hxBoundary with hleft | hright
    · exact Or.inl <|
        angleFrom_injectiveOn_neighbors P a.1.1
          hxNeighbor (arcWitness_left_mem_neighbors P a.2)
          hleft
    · exact Or.inr <|
        angleFrom_injectiveOn_neighbors P a.1.1
          hxNeighbor (arcWitness_right_mem_neighbors P a.2)
          hright
  apply (original_endpoint_iff S F hsupport e x).1
  apply
    (Submission.DrawingPaths.chosenArc_endpoint_iff_out
      P ⟨e₀.1, hsimple e₀.2⟩ x).1
  simpa [a] using hxChosen

lemma originalEdge_ne
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (hef : e ≠ f) :
    originalEdge S F hsupport e ≠ originalEdge S F hsupport f := by
  exact fun h => hef <|
    Equiv.injective
      (Submission.PlanarSparsity.restrictEdgeEquiv S F hsupport).symm h

/-- Distinct restricted edges can meet only at a common endpoint. -/
lemma common_mem_restrictedEdgePath_ranges
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (hef : e ≠ f) {x : Plane}
    (hxe : x ∈ Set.range
      (restrictedEdgePath S F hsupport hsimple e))
    (hxf : x ∈ Set.range
      (restrictedEdgePath S F hsupport hsimple f)) :
    (x = e.1.out.1.1 ∨ x = e.1.out.2.1) ∧
      (x = f.1.out.1.1 ∨ x = f.1.out.2.1) := by
  let e₀ := originalEdge S F hsupport e
  let f₀ := originalEdge S F hsupport f
  have he₀f₀ : e₀ ≠ f₀ := originalEdge_ne S F hsupport hef
  have hdisj :
      Disjoint
        (arcInterior (chosenArc P ⟨e₀.1, hsimple e₀.2⟩).1)
        (arcInterior (chosenArc P ⟨f₀.1, hsimple f₀.2⟩).1) := by
    simpa [chosenArcInterior, hsimple e₀.2, hsimple f₀.2] using
      hembedded e₀.1 e₀.2 f₀.1 f₀.2
        (Subtype.coe_ne_coe.2 he₀f₀)
  have hcommon :=
    Submission.ArcPaths.common_mem_arcCarriers_eq_endpoints
      P
      (chosenArc P ⟨e₀.1, hsimple e₀.2⟩).1
      (chosenArc P ⟨f₀.1, hsimple f₀.2⟩).1
      (chosenArc P ⟨e₀.1, hsimple e₀.2⟩).2
      (chosenArc P ⟨f₀.1, hsimple f₀.2⟩).2
      hdisj
      (by simpa [e₀, range_restrictedEdgePath] using hxe)
      (by simpa [f₀, range_restrictedEdgePath] using hxf)
  constructor
  · apply (original_endpoint_iff S F hsupport e x).1
    apply
      (Submission.DrawingPaths.chosenArc_endpoint_iff_out
        P ⟨e₀.1, hsimple e₀.2⟩ x).1
    exact hcommon.1
  · apply (original_endpoint_iff S F hsupport f x).1
    apply
      (Submission.DrawingPaths.chosenArc_endpoint_iff_out
        P ⟨f₀.1, hsimple f₀.2⟩ x).1
    exact hcommon.2

/-- The open part of one restricted edge is disjoint from the whole closed
carrier of every other restricted edge. -/
lemma disjoint_open_restrictedEdgePath_range
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (hef : e ≠ f) :
    Disjoint
      (restrictedEdgePath S F hsupport hsimple e ''
        {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1})
      (Set.range (restrictedEdgePath S F hsupport hsimple f)) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, ht, rfl⟩ hxf
  have hcommon :=
    common_mem_restrictedEdgePath_ranges
      S F hsupport hsimple hembedded hef
      (show restrictedEdgePath S F hsupport hsimple e t ∈
          Set.range (restrictedEdgePath S F hsupport hsimple e) from
        ⟨t, rfl⟩)
      hxf
  have hxP :
      restrictedEdgePath S F hsupport hsimple e t ∈ P := by
    rcases hcommon.1 with h | h
    · rw [h]
      exact e.1.out.1.1.2
    · rw [h]
      exact e.1.out.2.1.2
  exact
    restrictedEdgePath_open_avoids_points
      S F hsupport hsimple e t ht hxP

/-- Vertex-disjoint restricted edges have disjoint closed carriers. -/
lemma disjoint_restrictedEdgePath_ranges
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (hef : e ≠ f) (hvertices : Disjoint e.1.toFinset f.1.toFinset) :
    Disjoint
      (Set.range (restrictedEdgePath S F hsupport hsimple e))
      (Set.range (restrictedEdgePath S F hsupport hsimple f)) := by
  rw [Set.disjoint_left]
  intro x hxe hxf
  have hcommon :=
    common_mem_restrictedEdgePath_ranges
      S F hsupport hsimple hembedded hef hxe hxf
  rcases hcommon.1 with he₁ | he₂ <;>
    rcases hcommon.2 with hf₁ | hf₂
  · have hv : e.1.out.1 = f.1.out.1 := by
      apply Subtype.ext
      apply Subtype.ext
      exact he₁.symm.trans hf₁
    apply Finset.disjoint_left.1 hvertices
      (Sym2.mem_toFinset.2 (Sym2.out_fst_mem e.1))
    rw [hv]
    exact Sym2.mem_toFinset.2 (Sym2.out_fst_mem f.1)
  · have hv : e.1.out.1 = f.1.out.2 := by
      apply Subtype.ext
      apply Subtype.ext
      exact he₁.symm.trans hf₂
    apply Finset.disjoint_left.1 hvertices
      (Sym2.mem_toFinset.2 (Sym2.out_fst_mem e.1))
    rw [hv]
    exact Sym2.mem_toFinset.2 (Sym2.out_snd_mem f.1)
  · have hv : e.1.out.2 = f.1.out.1 := by
      apply Subtype.ext
      apply Subtype.ext
      exact he₂.symm.trans hf₁
    apply Finset.disjoint_left.1 hvertices
      (Sym2.mem_toFinset.2 (Sym2.out_snd_mem e.1))
    rw [hv]
    exact Sym2.mem_toFinset.2 (Sym2.out_fst_mem f.1)
  · have hv : e.1.out.2 = f.1.out.2 := by
      apply Subtype.ext
      apply Subtype.ext
      exact he₂.symm.trans hf₂
    apply Finset.disjoint_left.1 hvertices
      (Sym2.mem_toFinset.2 (Sym2.out_snd_mem e.1))
    rw [hv]
    exact Sym2.mem_toFinset.2 (Sym2.out_snd_mem f.1)

/-- The restricted edge underlying a forest dart. -/
def dartRestrictedEdge
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (d : T.graph.Dart) :
    ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
  ⟨d.edge, T.edgeFinset_subset
    (SimpleGraph.mem_edgeFinset.2 d.edge_mem)⟩

/-- The original selected edge underlying a forest dart. -/
noncomputable def dartOriginalEdge
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (d : T.graph.Dart) : ↥F :=
  originalEdge S F hsupport (dartRestrictedEdge S F hsupport T d)

/-- Orient the restricted circular edge underlying a dart. -/
noncomputable def dartPath
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (d : T.graph.Dart) :
    Path (d.fst.1 : Plane) (d.snd.1 : Plane) := by
  let e := dartRestrictedEdge S F hsupport T d
  let p := restrictedEdgePath S F hsupport hsimple e
  apply Submission.DrawingPaths.reorient p
  change
    s((e.1.out.1.1 : Plane), (e.1.out.2.1 : Plane)) =
      s((d.fst.1 : Plane), (d.snd.1 : Plane))
  calc
    s((e.1.out.1.1 : Plane), (e.1.out.2.1 : Plane)) =
        Sym2.map (fun v : ↥S => (v.1 : Plane)) e.1 := by
      have h := congrArg (Sym2.map fun v : ↥S => (v.1 : Plane))
        e.1.out_eq
      rw [← Prod.eta e.1.out, Sym2.map_mk] at h
      exact h
    _ = Sym2.map (fun v : ↥S => (v.1 : Plane)) d.edge := rfl
    _ = s((d.fst.1 : Plane), (d.snd.1 : Plane)) := by
      rw [SimpleGraph.Dart.edge, Sym2.map_mk]

lemma dartPath_injective
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (d : T.graph.Dart) :
    Function.Injective (dartPath S F hsupport hsimple T d) := by
  unfold dartPath
  apply Submission.DrawingPaths.injective_reorient
  exact restrictedEdgePath_injective S F hsupport hsimple _

lemma range_dartPath
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (d : T.graph.Dart) :
    Set.range (dartPath S F hsupport hsimple T d) =
      arcCarrier
        (chosenArc P
          ⟨(dartOriginalEdge S F hsupport T d).1,
            hsimple (dartOriginalEdge S F hsupport T d).2⟩).1 := by
  unfold dartPath
  rw [Submission.DrawingPaths.range_reorient,
    range_restrictedEdgePath]
  rfl

lemma dartOriginal_endpoint_iff
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (d : T.graph.Dart) (x : Plane) :
    (x = (dartOriginalEdge S F hsupport T d).1.out.1.1 ∨
        x = (dartOriginalEdge S F hsupport T d).1.out.2.1) ↔
      (x = d.fst.1 ∨ x = d.snd.1) := by
  have hedge :
      s(((dartOriginalEdge S F hsupport T d).1.out.1 : ↥P),
          ((dartOriginalEdge S F hsupport T d).1.out.2 : ↥P)) =
        Sym2.map (fun v : ↥S => v.1) d.edge := by
    rw [Sym2.mk, (dartOriginalEdge S F hsupport T d).1.out_eq]
    change
      (dartOriginalEdge S F hsupport T d).1 =
        Sym2.map (fun v : ↥S => v.1)
          (dartRestrictedEdge S F hsupport T d).1
    calc
      (dartOriginalEdge S F hsupport T d).1 =
          Sym2.map (fun v : ↥S => v.1)
            (Submission.PlanarSparsity.restrictEdge S
              (dartOriginalEdge S F hsupport T d).1
              (hsupport (dartOriginalEdge S F hsupport T d).1
                (dartOriginalEdge S F hsupport T d).2)) :=
        (Submission.PlanarSparsity.map_restrictEdge S
          (dartOriginalEdge S F hsupport T d).1
          (hsupport (dartOriginalEdge S F hsupport T d).1
            (dartOriginalEdge S F hsupport T d).2)).symm
      _ = Sym2.map (fun v : ↥S => v.1)
          (dartRestrictedEdge S F hsupport T d).1 := by
        change
          Sym2.map (fun v : ↥S => v.1)
              (Submission.PlanarSparsity.restrictEdge S
                (originalEdge S F hsupport
                  (dartRestrictedEdge S F hsupport T d)).1
                (hsupport
                  (originalEdge S F hsupport
                    (dartRestrictedEdge S F hsupport T d)).1
                  (originalEdge S F hsupport
                    (dartRestrictedEdge S F hsupport T d)).2)) =
            Sym2.map (fun v : ↥S => v.1)
              (dartRestrictedEdge S F hsupport T d).1
        rw [restrict_originalEdge]
  have hedgePlane :
      s(((dartOriginalEdge S F hsupport T d).1.out.1 : Plane),
          ((dartOriginalEdge S F hsupport T d).1.out.2 : Plane)) =
        s((d.fst.1 : Plane), (d.snd.1 : Plane)) := by
    have h := congrArg
      (Sym2.map fun v : ↥P => (v : Plane)) hedge
    simpa only [Sym2.map_mk, Sym2.map_map, Function.comp_apply,
      SimpleGraph.Dart.edge] using h
  rw [Sym2.eq_iff] at hedgePlane
  rcases hedgePlane with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp [h₁, h₂]
  · simp [h₁, h₂, or_comm]

lemma dartOriginalEdge_ne_of_edge_ne
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    {d e : T.graph.Dart} (hde : d.edge ≠ e.edge) :
    dartOriginalEdge S F hsupport T d ≠
      dartOriginalEdge S F hsupport T e := by
  intro h
  apply hde
  have hr :
      dartRestrictedEdge S F hsupport T d =
        dartRestrictedEdge S F hsupport T e := by
    exact Equiv.injective
      (Submission.PlanarSparsity.restrictEdgeEquiv S F hsupport).symm h
  exact congrArg Subtype.val hr

/-- Distinct drawn forest edges can meet only at a common graph endpoint. -/
lemma common_mem_dartPath_ranges
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    {d e : T.graph.Dart} (hde : d.edge ≠ e.edge)
    {x : Plane} (hxd : x ∈ Set.range
      (dartPath S F hsupport hsimple T d))
    (hxe : x ∈ Set.range (dartPath S F hsupport hsimple T e)) :
    (x = d.fst.1 ∨ x = d.snd.1) ∧
      (x = e.fst.1 ∨ x = e.snd.1) := by
  let d₀ := dartOriginalEdge S F hsupport T d
  let e₀ := dartOriginalEdge S F hsupport T e
  have hd₀e₀ : d₀ ≠ e₀ :=
    dartOriginalEdge_ne_of_edge_ne S F hsupport T hde
  have hdisj :
      Disjoint
        (arcInterior (chosenArc P ⟨d₀.1, hsimple d₀.2⟩).1)
        (arcInterior (chosenArc P ⟨e₀.1, hsimple e₀.2⟩).1) := by
    simpa [chosenArcInterior, hsimple d₀.2, hsimple e₀.2] using
      hembedded d₀.1 d₀.2 e₀.1 e₀.2
        (Subtype.coe_ne_coe.2 hd₀e₀)
  have hcommon :=
    Submission.ArcPaths.common_mem_arcCarriers_eq_endpoints
      P
      (chosenArc P ⟨d₀.1, hsimple d₀.2⟩).1
      (chosenArc P ⟨e₀.1, hsimple e₀.2⟩).1
      (chosenArc P ⟨d₀.1, hsimple d₀.2⟩).2
      (chosenArc P ⟨e₀.1, hsimple e₀.2⟩).2
      hdisj
      (by simpa [d₀, range_dartPath] using hxd)
      (by simpa [e₀, range_dartPath] using hxe)
  constructor
  · apply (dartOriginal_endpoint_iff S F hsupport T d x).1
    apply
      (Submission.DrawingPaths.chosenArc_endpoint_iff_out
        P ⟨d₀.1, hsimple d₀.2⟩ x).1
    exact hcommon.1
  · apply (dartOriginal_endpoint_iff S F hsupport T e x).1
    apply
      (Submission.DrawingPaths.chosenArc_endpoint_iff_out
        P ⟨e₀.1, hsimple e₀.2⟩ x).1
    exact hcommon.2

/-- A graph-theoretic simple path in the forest is carried to a simple
geometric path. -/
lemma nonemptyForestWalkPath_injective
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    {u v w : ↥S} (h : T.graph.Adj u v) (p : T.graph.Walk v w)
    (hp : (SimpleGraph.Walk.cons h p).IsPath) :
    Function.Injective
      (Submission.DrawingPaths.nonemptyWalkPath
        (fun z : ↥S => (z.1 : Plane))
        (dartPath S F hsupport hsimple T) h p) := by
  induction p generalizing u with
  | nil =>
      exact dartPath_injective S F hsupport hsimple T ⟨(u, _), h⟩
  | @cons v w z h' p ih =>
      rw [Submission.DrawingPaths.nonemptyWalkPath_cons]
      apply Submission.DrawingPaths.injective_path_trans
      · exact dartPath_injective S F hsupport hsimple T ⟨(u, v), h⟩
      · exact ih h' (SimpleGraph.Walk.IsPath.of_cons hp)
      · intro x hx
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at hx ⊢
        have hxTail :
            x ∈ ⋃ d ∈ (SimpleGraph.Walk.cons h' p).darts,
              Set.range (dartPath S F hsupport hsimple T d) := by
          rw [← Submission.DrawingPaths.range_nonemptyWalkPath
            (fun z : ↥S => (z.1 : Plane))
            (dartPath S F hsupport hsimple T) h' p]
          exact hx.2
        obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hxTail
        obtain ⟨hdmem, hxd⟩ := Set.mem_iUnion.1 hd
        have hfirstNotMem :
            s(u, v) ∉ (SimpleGraph.Walk.cons h' p).edges := by
          exact (List.nodup_cons.1 hp.isTrail.edges_nodup).1
        have hde : (⟨(u, v), h⟩ : T.graph.Dart).edge ≠ d.edge := by
          intro hedge
          apply hfirstNotMem
          exact List.mem_map.2 ⟨d, hdmem, hedge.symm⟩
        have hcommon :=
          common_mem_dartPath_ranges S F hsupport hsimple hembedded T
            hde hx.1 hxd
        have huNot :
            u ∉ (SimpleGraph.Walk.cons h' p).support :=
          (SimpleGraph.Walk.cons_isPath_iff h
            (SimpleGraph.Walk.cons h' p)).1 hp |>.2
        rcases hcommon.1 with hxu | hxv
        · exfalso
          apply huNot
          rcases hcommon.2 with hxdfst | hxdsnd
          · have hud : u = d.fst := by
              apply Subtype.ext
              apply Subtype.ext
              simpa using hxu.symm.trans hxdfst
            rw [hud]
            exact
              SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts
                (SimpleGraph.Walk.cons h' p) hdmem
          · have hud : u = d.snd := by
              apply Subtype.ext
              apply Subtype.ext
              simpa using hxu.symm.trans hxdsnd
            rw [hud]
            exact
              SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts
                (SimpleGraph.Walk.cons h' p) hdmem
        · exact hxv

/-- Every non-tree edge and the unique forest path between its endpoints
form two simple paths whose closed carriers meet only at those endpoints. -/
lemma exists_fundamental_paths
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hdiag : ∀ e ∈
      Submission.PlanarSparsity.restrictedEdges S F hsupport,
        ¬e.IsDiag)
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    ∃ p : Path (e.1.out.1.1 : Plane) (e.1.out.2.1 : Plane),
      Function.Injective p ∧
      Set.range p ∩
          Set.range (restrictedEdgePath S F hsupport hsimple
            ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩) ⊆
        {(e.1.out.1.1 : Plane), (e.1.out.2.1 : Plane)} ∧
      Set.range p ⊆
        ⋃ d : T.graph.Dart,
          Set.range (dartPath S F hsupport hsimple T d) := by
  let ee :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
    ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
  have hreach : T.graph.Reachable e.1.out.1 e.1.out.2 :=
    Submission.ForestContour.forest_reachable_out T ee.2
      (hdiag e.1 ee.2)
  obtain ⟨w, hwPath⟩ := hreach.exists_isPath
  have hout : e.1.out.1 ≠ e.1.out.2 := by
    intro h
    apply hdiag e.1 ee.2
    rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
    exact h
  obtain ⟨v, h, q, rfl⟩ := w.exists_eq_cons_of_ne hout
  let p :=
    Submission.DrawingPaths.nonemptyWalkPath
      (fun z : ↥S => (z.1 : Plane))
      (dartPath S F hsupport hsimple T) h q
  refine ⟨p,
    nonemptyForestWalkPath_injective S F hsupport hsimple hembedded
      T h q hwPath, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    have hxForest :
        x ∈ ⋃ d ∈ (SimpleGraph.Walk.cons h q).darts,
          Set.range (dartPath S F hsupport hsimple T d) := by
      rw [← Submission.DrawingPaths.range_nonemptyWalkPath
        (fun z : ↥S => (z.1 : Plane))
        (dartPath S F hsupport hsimple T) h q]
      exact hx.1
    obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hxForest
    obtain ⟨hdmem, hxd⟩ := Set.mem_iUnion.1 hd
    have hne :
        ee ≠ dartRestrictedEdge S F hsupport T d := by
      intro hed
      have hedge : e.1 = d.edge := congrArg Subtype.val hed
      exact (Finset.mem_sdiff.1 e.2).2 <| by
        rw [hedge]
        exact SimpleGraph.mem_edgeFinset.2 d.edge_mem
    have hcommon :=
      common_mem_restrictedEdgePath_ranges S F hsupport
        hsimple hembedded hne hx.2 (by
          rw [range_restrictedEdgePath]
          rw [range_dartPath] at hxd
          simpa only [dartOriginalEdge] using hxd)
    exact hcommon.1
  · intro x hx
    have hxForest :
        x ∈ ⋃ d ∈ (SimpleGraph.Walk.cons h q).darts,
          Set.range (dartPath S F hsupport hsimple T d) := by
      rw [← Submission.DrawingPaths.range_nonemptyWalkPath
        (fun z : ↥S => (z.1 : Plane))
        (dartPath S F hsupport hsimple T) h q]
      exact hx
    obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hxForest
    obtain ⟨_hdmem, hxd⟩ := Set.mem_iUnion.1 hd
    exact Set.mem_iUnion.2 ⟨d, hxd⟩

/-- The fundamental cycle of a non-tree edge is a Jordan curve. -/
lemma exists_fundamental_jordan
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hdiag : ∀ e ∈
      Submission.PlanarSparsity.restrictedEdges S F hsupport,
        ¬e.IsDiag)
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
      Continuous r ∧ Function.Injective r ∧
      Set.range r ⊆
        (⋃ d : T.graph.Dart,
          Set.range (dartPath S F hsupport hsimple T d)) ∪
        Set.range (restrictedEdgePath S F hsupport hsimple
          ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩) := by
  obtain ⟨p, hp, hinter, hpForest⟩ :=
    exists_fundamental_paths S F hsupport hsimple hembedded T hdiag e
  let ee :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
    ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
  let q := restrictedEdgePath S F hsupport hsimple ee
  let r : Metric.sphere (0 : Plane) 1 → Plane :=
    Submission.JordanLoops.twoPathLoop p q ∘
      Submission.Transport.sphereEquiv
  refine ⟨r, ?_, ?_, ?_⟩
  · exact
      (Submission.JordanLoops.continuous_twoPathLoop p q).comp
        Submission.Transport.sphereEquiv.continuous
  · exact
      (Submission.JordanLoops.twoPathLoop_injective p q hp
          (restrictedEdgePath_injective S F hsupport hsimple ee) <| by
            simpa [q] using hinter).comp
        Submission.Transport.sphereEquiv.injective
  · rintro _ ⟨z, rfl⟩
    have hz :
        Submission.JordanLoops.twoPathLoop p q
            (Submission.Transport.sphereEquiv z) ∈
          Set.range (Submission.JordanLoops.twoPathLoop p q) :=
      ⟨Submission.Transport.sphereEquiv z, rfl⟩
    rcases Submission.JordanLoops.range_twoPathLoop_subset p q hz with
      hzForest | hzEdge
    · exact Or.inl (hpForest hzForest)
    · exact Or.inr (by
        simpa only [r, Function.comp_apply, q, ee] using hzEdge)

/-- The same fundamental Jordan construction with its two path carriers
retained explicitly and with an exact range identity. -/
lemma exists_fundamental_jordan_paths
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hdiag : ∀ e ∈
      Submission.PlanarSparsity.restrictedEdges S F hsupport,
        ¬e.IsDiag)
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let q :=
      restrictedEdgePath S F hsupport hsimple
        ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
    ∃ p : Path (e.1.out.1.1 : Plane) (e.1.out.2.1 : Plane),
      Function.Injective p ∧
      Set.range p ∩ Set.range q ⊆
        {(e.1.out.1.1 : Plane), (e.1.out.2.1 : Plane)} ∧
      Set.range p ⊆
        (⋃ d : T.graph.Dart,
          Set.range (dartPath S F hsupport hsimple T d)) ∧
      ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
        Continuous r ∧ Function.Injective r ∧
        Set.range r = Set.range p ∪ Set.range q := by
  dsimp only
  let ee :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
    ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
  let q := restrictedEdgePath S F hsupport hsimple ee
  obtain ⟨p, hp, hinter, hpForest⟩ :=
    exists_fundamental_paths
      S F hsupport hsimple hembedded T hdiag e
  let r : Metric.sphere (0 : Plane) 1 → Plane :=
    Submission.JordanLoops.twoPathLoop p q ∘
      Submission.Transport.sphereEquiv
  refine ⟨p, hp, ?_, hpForest, r, ?_, ?_, ?_⟩
  · simpa [q, ee] using hinter
  · exact
      (Submission.JordanLoops.continuous_twoPathLoop p q).comp
        Submission.Transport.sphereEquiv.continuous
  · exact
      (Submission.JordanLoops.twoPathLoop_injective p q hp
          (restrictedEdgePath_injective S F hsupport hsimple ee) <| by
            simpa [q] using hinter).comp
        Submission.Transport.sphereEquiv.injective
  · calc
      Set.range r =
          Set.range (Submission.JordanLoops.twoPathLoop p q) := by
        apply Set.Subset.antisymm
        · rintro _ ⟨z, rfl⟩
          exact
            ⟨Submission.Transport.sphereEquiv z, rfl⟩
        · rintro _ ⟨z, rfl⟩
          obtain ⟨w, hw⟩ :=
            Submission.Transport.sphereEquiv.surjective z
          exact ⟨w, by simp only [r, Function.comp_apply, hw]⟩
      _ = Set.range p ∪ Set.range q :=
        Submission.JordanLoops.range_twoPathLoop p q

/-- For two different non-tree edges, the open carrier of the second edge
misses a fundamental Jordan curve built from the first edge and the
spanning forest. -/
lemma exists_fundamental_jordan_disjoint_open_edge
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hdiag : ∀ e ∈
      Submission.PlanarSparsity.restrictedEdges S F hsupport,
        ¬e.IsDiag)
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f) :
    ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
      Continuous r ∧ Function.Injective r ∧
      Disjoint
        (restrictedEdgePath S F hsupport hsimple
            ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩ ''
          {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1})
        (Set.range r) := by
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
  obtain ⟨r, hr, hinj, hrange⟩ :=
    exists_fundamental_jordan
      S F hsupport hsimple hembedded T hdiag e
  refine ⟨r, hr, hinj, ?_⟩
  rw [Set.disjoint_left]
  intro x hxf hxr
  rcases hrange hxr with hxForest | hxee
  · obtain ⟨d, hxd⟩ := Set.mem_iUnion.1 hxForest
    have hfd :
        ff ≠ dartRestrictedEdge S F hsupport T d := by
      intro h
      have hedge : f.1 = d.edge := congrArg Subtype.val h
      exact (Finset.mem_sdiff.1 f.2).2 <| by
        rw [hedge]
        exact SimpleGraph.mem_edgeFinset.2 d.edge_mem
    exact
      Set.disjoint_left.1
        (disjoint_open_restrictedEdgePath_range
          S F hsupport hsimple hembedded hfd)
        (by simpa [ff] using hxf) (by
          rw [range_restrictedEdgePath]
          rw [range_dartPath] at hxd
          simpa only [dartOriginalEdge] using hxd)
  · exact
      Set.disjoint_left.1
        (disjoint_open_restrictedEdgePath_range
          S F hsupport hsimple hembedded hffee)
        (by simpa [ff] using hxf) (by simpa [ee] using hxee)

/-- The two middle-third endpoint samples of one non-tree edge lie on the
same complementary side of a fundamental Jordan curve of every other
non-tree edge. -/
lemma exists_fundamental_jordan_same_side_middleThird
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hdiag : ∀ e ∈
      Submission.PlanarSparsity.restrictedEdges S F hsupport,
        ¬e.IsDiag)
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f) :
    let pf :=
      restrictedEdgePath S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
      Continuous r ∧ Function.Injective r ∧
      (pf Submission.DrawingPaths.oneThird ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        pf Submission.DrawingPaths.twoThirds ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  dsimp only
  let pf :=
    restrictedEdgePath S F hsupport hsimple
      ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  obtain ⟨r, hr, hinj, hdisj⟩ :=
    exists_fundamental_jordan_disjoint_open_edge
      S F hsupport hsimple hembedded T hdiag e f hef
  have hmiddle :
      Disjoint (Set.range (Submission.DrawingPaths.middleThird pf))
        (Set.range r) :=
    hdisj.mono
      (Submission.DrawingPaths.range_middleThird_subset_open pf)
      (fun _ h => h)
  refine ⟨r, hr, hinj, ?_⟩
  exact
    Submission.JordanLoops.path_endpoints_same_boundedSide_of_disjoint
      r hr (Submission.DrawingPaths.middleThird pf) hmiddle

/-- Every two strict-interior samples of a second non-tree edge lie on the
same complementary side of a fundamental Jordan curve of the first edge. -/
lemma exists_fundamental_jordan_same_side_interior
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hdiag : ∀ e ∈
      Submission.PlanarSparsity.restrictedEdges S F hsupport,
        ¬e.IsDiag)
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f) :
    let pf :=
      restrictedEdgePath S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
      Continuous r ∧ Function.Injective r ∧
      ∀ s t : unitInterval,
        (s : ℝ) ∈ Set.Ioo 0 1 →
        (t : ℝ) ∈ Set.Ioo 0 1 →
        (pf s ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
          pf t ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  dsimp only
  let pf :=
    restrictedEdgePath S F hsupport hsimple
      ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  obtain ⟨r, hr, hinj, hdisj⟩ :=
    exists_fundamental_jordan_disjoint_open_edge
      S F hsupport hsimple hembedded T hdiag e f hef
  refine ⟨r, hr, hinj, ?_⟩
  intro s t hs ht
  apply
    Submission.JordanLoops.path_endpoints_same_boundedSide_of_disjoint
      r hr (pf.subpath s t)
  rw [Set.disjoint_left]
  intro x hx hxr
  rw [Path.range_subpath] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  apply Set.disjoint_left.1 hdisj
  · refine ⟨u, ?_, rfl⟩
    rcases (Set.mem_uIcc.1 hu) with hu | hu
    · have hsu : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      have hut : (u : ℝ) ≤ (t : ℝ) := by exact_mod_cast hu.2
      exact ⟨hs.1.trans_le hsu, hut.trans_lt ht.2⟩
    · have htu : (t : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      have hus : (u : ℝ) ≤ (s : ℝ) := by exact_mod_cast hu.2
      exact ⟨ht.1.trans_le htu, hus.trans_lt hs.2⟩
  · exact hxr

/-- Equivalently, the two middle-third samples of the second edge lie in
the same connected component of the complement of the first fundamental
Jordan curve. -/
lemma exists_fundamental_jordan_same_component_middleThird
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (hdiag : ∀ e ∈
      Submission.PlanarSparsity.restrictedEdges S F hsupport,
        ¬e.IsDiag)
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f) :
    let pf :=
      restrictedEdgePath S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
      Continuous r ∧ Function.Injective r ∧
      connectedComponentIn (Set.range r)ᶜ
          (pf Submission.DrawingPaths.oneThird) =
        connectedComponentIn (Set.range r)ᶜ
          (pf Submission.DrawingPaths.twoThirds) := by
  dsimp only
  let pf :=
    restrictedEdgePath S F hsupport hsimple
      ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  obtain ⟨r, hr, hinj, hdisj⟩ :=
    exists_fundamental_jordan_disjoint_open_edge
      S F hsupport hsimple hembedded T hdiag e f hef
  have hfirstImage :
      pf Submission.DrawingPaths.oneThird ∈
        pf '' {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1} := by
    refine ⟨Submission.DrawingPaths.oneThird, ?_, rfl⟩
    change (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1
    norm_num
  have hsecondImage :
      pf Submission.DrawingPaths.twoThirds ∈
        pf '' {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1} := by
    refine ⟨Submission.DrawingPaths.twoThirds, ?_, rfl⟩
    change (0 : ℝ) < 2 / 3 ∧ (2 / 3 : ℝ) < 1
    norm_num
  have hfirstOff :
      pf Submission.DrawingPaths.oneThird ∈ (Set.range r)ᶜ := by
    exact fun hfirstRange =>
      Set.disjoint_left.1 hdisj hfirstImage hfirstRange
  have hsecondOff :
      pf Submission.DrawingPaths.twoThirds ∈ (Set.range r)ᶜ := by
    exact fun hsecondRange =>
      Set.disjoint_left.1 hdisj hsecondImage hsecondRange
  have hmiddle :
      Disjoint (Set.range (Submission.DrawingPaths.middleThird pf))
        (Set.range r) :=
    hdisj.mono
      (Submission.DrawingPaths.range_middleThird_subset_open pf)
      (fun _ h => h)
  have hsame :=
    Submission.JordanLoops.path_endpoints_same_boundedSide_of_disjoint
      r hr (Submission.DrawingPaths.middleThird pf) hmiddle
  refine ⟨r, hr, hinj, ?_⟩
  exact
    (Submission.JordanFrontier.connectedComponentIn_eq_iff_boundedSide
        r hr hinj hfirstOff hsecondOff).2 hsame

end Submission.RestrictedDrawing
