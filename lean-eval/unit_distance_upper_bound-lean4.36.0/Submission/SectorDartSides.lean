import Submission.BranchSides
import Submission.SectorEdgePropagation
import Submission.SectorForestEdgeSides

namespace Submission.SectorDartSides

open scoped Classical Finset
open Submission.CircleArcs

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : Submission.SectorGeometry.SectorIndex)
  (hsector :
    F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
  (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
    Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

/-- A pair of transverse samples on the two sides of one restricted edge
belonging to the selected fundamental Jordan cycle. -/
structure EdgeSideSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (ed : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) where
  upper : Plane
  lower : Plane
  chartLeft : ℝ
  chartRight : ℝ
  chartWidth : ℝ
  chartWidth_pos : 0 < chartWidth
  upper_sweep_mem :
    k.sweepCoord upper ∈
      Set.Ioo
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple ed).1.2.1)
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple ed).1.2.2)
  lower_sweep_mem :
    k.sweepCoord lower ∈
      Set.Ioo
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple ed).1.2.1)
        (k.sweepCoord
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple ed).1.2.2)
  upper_mem :
    upper ∈
      Submission.SectorLocalSides.graphBand
        k
        (k.circleGraph
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple ed).1.1)
        (Set.Ioo chartLeft chartRight)
        (Set.Ioo 0 chartWidth)
  lower_mem :
    lower ∈
      Submission.SectorLocalSides.graphBand
        k
        (k.circleGraph
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple ed).1.1)
        (Set.Ioo chartLeft chartRight)
        (Set.Ioo (-chartWidth) 0)
  local_model :
    ∀ x ∈
        Submission.SectorLocalSides.graphBand
          k
          (k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple ed).1.1)
          (Set.Ioo chartLeft chartRight)
          (Set.Ioo (-chartWidth) chartWidth),
      (x ∈
            Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e) ↔
        k.crossCoord x =
          k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple ed).1.1
            (k.sweepCoord x))
  upper_off :
    upper ∈
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))ᶜ
  lower_off :
    lower ∈
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))ᶜ
  upper_iff_lower_not :
    (upper ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
      lower ∉
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)))

/-- The edge-side data specialized to the restricted edge of a forest
dart. -/
abbrev WalkEdgeSideSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) :=
  EdgeSideSamples S F hsupport hsimple k T e
    (Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d)

include hsector hembedded in
/-- Every orientation of a walk edge has a transverse side-sample pair. -/
lemma walkEdgeSideSamples_nonempty
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    Nonempty
      (WalkEdgeSideSamples S F hsupport hsimple k T e d) := by
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let L := k.sweepCoord a.1.2.1
  let R := k.sweepCoord a.1.2.2
  have hLR : L < R := by
    simpa [L, R, a, ed] using
      Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
        S F hsupport hsimple k hsector ed
  let u₀ := (L + R) / 2
  have hu₀ :
      u₀ ∈ Set.Ioo
        (k.sweepCoord a.1.2.1) (k.sweepCoord a.1.2.2) := by
    change L < u₀ ∧ u₀ < R
    dsimp [u₀]
    constructor <;> linarith
  obtain ⟨r, x₀, l, u, b, hr, hcont, hinj, _hlu, hb,
      hx₀Coords, hx₀Range, hx₀Full, hlocal⟩ :=
    Submission.SectorForestEdgeSides.exists_local_graph_model_at
      S F hsupport hsimple k hsector hembedded T e d hd u₀
        (by simpa [ed, a] using hu₀)
  subst r
  let g : ℝ → ℝ := k.circleGraph a.1.1
  let xUpper : Plane :=
    k.pointOfCoords u₀ (g u₀ + b / 2)
  let xLower : Plane :=
    k.pointOfCoords u₀ (g u₀ - b / 2)
  have huChart : u₀ ∈ Set.Ioo l u := by
    have := hx₀Full.1
    simpa [hx₀Coords] using this
  have hxUpper :
      xUpper ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l u) (Set.Ioo 0 b) := by
    constructor
    · simpa [xUpper] using huChart
    · simp only [xUpper, g, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hxLower :
      xLower ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l u) (Set.Ioo (-b) 0) := by
    constructor
    · simpa [xLower] using huChart
    · simp only [xLower, g, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hlocal' :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          k.crossCoord x = g (k.sweepCoord x)) := by
    simpa [g, a, ed] using hlocal
  have hxUpperOff :
      xUpper ∈
        (Set.range
          (Submission.FundamentalWalk.jordanCurve
            S F hsupport hsimple T e))ᶜ :=
    Submission.SectorLocalSides.upperBand_subset_compl
      k g
      (Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e)
      hlocal' hb hxUpper
  have hxLowerOff :
      xLower ∈
        (Set.range
          (Submission.FundamentalWalk.jordanCurve
            S F hsupport hsimple T e))ᶜ :=
    Submission.SectorLocalSides.lowerBand_subset_compl
      k g
      (Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e)
      hlocal' hb hxLower
  have hopposite :
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e))) := by
    exact
      Submission.SectorLocalSides.boundedSide_upper_iff_lower_not_of_mem_range
          k (k.continuous_circleGraph a.1.1)
          (Submission.FundamentalWalk.jordanCurve
            S F hsupport hsimple T e)
          hcont hinj hb hlocal' hx₀Range
          (by simpa [g] using hx₀Full)
          hxUpper hxLower
  exact
    ⟨⟨xUpper, xLower, l, u, b, hb,
      by simpa [xUpper, L, R, a, ed] using hu₀,
      by simpa [xLower, L, R, a, ed] using hu₀,
      by simpa [g, a, ed] using hxUpper,
      by simpa [g, a, ed] using hxLower,
      by simpa [g, a, ed] using hlocal',
      hxUpperOff, hxLowerOff, hopposite⟩⟩

include hsector hembedded in
/-- A fixed side-sample pair, used only through its proved properties. -/
noncomputable def walkEdgeSideSamples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    WalkEdgeSideSamples S F hsupport hsimple k T e d :=
  Classical.choice
    (walkEdgeSideSamples_nonempty
      S F hsupport hsimple k hsector hembedded T e d hd)

/-- Retyping two darts over the same forest edge gives the same restricted
edge. -/
lemma dartRestrictedEdge_eq_of_edge_eq
    (d f : T.graph.Dart) (hdf : d.edge = f.edge) :
    Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d =
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T f := by
  apply Subtype.ext
  exact hdf

/-- The chosen upper samples for any two orientations of the same walk
edge lie on the same global side of the fundamental Jordan curve. -/
lemma upper_iff_upper_of_edge_eq
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d f : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hf :
      f.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdf : d.edge = f.edge) :
    ((walkEdgeSideSamples
          S F hsupport hsimple k hsector hembedded T e d hd).upper ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) ↔
      (walkEdgeSideSamples
          S F hsupport hsimple k hsector hembedded T e f hf).upper ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e))) := by
  let A :=
    walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e d hd
  let B :=
    walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e f hf
  have hedge :
      Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T f =
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d :=
    dartRestrictedEdge_eq_of_edge_eq
      S F hsupport T f d hdf.symm
  exact
    Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
        S F hsupport hsimple k hsector hembedded T e
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d)
        A.chartWidth_pos B.chartWidth_pos
        A.local_model
        (by simpa only [hedge] using B.local_model)
        A.upper_sweep_mem
        (by simpa only [hedge] using B.upper_sweep_mem)
        (Or.inl
          ⟨A.upper_mem,
            by simpa only [hedge] using B.upper_mem⟩)

/-- The analogous propagation statement for the lower transverse side. -/
lemma lower_iff_lower_of_edge_eq
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d f : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hf :
      f.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdf : d.edge = f.edge) :
    ((walkEdgeSideSamples
          S F hsupport hsimple k hsector hembedded T e d hd).lower ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) ↔
      (walkEdgeSideSamples
          S F hsupport hsimple k hsector hembedded T e f hf).lower ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e))) := by
  let A :=
    walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e d hd
  let B :=
    walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e f hf
  have hedge :
      Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T f =
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d :=
    dartRestrictedEdge_eq_of_edge_eq
      S F hsupport T f d hdf.symm
  exact
    Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
        S F hsupport hsimple k hsector hembedded T e
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d)
        A.chartWidth_pos B.chartWidth_pos
        A.local_model
        (by simpa only [hedge] using B.local_model)
        A.lower_sweep_mem
        (by simpa only [hedge] using B.lower_sweep_mem)
        (Or.inr
          ⟨A.lower_mem,
            by simpa only [hedge] using B.lower_mem⟩)

include hsector hembedded in
/-- A positive transverse sample in any other valid chart of the same walk
edge has the bounded-side label of the fixed positive sample. -/
lemma walkEdgeUpper_iff_upperBand
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (_hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (A : WalkEdgeSideSamples
      S F hsupport hsimple k T e d)
    {l u b : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k
            (k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (Submission.RestrictedDrawing.dartRestrictedEdge
                    S F hsupport T d)).1.1)
            (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          k.crossCoord x =
            k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (Submission.RestrictedDrawing.dartRestrictedEdge
                    S F hsupport T d)).1.1
              (k.sweepCoord x)))
    {x : Plane}
    (hxSweep :
      k.sweepCoord x ∈
        Set.Ioo
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.RestrictedDrawing.dartRestrictedEdge
                  S F hsupport T d)).1.2.1)
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.RestrictedDrawing.dartRestrictedEdge
                  S F hsupport T d)).1.2.2))
    (hx :
      x ∈
        Submission.SectorLocalSides.graphBand
          k
          (k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.RestrictedDrawing.dartRestrictedEdge
                  S F hsupport T d)).1.1)
          (Set.Ioo l u) (Set.Ioo 0 b)) :
    (A.upper ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
      x ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  exact
    Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
        S F hsupport hsimple k hsector hembedded T e
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d)
        A.chartWidth_pos hb A.local_model hlocal
        A.upper_sweep_mem hxSweep
        (Or.inl ⟨A.upper_mem, hx⟩)

include hsector hembedded in
/-- The negative-side analogue of `walkEdgeUpper_iff_upperBand`. -/
lemma walkEdgeLower_iff_lowerBand
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (_hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (A : WalkEdgeSideSamples
      S F hsupport hsimple k T e d)
    {l u b : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k
            (k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (Submission.RestrictedDrawing.dartRestrictedEdge
                    S F hsupport T d)).1.1)
            (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          k.crossCoord x =
            k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (Submission.RestrictedDrawing.dartRestrictedEdge
                    S F hsupport T d)).1.1
              (k.sweepCoord x)))
    {x : Plane}
    (hxSweep :
      k.sweepCoord x ∈
        Set.Ioo
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.RestrictedDrawing.dartRestrictedEdge
                  S F hsupport T d)).1.2.1)
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.RestrictedDrawing.dartRestrictedEdge
                  S F hsupport T d)).1.2.2))
    (hx :
      x ∈
        Submission.SectorLocalSides.graphBand
          k
          (k.circleGraph
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (Submission.RestrictedDrawing.dartRestrictedEdge
                  S F hsupport T d)).1.1)
          (Set.Ioo l u) (Set.Ioo (-b) 0)) :
    (A.lower ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
      x ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  exact
    Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
        S F hsupport hsimple k hsector hembedded T e
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d)
        A.chartWidth_pos hb A.local_model hlocal
        A.lower_sweep_mem hxSweep
        (Or.inr ⟨A.lower_mem, hx⟩)

/-- The two endpoints of a forest dart have opposite positive-sweep
orientations on their common restricted edge. -/
lemma isLeft_xor_dart (d : T.graph.Dart) :
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    (Submission.SectorRotation.IsLeft
          S F hsupport hsimple ed d.fst ∧
        ¬Submission.SectorRotation.IsLeft
          S F hsupport hsimple ed d.snd) ∨
      (¬Submission.SectorRotation.IsLeft
          S F hsupport hsimple ed d.fst ∧
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple ed d.snd) := by
  dsimp only
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hfstMem : d.fst ∈ ed.1.toFinset := by
    simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hsndMem : d.snd ∈ ed.1.toFinset := by
    simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hfst :=
    Submission.SectorRotation.edgeWitness_endpoint
      S F hsupport hsimple ed d.fst hfstMem
  have hsnd :=
    Submission.SectorRotation.edgeWitness_endpoint
      S F hsupport hsimple ed d.snd hsndMem
  have hlr :=
    Submission.SectorRotation.edgeWitness_left_ne_right
      S F hsupport hsimple ed
  rcases hfst with hfst | hfst <;>
    rcases hsnd with hsnd | hsnd
  · exfalso
    exact d.snd_ne_fst <|
      Subtype.ext (Subtype.ext (hsnd.trans hfst.symm))
  · exact Or.inl
      ⟨hfst, fun h => hlr (h.symm.trans hsnd)⟩
  · exact Or.inr
      ⟨(fun h => hlr (h.symm.trans hfst)), hsnd⟩
  · exfalso
    exact d.snd_ne_fst <|
      Subtype.ext (Subtype.ext (hsnd.trans hfst.symm))

lemma isLeft_snd_iff_not_fst (d : T.graph.Dart) :
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    (Submission.SectorRotation.IsLeft
          S F hsupport hsimple ed d.snd ↔
      ¬Submission.SectorRotation.IsLeft
          S F hsupport hsimple ed d.fst) := by
  dsimp only
  rcases isLeft_xor_dart S F hsupport hsimple T d with h | h
  · tauto
  · tauto

/-- The transverse sample immediately preceding an oriented germ of an
arbitrary cycle edge. -/
noncomputable def edgePrecedingSample
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (ed : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S)
    (A : EdgeSideSamples S F hsupport hsimple k T e ed) : Plane :=
  if Submission.SectorRotation.IsLeft
      S F hsupport hsimple ed v then A.upper else A.lower

/-- The transverse sample immediately following an oriented germ of an
arbitrary cycle edge. -/
noncomputable def edgeFollowingSample
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (ed : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S)
    (A : EdgeSideSamples S F hsupport hsimple k T e ed) : Plane :=
  if Submission.SectorRotation.IsLeft
      S F hsupport hsimple ed v then A.lower else A.upper

/-- The two oriented sides of any edge on the Jordan cycle have opposite
bounded-side labels. -/
lemma edgePreceding_iff_edgeFollowing_not
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (ed : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (v : ↥S)
    (A : EdgeSideSamples S F hsupport hsimple k T e ed) :
    (edgePrecedingSample S F hsupport hsimple k T e ed v A ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
      edgeFollowingSample S F hsupport hsimple k T e ed v A ∉
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  by_cases hleft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple ed v
  · simpa [edgePrecedingSample, edgeFollowingSample, hleft] using
      A.upper_iff_lower_not
  · simp only [edgePrecedingSample, edgeFollowingSample, hleft, if_false]
    have hopposite := A.upper_iff_lower_not
    tauto

include hsector hembedded in
/-- The sample in the tangent-order gap immediately preceding an oriented
walk dart.  At a left endpoint this is the upper graph side; at a right
endpoint it is the lower graph side. -/
noncomputable def precedingSample
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) : Plane :=
  if Submission.SectorRotation.IsLeft
      S F hsupport hsimple
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d) d.fst
  then
    (walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e d hd).upper
  else
    (walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e d hd).lower

include hsector hembedded in
/-- The transverse sample on the other local side of the oriented dart. -/
noncomputable def followingSample
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) : Plane :=
  if Submission.SectorRotation.IsLeft
      S F hsupport hsimple
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d) d.fst
  then
    (walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e d hd).lower
  else
    (walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e d hd).upper

/-- Crossing one walk edge carries the gap preceding a dart to the gap
following its reverse orientation. -/
lemma preceding_iff_following_symm
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    let hdSymm :
        d.symm.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges := by
      simpa using hd
    (precedingSample
          S F hsupport hsimple k hsector hembedded T e d hd ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) ↔
      followingSample
          S F hsupport hsimple k hsector hembedded T e d.symm
            hdSymm ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e))) := by
  dsimp only
  let hdSymm :
      d.symm.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    simpa using hd
  have hsymmFst : d.symm.fst = d.snd := rfl
  have hedge :
      Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d.symm =
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d := by
    apply Subtype.ext
    simp [Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, - SimpleGraph.Dart.sym2Mk_fst_snd]
    exact Or.inr rfl
  have hleftSymm :
      (Submission.SectorRotation.IsLeft
            S F hsupport hsimple
              (Submission.RestrictedDrawing.dartRestrictedEdge
                S F hsupport T d.symm) d.symm.fst ↔
        ¬Submission.SectorRotation.IsLeft
            S F hsupport hsimple
              (Submission.RestrictedDrawing.dartRestrictedEdge
                S F hsupport T d) d.fst) := by
    change
      (Submission.SectorRotation.IsLeft
            S F hsupport hsimple
              (Submission.RestrictedDrawing.dartRestrictedEdge
                S F hsupport T d.symm) d.snd ↔
        ¬Submission.SectorRotation.IsLeft
            S F hsupport hsimple
              (Submission.RestrictedDrawing.dartRestrictedEdge
                S F hsupport T d) d.fst)
    simpa only [hedge] using
      isLeft_snd_iff_not_fst
        S F hsupport hsimple T d
  by_cases hleft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) d.fst
  · have hnotLeftSymm :
        ¬Submission.SectorRotation.IsLeft
          S F hsupport hsimple
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T d.symm) d.symm.fst := by
      simpa [hleft] using hleftSymm
    have hnotLeftAtSnd :
        ¬Submission.SectorRotation.IsLeft
          S F hsupport hsimple
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T d.symm) d.snd := by
      exact hnotLeftSymm
    simpa [precedingSample, followingSample, hleft,
      hnotLeftAtSnd, hsymmFst, hdSymm] using
      upper_iff_upper_of_edge_eq
        S F hsupport hsimple k hsector hembedded T
          e d d.symm hd hdSymm
            (SimpleGraph.Dart.edge_symm d).symm
  · have hleftSymm' :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T d.symm) d.symm.fst := by
      exact hleftSymm.2 hleft
    have hleftAtSnd :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T d.symm) d.snd := by
      exact hleftSymm'
    simpa [precedingSample, followingSample, hleft,
      hleftAtSnd, hsymmFst, hdSymm] using
      lower_iff_lower_of_edge_eq
        S F hsupport hsimple k hsector hembedded T
          e d d.symm hd hdSymm
            (SimpleGraph.Dart.edge_symm d).symm

lemma precedingSample_off
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    precedingSample
        S F hsupport hsimple k hsector hembedded T e d hd ∈
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))ᶜ := by
  by_cases hleft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) d.fst
  · simpa [precedingSample, hleft] using
      (walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e d hd).upper_off
  · simpa [precedingSample, hleft] using
      (walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e d hd).lower_off

lemma followingSample_off
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    followingSample
        S F hsupport hsimple k hsector hembedded T e d hd ∈
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))ᶜ := by
  by_cases hleft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) d.fst
  · simpa [followingSample, hleft] using
      (walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e d hd).lower_off
  · simpa [followingSample, hleft] using
      (walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e d hd).upper_off

/-- The two gap samples selected from one walk dart have opposite bounded
side labels. -/
lemma preceding_iff_following_not
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    (precedingSample
          S F hsupport hsimple k hsector hembedded T e d hd ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) ↔
      followingSample
          S F hsupport hsimple k hsector hembedded T e d hd ∉
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e))) := by
  by_cases hleft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) d.fst
  · simpa [precedingSample, followingSample, hleft] using
      (walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e d hd).upper_iff_lower_not
  · have hopposite :=
      (walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e d hd).upper_iff_lower_not
    simp only [precedingSample, followingSample, hleft, if_false]
    tauto

/-- The midpoint parameter used for a hanging forest edge. -/
noncomputable def midpointParameter : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- A hanging edge itself lies in the complement of the fundamental curve,
so its midpoint represents both local gaps adjacent to that edge. -/
noncomputable def branchSample (d : T.graph.Dart) : Plane :=
  Submission.RestrictedDrawing.dartPath
    S F hsupport hsimple T d midpointParameter

include hembedded in
lemma branchSample_off
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    branchSample S F hsupport hsimple T d ∈
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))ᶜ := by
  exact
    Submission.FundamentalWalk.dartPath_open_not_mem_jordanCurve_of_edge_not_mem
        S F hsupport hsimple T hembedded e d hd midpointParameter
        (by norm_num [midpointParameter])

include hembedded in
/-- Every other strict-interior point of a hanging edge has the same side
label as its fixed branch sample. -/
lemma dartPath_iff_branchSample
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (t : unitInterval) (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    (Submission.RestrictedDrawing.dartPath
          S F hsupport hsimple T d t ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) ↔
      branchSample S F hsupport hsimple T d ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e))) := by
  exact
    Submission.FundamentalWalk.dartPath_interior_same_boundedSide_of_edge_not_mem
        S F hsupport hsimple T hembedded e d hd
          t midpointParameter ht
          (by norm_num [midpointParameter])

include hembedded in
/-- Reversing a hanging dart does not change the side represented by its
midpoint sample. -/
lemma branchSample_symm_iff
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    (branchSample S F hsupport hsimple T d.symm ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
      branchSample S F hsupport hsimple T d ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  have hedge :
      Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d.symm =
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d := by
    apply Subtype.ext
    simp [Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, - SimpleGraph.Dart.sym2Mk_fst_snd]
    exact Or.inr rfl
  have hmem :
      branchSample S F hsupport hsimple T d.symm ∈
        Set.range
          (Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T d) := by
    rw [Submission.FundamentalWalk.range_dartPath_eq_restrictedEdgePath
        S F hsupport hsimple T d]
    rw [← hedge]
    rw [← Submission.FundamentalWalk.range_dartPath_eq_restrictedEdgePath
        S F hsupport hsimple T d.symm]
    exact ⟨midpointParameter, rfl⟩
  obtain ⟨t, ht⟩ := hmem
  have hsampleNotP :
      branchSample S F hsupport hsimple T d.symm ∉ P := by
    exact
      Submission.FundamentalWalk.dartPath_open_avoids_points
        S F hsupport hsimple T d.symm midpointParameter
          (by norm_num [midpointParameter])
  have htZero : (t : ℝ) ≠ 0 := by
    intro hzero
    have htZero' : t = 0 := Subtype.ext hzero
    apply hsampleNotP
    rw [← ht, htZero']
    simp [d.fst.1.2]
  have htOne : (t : ℝ) ≠ 1 := by
    intro hone
    have htOne' : t = 1 := Subtype.ext hone
    apply hsampleNotP
    rw [← ht, htOne']
    simp [d.snd.1.2]
  have htOpen : (t : ℝ) ∈ Set.Ioo 0 1 := by
    exact
      ⟨lt_of_le_of_ne t.2.1 (Ne.symm htZero),
        lt_of_le_of_ne t.2.2 htOne⟩
  have hside :=
    Submission.FundamentalWalk.dartPath_interior_same_boundedSide_of_edge_not_mem
        S F hsupport hsimple T hembedded e d hd
          t midpointParameter htOpen
          (by norm_num [midpointParameter])
  simpa [branchSample, ht] using hside

include hsector hembedded in
/-- One complement point representing the tangent-order gap immediately
before any forest dart.  A walk dart uses its transverse preceding sample;
a hanging dart uses a point on the hanging edge itself. -/
noncomputable def cornerSample
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) : Plane :=
  if hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges
  then
    precedingSample
      S F hsupport hsimple k hsector hembedded T e d hd
  else
    branchSample S F hsupport hsimple T d

lemma cornerSample_off
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) :
    cornerSample
        S F hsupport hsimple k hsector hembedded T e d ∈
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))ᶜ := by
  by_cases hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges
  · simpa [cornerSample, hd] using
      precedingSample_off
        S F hsupport hsimple k hsector hembedded T e d hd
  · simpa [cornerSample, hd] using
      branchSample_off
        S F hsupport hsimple hembedded T e d hd

include hsector hembedded in
/-- The geometric Boolean label of a forest-contour corner. -/
def cornerSide
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) : Prop :=
  cornerSample
      S F hsupport hsimple k hsector hembedded T e d ∈
    Submission.JordanSignedDistance.boundedSide
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))

include hsector hembedded in
/-- The same local gap viewed after an outgoing dart rather than before the
next dart in the rotation. -/
noncomputable def followingCornerSample
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) : Plane :=
  if hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges
  then
    followingSample
      S F hsupport hsimple k hsector hembedded T e d hd
  else
    branchSample S F hsupport hsimple T d

lemma followingCornerSample_off
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) :
    followingCornerSample
        S F hsupport hsimple k hsector hembedded T e d ∈
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))ᶜ := by
  by_cases hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges
  · simpa [followingCornerSample, hd] using
      followingSample_off
        S F hsupport hsimple k hsector hembedded T e d hd
  · simpa [followingCornerSample, hd] using
      branchSample_off
        S F hsupport hsimple hembedded T e d hd

include hsector hembedded in
def followingCornerSide
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) : Prop :=
  followingCornerSample
      S F hsupport hsimple k hsector hembedded T e d ∈
    Submission.JordanSignedDistance.boundedSide
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))

/-- On a walk edge the preceding and following corner labels are opposite;
on a hanging edge both names denote the same complementary branch sample. -/
lemma cornerSide_iff_followingCornerSide_not_of_mem
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    cornerSide
        S F hsupport hsimple k hsector hembedded T e d ↔
      ¬followingCornerSide
        S F hsupport hsimple k hsector hembedded T e d := by
  simpa [cornerSide, cornerSample, followingCornerSide,
    followingCornerSample, hd] using
    preceding_iff_following_not
      S F hsupport hsimple k hsector hembedded T e d hd

lemma cornerSide_iff_followingCornerSide_of_not_mem
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    cornerSide
        S F hsupport hsimple k hsector hembedded T e d ↔
      followingCornerSide
        S F hsupport hsimple k hsector hembedded T e d := by
  simp [cornerSide, cornerSample, followingCornerSide,
    followingCornerSample, hd]

/-- Traversing an edge identifies its preceding corner with the following
corner of the reverse dart. -/
lemma cornerSide_iff_followingCornerSide_symm
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) :
    cornerSide
        S F hsupport hsimple k hsector hembedded T e d ↔
      followingCornerSide
        S F hsupport hsimple k hsector hembedded T e d.symm := by
  by_cases hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges
  · let hdSymm :
        d.symm.edge ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges := by
      simpa using hd
    simpa [cornerSide, cornerSample, followingCornerSide,
      followingCornerSample, hd, hdSymm] using
      preceding_iff_following_symm
        S F hsupport hsimple k hsector hembedded T e d hd
  · have hdSymm :
        d.symm.edge ∉
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).edges := by
      simpa using hd
    simpa [cornerSide, cornerSample, followingCornerSide,
      followingCornerSample, hd, hdSymm] using
      (branchSample_symm_iff
        S F hsupport hsimple hembedded T e d hd).symm

/- An edge emitted from a vertex outside the fundamental walk cannot be
one of the walk edges. -/
lemma edge_not_mem_of_fst_not_mem_support
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.fst ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
    d.edge ∉
      (Submission.FundamentalWalk.forestWalk
        S F hsupport hsimple T e).edges := by
  intro hedge
  apply hd
  apply
    (Submission.FundamentalWalk.forestWalk
      S F hsupport hsimple T e).mem_support_of_mem_edges hedge
  simp [SimpleGraph.Dart.edge, Sym2.mem_iff, - SimpleGraph.Dart.sym2Mk_fst_snd]

/-- The geometric corner label is transported through any forest vertex
outside the fundamental walk. -/
lemma cornerSide_boundaryStep_of_target_not_mem_support
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hv :
      d.snd ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    cornerSide
        S F hsupport hsimple k hsector hembedded T e d ↔
      cornerSide
        S F hsupport hsimple k hsector hembedded T e
          (R.boundaryStep d) := by
  dsimp only
  let R :=
    Submission.SectorRotation.rotationSystem
      S F hsupport hsimple k hsector T
  let next := R.boundaryStep d
  have hsymmFst : d.symm.fst = d.snd := rfl
  have hnextFst : next.fst = d.snd := by
    exact R.boundaryStep_fst d
  have hdNot :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    have hsymmNot :
        d.symm.fst ∉
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).support := by
      simpa [hsymmFst] using hv
    simpa using
      edge_not_mem_of_fst_not_mem_support
        S F hsupport hsimple T e d.symm hsymmNot
  have hnextNot :
      next.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    apply
      edge_not_mem_of_fst_not_mem_support
        S F hsupport hsimple T e next
    simpa [hnextFst] using hv
  obtain ⟨td, tn, htd, htn, hlocal⟩ :=
    Submission.BranchSides.exists_incident_dart_samples_same_side
      S F hsupport hsimple T hembedded e
        d.snd hv d.symm next hsymmFst hnextFst
  have hdSample :=
    dartPath_iff_branchSample
      S F hsupport hsimple hembedded T e d.symm
        (by simpa using hdNot) td htd
  have hnextSample :=
    dartPath_iff_branchSample
      S F hsupport hsimple hembedded T e next
        hnextNot tn htn
  have hthrough :
      (branchSample S F hsupport hsimple T d ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        branchSample S F hsupport hsimple T next ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e))) := by
    exact
      (branchSample_symm_iff
        S F hsupport hsimple hembedded T e d hdNot).symm.trans
        (hdSample.symm.trans (hlocal.trans hnextSample))
  have hnextNotExpanded :
      ((Submission.SectorRotation.rotationSystem
          S F hsupport hsimple k hsector T).rotation d.symm).edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    simpa [R, next] using hnextNot
  simpa [cornerSide, cornerSample, hdNot, hnextNotExpanded, R, next] using
    hthrough

end Submission.SectorDartSides
