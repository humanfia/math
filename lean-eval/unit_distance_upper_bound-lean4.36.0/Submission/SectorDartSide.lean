import Submission.SectorBoundaryTransport
import Submission.SectorForestEdgeSides

namespace Submission.SectorDartSide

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
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

/-- The midpoint of the strict sweep interval of a forest dart's
underlying circular arc. -/
noncomputable def dartMidSweep (d : T.graph.Dart) : ℝ :=
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d)
  (k.sweepCoord a.1.2.1 + k.sweepCoord a.1.2.2) / 2

/-- The Jordan-side label of the contour gap immediately before an
outgoing forest dart.  At a left endpoint that gap is below the graph;
at a right endpoint it is above the graph. -/
noncomputable def DartGapSide
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) : Prop :=
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  if Submission.SectorRotation.IsLeft
      S F hsupport hsimple ed d.fst then
    Submission.SectorLocalSides.EventuallyLowerBounded
      k (k.circleGraph a.1.1) r
        (dartMidSweep S F hsupport hsimple k T d)
  else
    Submission.SectorLocalSides.EventuallyUpperBounded
      k (k.circleGraph a.1.1) r
        (dartMidSweep S F hsupport hsimple k T d)

/-- The side attached to a contour corner.  Because the split boundary is
encoded as `boundaryStep * swap`, a corner is read at its predecessor in
the unsplit forest boundary. -/
noncomputable def ShiftedGapSide
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (R : Submission.ForestRotation.RotationSystem T.graph)
    (d : T.graph.Dart) : Prop :=
  DartGapSide S F hsupport hsimple k T e
    (R.boundaryStep.symm d)

include hsector in
private lemma midpoint_mem
    (d : T.graph.Dart) :
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d)
    dartMidSweep S F hsupport hsimple k T d ∈
      Set.Ioo
        (k.sweepCoord a.1.2.1)
        (k.sweepCoord a.1.2.2) := by
  dsimp only [dartMidSweep]
  have hlt :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d)
  constructor <;> linarith

include hsector in
/-- The graph point at the dart midpoint is a strict-interior point of
the corresponding oriented dart path. -/
private lemma exists_dartPath_eq_midpoint
    (d : T.graph.Dart) :
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple ed
    let u := dartMidSweep S F hsupport hsimple k T d
    let x₀ := k.pointOfCoords u (k.circleGraph a.1.1 u)
    ∃ t : unitInterval,
      (t : ℝ) ∈ Set.Ioo 0 1 ∧
      Submission.RestrictedDrawing.dartPath
        S F hsupport hsimple T d t = x₀ := by
  dsimp only
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let L := k.sweepCoord a.1.2.1
  let R := k.sweepCoord a.1.2.2
  let u := dartMidSweep S F hsupport hsimple k T d
  have hu : u ∈ Set.Ioo L R := by
    simpa [u, L, R, a, ed] using
      midpoint_mem S F hsupport hsimple k hsector T d
  let uIoo : Set.Ioo L R := ⟨u, hu⟩
  let uIcc : Set.Icc L R := ⟨u, hu.1.le, hu.2.le⟩
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ed
  let y :=
    Submission.SectorSweep.sweepGraph
      P a.1 a.2 k haSector.1 haSector.2 uIcc
  let x₀ : Plane :=
    k.pointOfCoords u (k.circleGraph a.1.1 u)
  have hySweep : k.sweepCoord y = u := by
    simp [y, uIcc, L, R]
  have hyCross :
      k.crossCoord y = k.circleGraph a.1.1 u := by
    simpa [y, uIcc, L, R] using
      Submission.SectorSweep.crossCoord_sweepGraph_eq_circleGraph
        P a.1 a.2 k haSector.1 haSector.2 uIcc
  have hyEq : y = x₀ := by
    apply k.sweepCoord_crossCoord_injective
    apply Prod.ext
    · simpa [x₀] using hySweep
    · simpa [x₀] using hyCross
  have hx₀Interior : x₀ ∈ arcInterior a.1 := by
    rw [← hyEq]
    simpa [y, uIoo, uIcc, L, R] using
      Submission.SectorSweep.sweepGraph_mem_arcInterior
        P a.1 a.2 k haSector.1 haSector.2 uIoo
  have hx₀Carrier : x₀ ∈ arcCarrier a.1 :=
    ⟨hx₀Interior.1, hx₀Interior.2.1.le,
      hx₀Interior.2.2.le⟩
  have hx₀Range :
      x₀ ∈
        Set.range
          (Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T d) := by
    rw [
      Submission.FundamentalWalk.range_dartPath_eq_restrictedEdgePath
        S F hsupport hsimple T d,
      Submission.RestrictedDrawing.range_restrictedEdgePath]
    simpa [a, ed, Submission.SectorRotation.edgeWitness] using
      hx₀Carrier
  obtain ⟨t, ht⟩ := hx₀Range
  have hx₀NotP : x₀ ∉ P :=
    (Set.disjoint_left.1
      (arcInterior_disjoint_points P a.2)) hx₀Interior
  have htZero : (t : ℝ) ≠ 0 := by
    intro htZero
    have htZero' : t = 0 := Subtype.ext htZero
    apply hx₀NotP
    rw [← ht, htZero']
    simp
  have htOne : (t : ℝ) ≠ 1 := by
    intro htOne
    have htOne' : t = 1 := Subtype.ext htOne
    apply hx₀NotP
    rw [← ht, htOne']
    simp
  refine ⟨t, ?_, ht⟩
  constructor
  · exact lt_of_le_of_ne t.2.1 htZero.symm
  · exact lt_of_le_of_ne t.2.2 htOne

/-- Off the Jordan curve, the eventual upper label is exactly the side
label of the zero-displacement graph point. -/
private lemma eventuallyUpperBounded_iff_graphPoint
    (g : ℝ → ℝ)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (u : ℝ)
    (hxOff :
      k.pointOfCoords u (g u) ∉ Set.range r) :
    Submission.SectorLocalSides.EventuallyUpperBounded k g r u ↔
      k.pointOfCoords u (g u) ∈
        Submission.JordanSignedDistance.boundedSide (Set.range r) := by
  let φ : ℝ → ℝ := fun δ =>
    Submission.JordanSignedDistance.signedDistance r
      (k.pointOfCoords u (g u + δ))
  have hpoint : Continuous (fun δ : ℝ =>
      k.pointOfCoords u (g u + δ)) := by
    simpa [Function.comp_def] using
      k.continuous_pointOfCoords.comp
        (continuous_const.prodMk (continuous_const.add continuous_id))
  have hφ : Continuous φ := by
    exact
      (Submission.JordanSignedDistance.continuous_signedDistance r hcont).comp
        hpoint
  constructor
  · rintro ⟨ε, hε, hupper⟩
    by_contra hxSide
    have hposZero : 0 < φ 0 := by
      apply
        (Submission.JordanSignedDistance.signedDistance_pos_iff
          r hcont _).2
      simpa [φ] using And.intro hxSide hxOff
    have hopen : IsOpen (φ ⁻¹' Set.Ioi 0) :=
      isOpen_Ioi.preimage hφ
    obtain ⟨η, hη, hηBall⟩ :=
      Metric.isOpen_iff.1 hopen 0 hposZero
    let δ := min ε η / 2
    have hmin : 0 < min ε η := lt_min hε hη
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    have hδε : δ < ε := by
      have hle := min_le_left ε η
      dsimp [δ]
      linarith
    have hδη : δ < η := by
      have hle := min_le_right ε η
      dsimp [δ]
      linarith
    have hsideδ := hupper δ hδ hδε
    have hnegδ : φ δ < 0 := by
      apply
        (Submission.JordanSignedDistance.signedDistance_neg_iff
          r hcont _).2
      simpa [φ] using hsideδ
    have hδBall : δ ∈ Metric.ball (0 : ℝ) η := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, by linarith⟩
    have hposδ : 0 < φ δ := hηBall hδBall
    linarith
  · intro hxSide
    have hnegZero : φ 0 < 0 := by
      apply
        (Submission.JordanSignedDistance.signedDistance_neg_iff
          r hcont _).2
      simpa [φ] using hxSide
    have hopen : IsOpen (φ ⁻¹' Set.Iio 0) :=
      isOpen_Iio.preimage hφ
    obtain ⟨ε, hε, hεBall⟩ :=
      Metric.isOpen_iff.1 hopen 0 hnegZero
    refine ⟨ε, hε, ?_⟩
    intro δ hδ hδε
    apply
      (Submission.JordanSignedDistance.signedDistance_neg_iff
        r hcont _).1
    have hδBall : δ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, by linarith⟩
    simpa [φ] using hεBall hδBall

/-- The analogous zero-displacement characterization for the eventual
lower label. -/
private lemma eventuallyLowerBounded_iff_graphPoint
    (g : ℝ → ℝ)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (u : ℝ)
    (hxOff :
      k.pointOfCoords u (g u) ∉ Set.range r) :
    Submission.SectorLocalSides.EventuallyLowerBounded k g r u ↔
      k.pointOfCoords u (g u) ∈
        Submission.JordanSignedDistance.boundedSide (Set.range r) := by
  let φ : ℝ → ℝ := fun δ =>
    Submission.JordanSignedDistance.signedDistance r
      (k.pointOfCoords u (g u - δ))
  have hpoint : Continuous (fun δ : ℝ =>
      k.pointOfCoords u (g u - δ)) := by
    simpa [Function.comp_def] using
      k.continuous_pointOfCoords.comp
        (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hφ : Continuous φ := by
    exact
      (Submission.JordanSignedDistance.continuous_signedDistance r hcont).comp
        hpoint
  constructor
  · rintro ⟨ε, hε, hlower⟩
    by_contra hxSide
    have hposZero : 0 < φ 0 := by
      apply
        (Submission.JordanSignedDistance.signedDistance_pos_iff
          r hcont _).2
      simpa [φ] using And.intro hxSide hxOff
    have hopen : IsOpen (φ ⁻¹' Set.Ioi 0) :=
      isOpen_Ioi.preimage hφ
    obtain ⟨η, hη, hηBall⟩ :=
      Metric.isOpen_iff.1 hopen 0 hposZero
    let δ := min ε η / 2
    have hmin : 0 < min ε η := lt_min hε hη
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    have hδε : δ < ε := by
      have hle := min_le_left ε η
      dsimp [δ]
      linarith
    have hδη : δ < η := by
      have hle := min_le_right ε η
      dsimp [δ]
      linarith
    have hsideδ := hlower δ hδ hδε
    have hnegδ : φ δ < 0 := by
      apply
        (Submission.JordanSignedDistance.signedDistance_neg_iff
          r hcont _).2
      simpa [φ] using hsideδ
    have hδBall : δ ∈ Metric.ball (0 : ℝ) η := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, by linarith⟩
    have hposδ : 0 < φ δ := hηBall hδBall
    linarith
  · intro hxSide
    have hnegZero : φ 0 < 0 := by
      apply
        (Submission.JordanSignedDistance.signedDistance_neg_iff
          r hcont _).2
      simpa [φ] using hxSide
    have hopen : IsOpen (φ ⁻¹' Set.Iio 0) :=
      isOpen_Iio.preimage hφ
    obtain ⟨ε, hε, hεBall⟩ :=
      Metric.isOpen_iff.1 hopen 0 hnegZero
    refine ⟨ε, hε, ?_⟩
    intro δ hδ hδε
    apply
      (Submission.JordanSignedDistance.signedDistance_neg_iff
        r hcont _).1
    have hδBall : δ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, by linarith⟩
    simpa [φ] using hεBall hδBall

include hsector in
/-- At the sweep midpoint of a hanging edge, its path label and its
graph-point label agree. -/
private lemma offCycleDartSide_iff_midpoint
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple ed
    let u := dartMidSweep S F hsupport hsimple k T d
    Submission.SectorBoundaryTransport.OffCycleDartSide
        S F hsupport hsimple T e d ↔
      k.pointOfCoords u (k.circleGraph a.1.1 u) ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) := by
  dsimp only
  obtain ⟨t, htOpen, ht⟩ :=
    exists_dartPath_eq_midpoint
      S F hsupport hsimple k hsector T d
  rw [← ht]
  exact
    Submission.SectorBoundaryTransport.offCycleDartSide_iff_at
      S F hsupport hsimple T hembedded e d hd t htOpen

include hsector in
/-- On a hanging edge, the contour-gap label reduces to the component
label of the edge itself, independently of the edge orientation. -/
lemma dartGapSide_iff_offCycleDartSide
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    DartGapSide S F hsupport hsimple k T e d ↔
      Submission.SectorBoundaryTransport.OffCycleDartSide
        S F hsupport hsimple T e d := by
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let u := dartMidSweep S F hsupport hsimple k T d
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let x₀ : Plane :=
    k.pointOfCoords u (k.circleGraph a.1.1 u)
  obtain ⟨t, htOpen, ht⟩ :=
    exists_dartPath_eq_midpoint
      S F hsupport hsimple k hsector T d
  have hx₀Off : x₀ ∈ (Set.range r)ᶜ := by
    have ht' :
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T d t = x₀ := by
      simpa [x₀, u, a, ed] using ht
    rw [← ht']
    exact
      Submission.FundamentalWalk.dartPath_open_not_mem_jordanCurve_of_edge_not_mem
          S F hsupport hsimple T hembedded e d hd t htOpen
  have hupper :
      Submission.SectorLocalSides.EventuallyUpperBounded
          k (k.circleGraph a.1.1) r u ↔
        x₀ ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range r) := by
    simpa [x₀] using
      eventuallyUpperBounded_iff_graphPoint
          k (k.circleGraph a.1.1) r
          (Submission.FundamentalWalk.jordanCurve_continuous
            S F hsupport hsimple T e) u hx₀Off
  have hlower :
      Submission.SectorLocalSides.EventuallyLowerBounded
          k (k.circleGraph a.1.1) r u ↔
        x₀ ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range r) := by
    simpa [x₀] using
      eventuallyLowerBounded_iff_graphPoint
          k (k.circleGraph a.1.1) r
          (Submission.FundamentalWalk.jordanCurve_continuous
            S F hsupport hsimple T e) u hx₀Off
  have hmid :
      Submission.SectorBoundaryTransport.OffCycleDartSide
          S F hsupport hsimple T e d ↔
        x₀ ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range r) := by
    simpa [ed, a, u, r, x₀] using
      offCycleDartSide_iff_midpoint
        S F hsupport hsimple k hsector T hembedded e d hd
  unfold DartGapSide
  dsimp only
  split_ifs
  · exact hlower.trans hmid.symm
  · exact hupper.trans hmid.symm

/-- The two orientations of one forest edge have opposite selected
left-endpoint status. -/
lemma isLeft_symm_iff_not
    (d : T.graph.Dart) :
    Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d.symm) d.symm.fst ↔
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) d.fst := by
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hedge :
      Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d.symm = ed := by
    apply Subtype.ext
    simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, - SimpleGraph.Dart.sym2Mk_fst_snd]
    exact Or.inr rfl
  rw [hedge]
  change
    Submission.SectorRotation.IsLeft
        S F hsupport hsimple ed d.snd ↔
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple ed d.fst
  have hfstMem : d.fst ∈ ed.1.toFinset := by
    simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hsndMem : d.snd ∈ ed.1.toFinset := by
    simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hfst :=
    Submission.SectorRotation.edgeWitness_endpoint
      S F hsupport hsimple ed d.fst hfstMem
  have hsnd :=
    Submission.SectorRotation.edgeWitness_endpoint
      S F hsupport hsimple ed d.snd hsndMem
  have hne : (d.fst.1 : Plane) ≠ (d.snd.1 : Plane) := by
    intro h
    apply d.fst_ne_snd
    apply Subtype.ext
    apply Subtype.ext
    exact h
  constructor
  · intro hsndLeft hfstLeft
    exact hne (hfstLeft.trans hsndLeft.symm)
  · intro hfstNotLeft
    rcases hsnd with hsndLeft | hsndRight
    · exact hsndLeft
    · exfalso
      apply hne
      exact (hfst.resolve_left hfstNotLeft).trans hsndRight.symm

include hsector in
/-- On an edge belonging to the fundamental walk, reversing the dart
changes the selected gap from one side of the Jordan curve to the other. -/
lemma dartGapSide_symm_iff_not_of_mem_walk
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).darts) :
    DartGapSide S F hsupport hsimple k T e d ↔
      ¬DartGapSide S F hsupport hsimple k T e d.symm := by
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let u := dartMidSweep S F hsupport hsimple k T d
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  have hu : u ∈
      Set.Ioo
        (k.sweepCoord a.1.2.1)
        (k.sweepCoord a.1.2.2) := by
    simpa [u, a, ed] using
      midpoint_mem S F hsupport hsimple k hsector T d
  have hdEdge :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    change
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).darts.map
            SimpleGraph.Dart.edge
    exact List.mem_map.2 ⟨d, hd, rfl⟩
  obtain ⟨r', x₀, leftBound, rightBound, width,
      hr, hcont, hinj, _hBounds, hwidth,
      hx₀Full, _hx₀Range, hx₀Band, hlocal⟩ :=
    Submission.SectorForestEdgeSides.exists_local_graph_model_at
      S F hsupport hsimple k hsector hembedded T
        e d hdEdge u hu
  have hr' : r' = r := by
    simpa [r] using hr
  subst r'
  have hcomp :
      Submission.SectorLocalSides.EventuallyUpperBounded
          k (k.circleGraph a.1.1) r u ↔
        ¬Submission.SectorLocalSides.EventuallyLowerBounded
          k (k.circleGraph a.1.1) r u := by
    apply
      Submission.SectorLocalSides.eventuallyUpperBounded_iff_not_eventuallyLowerBounded
          k (k.continuous_circleGraph a.1.1) r
            (by simpa [r] using hcont)
            (by simpa [r] using hinj)
            hwidth
    · simpa [a, ed, r] using hlocal
    · simpa [hx₀Full] using hx₀Band.1
  have hedge :
      Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d.symm = ed := by
    apply Subtype.ext
    simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, - SimpleGraph.Dart.sym2Mk_fst_snd]
    exact Or.inr rfl
  have hmid :
      dartMidSweep S F hsupport hsimple k T d.symm = u := by
    unfold dartMidSweep
    rw [hedge]
    rfl
  have hleftIff :=
    isLeft_symm_iff_not
      S F hsupport hsimple T d
  by_cases hleft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple ed d.fst
  · have hsymm :
        ¬Submission.SectorRotation.IsLeft
          S F hsupport hsimple
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T d.symm) d.symm.fst := by
      intro hs
      exact (hleftIff.1 hs) hleft
    simp only [DartGapSide]
    rw [if_pos hleft, if_neg hsymm]
    simp only [hedge, hmid, ed, u]
    tauto
  · have hsymm :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T d.symm) d.symm.fst :=
      hleftIff.2 hleft
    simp only [DartGapSide]
    rw [if_neg hleft, if_pos hsymm]
    simp only [hedge, hmid, ed, u]
    exact hcomp

include hsector in
/-- The reversal law depends only on membership of the underlying edge
in the fundamental walk, not on which orientation occurs in the walk's
dart list. -/
lemma dartGapSide_symm_iff_not_of_edge_mem_walk
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    DartGapSide S F hsupport hsimple k T e d ↔
      ¬DartGapSide S F hsupport hsimple k T e d.symm := by
  change
    d.edge ∈
      (Submission.FundamentalWalk.forestWalk
        S F hsupport hsimple T e).darts.map
          SimpleGraph.Dart.edge at hd
  obtain ⟨f, hf, hfd⟩ := List.mem_map.1 hd
  rcases (SimpleGraph.dart_edge_eq_iff f d).1 hfd with h | h
  · subst f
    exact
      dartGapSide_symm_iff_not_of_mem_walk
        S F hsupport hsimple k hsector T hembedded e d hf
  · subst f
    have hrev :=
      dartGapSide_symm_iff_not_of_mem_walk
        S F hsupport hsimple k hsector T hembedded e d.symm hf
    simpa using (show
      (DartGapSide S F hsupport hsimple k T e d.symm ↔
          ¬DartGapSide S F hsupport hsimple k T e d) →
        (DartGapSide S F hsupport hsimple k T e d ↔
          ¬DartGapSide S F hsupport hsimple k T e d.symm) by
      tauto) hrev

include hsector in
/-- Reversing a forest dart outside the fundamental walk preserves its
gap label. -/
lemma dartGapSide_symm_iff_of_edge_not_mem_walk
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    DartGapSide S F hsupport hsimple k T e d ↔
      DartGapSide S F hsupport hsimple k T e d.symm := by
  have hdsymm :
      d.symm.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    simpa using hd
  exact
    (dartGapSide_iff_offCycleDartSide
      S F hsupport hsimple k hsector T hembedded e d hd).trans
      ((Submission.SectorBoundaryTransport.offCycleDartSide_iff_symm
          S F hsupport hsimple T hembedded e d hd).trans
        (dartGapSide_iff_offCycleDartSide
          S F hsupport hsimple k hsector T hembedded
            e d.symm hdsymm).symm)

include hsector in
/-- Away from the fundamental walk, the geometric gap label is preserved
by an ordinary forest-boundary step. -/
lemma dartGapSide_iff_boundaryStep_of_vertex_not_mem_support
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (R : Submission.ForestRotation.RotationSystem T.graph)
    (d : T.graph.Dart)
    (hv :
      d.snd ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hnext :
      (R.boundaryStep d).edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    DartGapSide S F hsupport hsimple k T e d ↔
      DartGapSide S F hsupport hsimple k T e
        (R.boundaryStep d) := by
  exact
    (dartGapSide_iff_offCycleDartSide
      S F hsupport hsimple k hsector T hembedded e d hd).trans
      ((Submission.SectorBoundaryTransport.offCycleDartSide_iff_boundaryStep
          S F hsupport hsimple T hembedded e R d
            hv hd hnext).trans
        (dartGapSide_iff_offCycleDartSide
          S F hsupport hsimple k hsector T hembedded
            e (R.boundaryStep d) hnext).symm)

include hsector in
/-- At a vertex outside the fundamental walk, shifting a contour corner
to its predecessor does not change its geometric side. -/
lemma shiftedGapSide_iff_dartGapSide_of_vertex_not_mem_support
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (R : Submission.ForestRotation.RotationSystem T.graph)
    (d : T.graph.Dart)
    (hv :
      d.fst ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
    ShiftedGapSide S F hsupport hsimple k T e R d ↔
      DartGapSide S F hsupport hsimple k T e d := by
  let p := R.boundaryStep.symm d
  have hpStep : R.boundaryStep p = d := by
    exact R.boundaryStep.apply_symm_apply d
  have hpSnd : p.snd = d.fst := by
    have hfst := R.boundaryStep_fst p
    rw [hpStep] at hfst
    exact hfst.symm
  have hdOff :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    intro hdEdge
    apply hv
    apply
      (Submission.FundamentalWalk.forestWalk
        S F hsupport hsimple T e).mem_support_of_mem_edges
        hdEdge
    simp [SimpleGraph.Dart.edge, Sym2.mem_iff, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hpOff :
      p.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    intro hpEdge
    apply hv
    apply
      (Submission.FundamentalWalk.forestWalk
        S F hsupport hsimple T e).mem_support_of_mem_edges
        hpEdge
    rw [← hpSnd]
    simp [SimpleGraph.Dart.edge, Sym2.mem_iff, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hpSymmOff :
      p.symm.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    simpa using hpOff
  have hpToSymm :
      Submission.SectorBoundaryTransport.OffCycleDartSide
          S F hsupport hsimple T e p ↔
        Submission.SectorBoundaryTransport.OffCycleDartSide
          S F hsupport hsimple T e p.symm :=
    Submission.SectorBoundaryTransport.offCycleDartSide_iff_symm
      S F hsupport hsimple T hembedded e p hpOff
  have hsymmToD :
      Submission.SectorBoundaryTransport.OffCycleDartSide
          S F hsupport hsimple T e p.symm ↔
        Submission.SectorBoundaryTransport.OffCycleDartSide
          S F hsupport hsimple T e d := by
    apply
      Submission.SectorBoundaryTransport.offCycleDartSide_iff_of_common_vertex
          S F hsupport hsimple T hembedded e d.fst
            hv p.symm d
    · simpa using hpSnd
    · rfl
    · exact hpSymmOff
    · exact hdOff
  exact
    (dartGapSide_iff_offCycleDartSide
      S F hsupport hsimple k hsector T hembedded e p hpOff).trans
      (hpToSymm.trans
        (hsymmToD.trans
          (dartGapSide_iff_offCycleDartSide
            S F hsupport hsimple k hsector T hembedded
              e d hdOff).symm))

/-- The represented edge of a dart based outside a walk's support cannot
belong to that walk. -/
lemma dart_edge_not_mem_walk_of_fst_not_mem_support
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hv :
      d.fst ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
    d.edge ∉
      (Submission.FundamentalWalk.forestWalk
        S F hsupport hsimple T e).edges := by
  intro hdEdge
  apply hv
  apply
    (Submission.FundamentalWalk.forestWalk
      S F hsupport hsimple T e).mem_support_of_mem_edges
      hdEdge
  simp [SimpleGraph.Dart.edge, Sym2.mem_iff, - SimpleGraph.Dart.sym2Mk_fst_snd]

include hsector in
/-- At a corner based away from the fundamental walk, its shifted gap
label can be read at any strict-interior point of the selected dart. -/
private lemma shiftedGapSide_iff_dartPath_at_of_fst_not_mem_support
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (R : Submission.ForestRotation.RotationSystem T.graph)
    (d : T.graph.Dart)
    (hv :
      d.fst ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (t : unitInterval) (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    ShiftedGapSide S F hsupport hsimple k T e R d ↔
      Submission.RestrictedDrawing.dartPath
          S F hsupport hsimple T d t ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) := by
  have hdOff :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges :=
    dart_edge_not_mem_walk_of_fst_not_mem_support
      S F hsupport hsimple T e d hv
  have hshift :
      ShiftedGapSide S F hsupport hsimple k T e R d ↔
        DartGapSide S F hsupport hsimple k T e d :=
    shiftedGapSide_iff_dartGapSide_of_vertex_not_mem_support
      S F hsupport hsimple k hsector T hembedded e R d hv
  have hat :
      Submission.SectorBoundaryTransport.OffCycleDartSide
          S F hsupport hsimple T e d ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T d t ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) :=
    Submission.SectorBoundaryTransport.offCycleDartSide_iff_at
      S F hsupport hsimple T hembedded e d hdOff t ht
  exact
    hshift.trans
      ((dartGapSide_iff_offCycleDartSide
        S F hsupport hsimple k hsector T hembedded
          e d hdOff).trans hat)

/-- The first contour corner of another non-tree edge is matched to its
one-third open-arc sample whenever that endpoint is off the fundamental
walk. -/
lemma shiftedGapSide_firstCorner_match_of_endpoint_not_mem_support
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hfirst :
      f.1.out.1 ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (R : Submission.ForestRotation.RotationSystem T.graph) :
    let first :=
      Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T f
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    ShiftedGapSide S F hsupport hsimple k T e R first ↔
      pf Submission.DrawingPaths.oneThird ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) := by
  dsimp only
  let first :=
    Submission.SectorCorners.firstCorner
      S F hsupport hsimple k hsector T f
  let pf :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  obtain ⟨t, ht, hmatch⟩ :=
    Submission.BranchSides.exists_first_corner_sample_matching_of_endpoint_not_mem_support
        S F hsupport hsimple T k hsector hembedded
          e f hef hfirst
  have hfirstBase :
      first.fst ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support := by
    simpa [first] using hfirst
  have hcorner :=
    shiftedGapSide_iff_dartPath_at_of_fst_not_mem_support
      S F hsupport hsimple k hsector T hembedded
        e R first hfirstBase t ht
  exact
    hcorner.trans
      (by simpa [first, pf] using hmatch.symm)

/-- The target-end analogue of the preceding one-corner matching lemma. -/
lemma shiftedGapSide_secondCorner_match_of_endpoint_not_mem_support
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hsecond :
      f.1.out.2 ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (R : Submission.ForestRotation.RotationSystem T.graph) :
    let second :=
      Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T f
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    ShiftedGapSide S F hsupport hsimple k T e R second ↔
      pf Submission.DrawingPaths.twoThirds ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) := by
  dsimp only
  let second :=
    Submission.SectorCorners.secondCorner
      S F hsupport hsimple k hsector T f
  let pf :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  obtain ⟨t, ht, hmatch⟩ :=
    Submission.BranchSides.exists_second_corner_sample_matching_of_endpoint_not_mem_support
        S F hsupport hsimple T k hsector hembedded
          e f hef hsecond
  have hsecondBase :
      second.fst ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support := by
    simpa [second] using hsecond
  have hcorner :=
    shiftedGapSide_iff_dartPath_at_of_fst_not_mem_support
      S F hsupport hsimple k hsector T hembedded
        e R second hsecondBase t ht
  exact
    hcorner.trans
      (by simpa [second, pf] using hmatch.symm)

/-- If both endpoints of another non-tree edge lie outside the selected
fundamental walk, the shifted labels at its two contour corners are read
by the two fixed open-arc samples. -/
lemma shiftedGapSide_corners_match_of_endpoints_not_mem_support
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hfirst :
      f.1.out.1 ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hsecond :
      f.1.out.2 ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (R : Submission.ForestRotation.RotationSystem T.graph) :
    let first :=
      Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T f
    let second :=
      Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T f
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    (ShiftedGapSide S F hsupport hsimple k T e R first ↔
        pf Submission.DrawingPaths.oneThird ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) ∧
      (ShiftedGapSide S F hsupport hsimple k T e R second ↔
        pf Submission.DrawingPaths.twoThirds ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  dsimp only
  let first :=
    Submission.SectorCorners.firstCorner
      S F hsupport hsimple k hsector T f
  let second :=
    Submission.SectorCorners.secondCorner
      S F hsupport hsimple k hsector T f
  let pf :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  obtain ⟨tFirst, tSecond, htFirst, htSecond,
      hmatchFirst, hmatchSecond⟩ :=
    Submission.BranchSides.exists_corner_samples_matching_of_endpoints_not_mem_support
        S F hsupport hsimple T k hsector hembedded
          e f hef hfirst hsecond
  have hfirstBase : first.fst ∉
      (Submission.FundamentalWalk.forestWalk
        S F hsupport hsimple T e).support := by
    simpa [first] using hfirst
  have hsecondBase : second.fst ∉
      (Submission.FundamentalWalk.forestWalk
        S F hsupport hsimple T e).support := by
    simpa [second] using hsecond
  have hfirstOff :
      first.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges :=
    dart_edge_not_mem_walk_of_fst_not_mem_support
      S F hsupport hsimple T e first hfirstBase
  have hsecondOff :
      second.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges :=
    dart_edge_not_mem_walk_of_fst_not_mem_support
      S F hsupport hsimple T e second hsecondBase
  have hfirstShift :
      ShiftedGapSide S F hsupport hsimple k T e R first ↔
        DartGapSide S F hsupport hsimple k T e first :=
    shiftedGapSide_iff_dartGapSide_of_vertex_not_mem_support
      S F hsupport hsimple k hsector T hembedded
        e R first hfirstBase
  have hsecondShift :
      ShiftedGapSide S F hsupport hsimple k T e R second ↔
        DartGapSide S F hsupport hsimple k T e second :=
    shiftedGapSide_iff_dartGapSide_of_vertex_not_mem_support
      S F hsupport hsimple k hsector T hembedded
        e R second hsecondBase
  have hfirstAt :
      Submission.SectorBoundaryTransport.OffCycleDartSide
          S F hsupport hsimple T e first ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T first tFirst ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) :=
    Submission.SectorBoundaryTransport.offCycleDartSide_iff_at
      S F hsupport hsimple T hembedded
        e first hfirstOff tFirst htFirst
  have hsecondAt :
      Submission.SectorBoundaryTransport.OffCycleDartSide
          S F hsupport hsimple T e second ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T second tSecond ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) :=
    Submission.SectorBoundaryTransport.offCycleDartSide_iff_at
      S F hsupport hsimple T hembedded
        e second hsecondOff tSecond htSecond
  refine ⟨?_, ?_⟩
  · exact
      hfirstShift.trans
        ((dartGapSide_iff_offCycleDartSide
          S F hsupport hsimple k hsector T hembedded
            e first hfirstOff).trans
          (hfirstAt.trans (by simpa [first, pf] using hmatchFirst.symm)))
  · exact
      hsecondShift.trans
        ((dartGapSide_iff_offCycleDartSide
          S F hsupport hsimple k hsector T hembedded
            e second hsecondOff).trans
          (hsecondAt.trans
            (by simpa [second, pf] using hmatchSecond.symm)))

end Submission.SectorDartSide
