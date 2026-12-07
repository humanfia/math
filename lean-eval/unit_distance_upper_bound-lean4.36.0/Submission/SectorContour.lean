import Submission.ContourSplit
import Submission.SectorCorners

namespace Submission.SectorContour

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : SectorIndex) (hsector : F ⊆
    Submission.SectorCombinatorics.sectorEdgesInP P k)
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

include hsimple

private lemma restricted_not_diag :
    ∀ e ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport,
      ¬e.IsDiag :=
  fun _e he =>
    Submission.PlanarSparsity.restrictedEdges_not_isDiag
      S F hsimple hsupport he

private def canonicalNonTreeEdge
    (e : Sym2 ↥S)
    (he :
      e ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        e ∉ T.graph.edgeFinset) :
    ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset) :=
  ⟨e, Finset.mem_sdiff.2 he⟩

omit hsimple in
private lemma canonicalNonTreeEdge_ne_of_ne
    (e f : Sym2 ↥S)
    (he :
      e ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        e ∉ T.graph.edgeFinset)
    (hf :
      f ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        f ∉ T.graph.edgeFinset)
    (hef : e ≠ f) :
    canonicalNonTreeEdge S F hsupport T e he ≠
      canonicalNonTreeEdge S F hsupport T f hf := by
  intro h
  exact hef (congrArg Subtype.val h)

include hsector

/-- The sector tangent order, restricted to the selected spanning forest. -/
noncomputable def rotationSystem :
    Submission.ForestRotation.RotationSystem T.graph :=
  Submission.SectorRotation.rotationSystem
    S F hsupport hsimple k hsector T

@[reducible] noncomputable def contourDartLinearOrder :
    LinearOrder T.graph.Dart :=
  Submission.ForestContour.orbitLinearOrder
    (rotationSystem S F hsupport hsimple k hsector T).boundaryStep

private noncomputable def firstCornerFromRaw
    (e : Sym2 ↥S)
    (he :
      e ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        e ∉ T.graph.edgeFinset) :
    T.graph.Dart :=
  Submission.SectorCorners.firstCorner
    S F hsupport hsimple k hsector T
      (canonicalNonTreeEdge S F hsupport T e he)

private noncomputable def secondCornerFromRaw
    (e : Sym2 ↥S)
    (he :
      e ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        e ∉ T.graph.edgeFinset) :
    T.graph.Dart :=
  Submission.SectorCorners.secondCorner
    S F hsupport hsimple k hsector T
      (canonicalNonTreeEdge S F hsupport T e he)

@[simp] private lemma firstCornerFromRaw_fst
    (e : Sym2 ↥S)
    (he :
      e ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        e ∉ T.graph.edgeFinset) :
    (firstCornerFromRaw
      S F hsupport hsimple k hsector T e he).fst = e.out.1 := by
  exact
    Submission.SectorCorners.firstCorner_fst
      S F hsupport hsimple k hsector T
        (canonicalNonTreeEdge S F hsupport T e he)

@[simp] private lemma secondCornerFromRaw_fst
    (e : Sym2 ↥S)
    (he :
      e ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        e ∉ T.graph.edgeFinset) :
    (secondCornerFromRaw
      S F hsupport hsimple k hsector T e he).fst = e.out.2 := by
  exact
    Submission.SectorCorners.secondCorner_fst
      S F hsupport hsimple k hsector T
        (canonicalNonTreeEdge S F hsupport T e he)

/-- The two contour corners selected for a non-tree edge are distinct. -/
lemma corners_ne
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T e ≠
      Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T e := by
  intro h
  have hfst := congrArg (fun d : T.graph.Dart => d.fst) h
  simp only [Submission.SectorCorners.firstCorner_fst,
    Submission.SectorCorners.secondCorner_fst] at hfst
  have he :=
    (Finset.mem_sdiff.1 e.2).1
  apply restricted_not_diag S F hsupport hsimple e.1 he
  rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
  exact hfst

/-- The chord joining the two contour gaps occupied by a non-tree edge. -/
noncomputable def cornerChord
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    @Submission.Noninterlacing.Chord T.graph.Dart
      (Submission.ForestContour.orbitLinearOrder
        (rotationSystem S F hsupport hsimple k hsector T).boundaryStep).toLT := by
  let R := rotationSystem S F hsupport hsimple k hsector T
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  exact
    Submission.ForestContour.chordOfPair
      (Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T e)
      (Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T e)
      (corners_ne S F hsupport hsimple k hsector T e)

/-- The two corners of a non-tree edge lie on one forest contour cycle. -/
lemma boundaryStep_sameCycle_corners
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let R := rotationSystem S F hsupport hsimple k hsector T
    R.boundaryStep.SameCycle
      (Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T e)
      (Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T e) := by
  dsimp only
  apply
    ((rotationSystem S F hsupport hsimple k hsector T
      ).sameCycle_boundaryStep_iff_reachable T.acyclic _ _).2
  simp only [Submission.SectorCorners.firstCorner_fst,
    Submission.SectorCorners.secondCorner_fst]
  exact
    Submission.ForestContour.forest_reachable_out T
      (Finset.mem_sdiff.1 e.2).1
      (restricted_not_diag S F hsupport hsimple e.1
        (Finset.mem_sdiff.1 e.2).1)

/-- Equivalently, the ordered endpoints of the associated chord lie on one
forest contour cycle. -/
lemma boundaryStep_sameCycle_cornerChord
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    let R := rotationSystem S F hsupport hsimple k hsector T
    R.boundaryStep.SameCycle
      (cornerChord S F hsupport hsimple k hsector T e).lo
      (cornerChord S F hsupport hsimple k hsector T e).hi := by
  let R := rotationSystem S F hsupport hsimple k hsector T
  let first :=
    Submission.SectorCorners.firstCorner
      S F hsupport hsimple k hsector T e
  let second :=
    Submission.SectorCorners.secondCorner
      S F hsupport hsimple k hsector T e
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  have hcycle : R.boundaryStep.SameCycle first second := by
    simpa [R, first, second] using
      boundaryStep_sameCycle_corners
        S F hsupport hsimple k hsector T e
  change
    R.boundaryStep.SameCycle
      (Submission.ForestContour.chordOfPair first second
        (corners_ne S F hsupport hsimple k hsector T e)).lo
      (Submission.ForestContour.chordOfPair first second
        (corners_ne S F hsupport hsimple k hsector T e)).hi
  by_cases h : first < second
  · simpa [Submission.ForestContour.chordOfPair, h] using hcycle
  · simpa [Submission.ForestContour.chordOfPair, h] using hcycle.symm

/-- The geometric vertices below the two contour corners are precisely the
endpoints of the represented non-tree edge. -/
lemma cornerChord_endpoints
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    (e.1 : Sym2 ↥S) =
      s((cornerChord S F hsupport hsimple k hsector T e).lo.fst,
        (cornerChord S F hsupport hsimple k hsector T e).hi.fst) := by
  let R := rotationSystem S F hsupport hsimple k hsector T
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  have hmap :=
    Submission.ForestContour.chordOfPair_map_endpoints
      (Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T e)
      (Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T e)
      (corners_ne S F hsupport hsimple k hsector T e)
      (fun d : T.graph.Dart => d.fst)
  rw [Submission.SectorCorners.firstCorner_fst,
    Submission.SectorCorners.secondCorner_fst] at hmap
  rw [← e.1.out_eq]
  exact hmap.symm

lemma cornerChord_lo_fst_mem
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    (cornerChord S F hsupport hsimple k hsector T e).lo.fst ∈
      (e.1 : Sym2 ↥S) := by
  rw [cornerChord_endpoints S F hsupport hsimple k hsector T e]
  simp [Sym2.mem_iff]

lemma cornerChord_hi_fst_mem
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    (cornerChord S F hsupport hsimple k hsector T e).hi.fst ∈
      (e.1 : Sym2 ↥S) := by
  rw [cornerChord_endpoints S F hsupport hsimple k hsector T e]
  simp [Sym2.mem_iff]

/-- Insert one non-tree chord into the forest boundary permutation. -/
noncomputable def splitBoundary
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    Equiv.Perm T.graph.Dart := by
  let R := rotationSystem S F hsupport hsimple k hsector T
  letI : DecidableEq T.graph.Dart := Classical.decEq _
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  let q := cornerChord S F hsupport hsimple k hsector T e
  exact R.boundaryStep * Equiv.swap q.lo q.hi

/-- Inserting a non-tree chord splits its two contour corners into
different boundary cycles. -/
lemma not_sameCycle_splitBoundary_self
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    ¬(splitBoundary S F hsupport hsimple k hsector T e).SameCycle
      (cornerChord S F hsupport hsimple k hsector T e).lo
      (cornerChord S F hsupport hsimple k hsector T e).hi := by
  let R := rotationSystem S F hsupport hsimple k hsector T
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  simpa only [splitBoundary] using
    (Submission.ContourSplit.not_sameCycle_mul_swap_left_right
      R.boundaryStep
      (boundaryStep_sameCycle_cornerChord
        S F hsupport hsimple k hsector T e)
      (cornerChord S F hsupport hsimple k hsector T e).lo_lt_hi)

/-- Alternating contour chords have their second pair of endpoints in
different cycles after the first chord splits the forest boundary. -/
lemma not_sameCycle_splitBoundary_of_crosses
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    Submission.Noninterlacing.Crosses
        (cornerChord S F hsupport hsimple k hsector T e)
        (cornerChord S F hsupport hsimple k hsector T f) →
    ¬(splitBoundary S F hsupport hsimple k hsector T e).SameCycle
      (cornerChord S F hsupport hsimple k hsector T f).lo
      (cornerChord S F hsupport hsimple k hsector T f).hi := by
  intro hcross
  let R := rotationSystem S F hsupport hsimple k hsector T
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  simpa only [splitBoundary] using
    (Submission.ContourSplit.not_sameCycle_mul_swap_of_crosses
      R.boundaryStep
      (cornerChord S F hsupport hsimple k hsector T e)
      (cornerChord S F hsupport hsimple k hsector T f)
      (boundaryStep_sameCycle_cornerChord
        S F hsupport hsimple k hsector T e)
      hcross)

/-- A chord in a different forest component remains in one cycle after the
first chord splits its own component. -/
lemma sameCycle_splitBoundary_of_different_contours
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    (let R := rotationSystem S F hsupport hsimple k hsector T
     ¬R.boundaryStep.SameCycle
        (cornerChord S F hsupport hsimple k hsector T e).lo
        (cornerChord S F hsupport hsimple k hsector T f).lo) →
    (splitBoundary S F hsupport hsimple k hsector T e).SameCycle
      (cornerChord S F hsupport hsimple k hsector T f).lo
      (cornerChord S F hsupport hsimple k hsector T f).hi := by
  intro hdifferent
  let R := rotationSystem S F hsupport hsimple k hsector T
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  simpa only [splitBoundary] using
    (Submission.ContourSplit.sameCycle_mul_swap_of_disjoint_cycle
      R.boundaryStep
      (boundaryStep_sameCycle_cornerChord
        S F hsupport hsimple k hsector T e)
      hdifferent
      (boundaryStep_sameCycle_cornerChord
        S F hsupport hsimple k hsector T f))

/-- Two vertex-disjoint contour chords have no common corner. -/
lemma cornerChord_endpoint_ne_of_vertex_disjoint
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hdisjoint :
      ∀ v, v ∈ (e.1 : Sym2 ↥S) → v ∉ (f.1 : Sym2 ↥S)) :
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    (cornerChord S F hsupport hsimple k hsector T f).lo ≠
        (cornerChord S F hsupport hsimple k hsector T e).lo ∧
      (cornerChord S F hsupport hsimple k hsector T f).lo ≠
        (cornerChord S F hsupport hsimple k hsector T e).hi ∧
      (cornerChord S F hsupport hsimple k hsector T f).hi ≠
        (cornerChord S F hsupport hsimple k hsector T e).hi := by
  letI : LinearOrder T.graph.Dart :=
    contourDartLinearOrder S F hsupport hsimple k hsector T
  constructor
  · intro h
    apply
      hdisjoint
        (cornerChord S F hsupport hsimple k hsector T e).lo.fst
        (cornerChord_lo_fst_mem
          S F hsupport hsimple k hsector T e)
    simpa [h] using
      cornerChord_lo_fst_mem
        S F hsupport hsimple k hsector T f
  constructor
  · intro h
    apply
      hdisjoint
        (cornerChord S F hsupport hsimple k hsector T e).hi.fst
        (cornerChord_hi_fst_mem
          S F hsupport hsimple k hsector T e)
    simpa [h] using
      cornerChord_lo_fst_mem
        S F hsupport hsimple k hsector T f
  · intro h
    apply
      hdisjoint
        (cornerChord S F hsupport hsimple k hsector T e).hi.fst
        (cornerChord_hi_fst_mem
          S F hsupport hsimple k hsector T e)
    simpa [h] using
      cornerChord_hi_fst_mem
        S F hsupport hsimple k hsector T f

/-- For two chords on one forest contour, geometric nonalternation is
equivalent to remaining in one face cycle after the first chord is
inserted. -/
lemma sameCycle_splitBoundary_of_not_crosses
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hdisjoint :
      ∀ v, v ∈ (e.1 : Sym2 ↥S) → v ∉ (f.1 : Sym2 ↥S)) :
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    (let R := rotationSystem S F hsupport hsimple k hsector T
     R.boundaryStep.SameCycle
        (cornerChord S F hsupport hsimple k hsector T e).lo
        (cornerChord S F hsupport hsimple k hsector T f).lo) →
    (¬Submission.Noninterlacing.Crosses
        (cornerChord S F hsupport hsimple k hsector T e)
        (cornerChord S F hsupport hsimple k hsector T f)) →
    (splitBoundary S F hsupport hsimple k hsector T e).SameCycle
      (cornerChord S F hsupport hsimple k hsector T f).lo
      (cornerChord S F hsupport hsimple k hsector T f).hi := by
  intro hsame hnot
  let R := rotationSystem S F hsupport hsimple k hsector T
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  obtain ⟨hflo_elo, hflo_ehi, hfhi_ehi⟩ :=
    cornerChord_endpoint_ne_of_vertex_disjoint
      S F hsupport hsimple k hsector T e f hdisjoint
  simpa only [splitBoundary] using
    (Submission.ContourSplit.sameCycle_mul_swap_of_not_crosses
      R.boundaryStep
      (cornerChord S F hsupport hsimple k hsector T e)
      (cornerChord S F hsupport hsimple k hsector T f)
      (boundaryStep_sameCycle_cornerChord
        S F hsupport hsimple k hsector T e)
      hsame
      (boundaryStep_sameCycle_cornerChord
        S F hsupport hsimple k hsector T f)
      hflo_elo hflo_ehi hfhi_ehi hnot)

/-- The sole geometric obligation for the fixed-sector drawing: a
vertex-disjoint non-tree edge occupies one face cycle after any other
non-tree edge is inserted into the forest contour. -/
def SplitCycleSound : Prop :=
  letI : LinearOrder T.graph.Dart :=
    contourDartLinearOrder S F hsupport hsimple k hsector T
  ∀ (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)),
    e ≠ f →
    (∀ v, v ∈ (e.1 : Sym2 ↥S) → v ∉ (f.1 : Sym2 ↥S)) →
    (splitBoundary S F hsupport hsimple k hsector T e).SameCycle
      (cornerChord S F hsupport hsimple k hsector T f).lo
      (cornerChord S F hsupport hsimple k hsector T f).hi

lemma splitCycleSound_apply
    (hsound :
      SplitCycleSound S F hsupport hsimple k hsector T)
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hdisjoint :
      ∀ v, v ∈ (e.1 : Sym2 ↥S) → v ∉ (f.1 : Sym2 ↥S)) :
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    (splitBoundary S F hsupport hsimple k hsector T e).SameCycle
      (cornerChord S F hsupport hsimple k hsector T f).lo
      (cornerChord S F hsupport hsimple k hsector T f).hi := by
  exact hsound e f hef hdisjoint

lemma splitCycleSound_apply_raw
    (hsound :
      SplitCycleSound S F hsupport hsimple k hsector T)
    (e f : Sym2 ↥S)
    (he :
      e ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        e ∉ T.graph.edgeFinset)
    (hf :
      f ∈ Submission.PlanarSparsity.restrictedEdges S F hsupport ∧
        f ∉ T.graph.edgeFinset)
    (hef : e ≠ f)
    (hdisjoint : ∀ v, v ∈ e → v ∉ f) :
    let ec := canonicalNonTreeEdge S F hsupport T e he
    let fc := canonicalNonTreeEdge S F hsupport T f hf
    letI : LinearOrder T.graph.Dart :=
      contourDartLinearOrder S F hsupport hsimple k hsector T
    (splitBoundary S F hsupport hsimple k hsector T ec).SameCycle
      (cornerChord S F hsupport hsimple k hsector T fc).lo
      (cornerChord S F hsupport hsimple k hsector T fc).hi := by
  dsimp only
  apply
    splitCycleSound_apply
      S F hsupport hsimple k hsector T hsound
  · exact canonicalNonTreeEdge_ne_of_ne S F hsupport T e f he hf hef
  · exact hdisjoint

/-- It is enough to prove split-cycle soundness when both chords begin on
the same forest contour. -/
def ConnectedSplitCycleSound : Prop :=
  letI : LinearOrder T.graph.Dart :=
    contourDartLinearOrder S F hsupport hsimple k hsector T
  ∀ (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)),
    e ≠ f →
    (∀ v, v ∈ (e.1 : Sym2 ↥S) → v ∉ (f.1 : Sym2 ↥S)) →
    (let R := rotationSystem S F hsupport hsimple k hsector T
     R.boundaryStep.SameCycle
       (cornerChord S F hsupport hsimple k hsector T e).lo
       (cornerChord S F hsupport hsimple k hsector T f).lo) →
    (splitBoundary S F hsupport hsimple k hsector T e).SameCycle
      (cornerChord S F hsupport hsimple k hsector T f).lo
      (cornerChord S F hsupport hsimple k hsector T f).hi

lemma splitCycleSound_of_connected
    (hsound :
      ConnectedSplitCycleSound
        S F hsupport hsimple k hsector T) :
    SplitCycleSound S F hsupport hsimple k hsector T := by
  letI : LinearOrder T.graph.Dart :=
    contourDartLinearOrder S F hsupport hsimple k hsector T
  intro e f hef hdisjoint
  let R := rotationSystem S F hsupport hsimple k hsector T
  by_cases hsame :
      R.boundaryStep.SameCycle
        (cornerChord S F hsupport hsimple k hsector T e).lo
        (cornerChord S F hsupport hsimple k hsector T f).lo
  · exact hsound e f hef hdisjoint hsame
  · exact
      sameCycle_splitBoundary_of_different_contours
        S F hsupport hsimple k hsector T e f hsame

/-- A sound split-cycle interpretation produces the placement consumed by
the finite noninterlacing count. -/
noncomputable def placement
    (hsound :
      SplitCycleSound S F hsupport hsimple k hsector T) :
    Submission.ForestContour.Placement T
      (restricted_not_diag S F hsupport hsimple) := by
  letI : DecidableEq ↥S := Classical.decEq _
  letI : LinearOrder T.graph.Dart :=
    contourDartLinearOrder S F hsupport hsimple k hsector T
  let first :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
        T.graph.edgeFinset) → T.graph.Dart :=
    fun e =>
      firstCornerFromRaw S F hsupport hsimple k hsector T e.1
        (Finset.mem_sdiff.1 e.2)
  let second :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
        T.graph.edgeFinset) → T.graph.Dart :=
    fun e =>
      secondCornerFromRaw S F hsupport hsimple k hsector T e.1
        (Finset.mem_sdiff.1 e.2)
  have hfirst : ∀ e, (first e).fst = e.1.out.1 := by
    intro e
    exact
      firstCornerFromRaw_fst
        S F hsupport hsimple k hsector T e.1
          (Finset.mem_sdiff.1 e.2)
  have hsecond : ∀ e, (second e).fst = e.1.out.2 := by
    intro e
    exact
      secondCornerFromRaw_fst
        S F hsupport hsimple k hsector T e.1
          (Finset.mem_sdiff.1 e.2)
  refine
    { rotation :=
        rotationSystem S F hsupport hsimple k hsector T
      firstCorner := first
      secondCorner := second
      firstCorner_fst := hfirst
      secondCorner_fst := hsecond
      independently_noninterlacing := ?_ }
  intro e f hef hdisjoint hcross
  let ec :=
    canonicalNonTreeEdge S F hsupport T e.1
      (Finset.mem_sdiff.1 e.2)
  let fc :=
    canonicalNonTreeEdge S F hsupport T f.1
      (Finset.mem_sdiff.1 f.2)
  have heraw : e.1 ≠ f.1 := by
    intro h
    exact hef (Subtype.ext h)
  have hecf : ec ≠ fc := by
    exact
      canonicalNonTreeEdge_ne_of_ne
        S F hsupport T e.1 f.1
          (Finset.mem_sdiff.1 e.2)
          (Finset.mem_sdiff.1 f.2) heraw
  apply
    (not_sameCycle_splitBoundary_of_crosses
      S F hsupport hsimple k hsector T ec fc)
  · change
      Submission.Noninterlacing.Crosses
        (cornerChord S F hsupport hsimple k hsector T ec)
        (cornerChord S F hsupport hsimple k hsector T fc) at hcross
    exact hcross
  · exact
      splitCycleSound_apply_raw
        S F hsupport hsimple k hsector T hsound e.1 f.1
          (Finset.mem_sdiff.1 e.2)
          (Finset.mem_sdiff.1 f.2) heraw hdisjoint

/-- Package the placement as the independent contour certificate used by
the linear edge bound. -/
noncomputable def certificate
    (hsound :
      SplitCycleSound S F hsupport hsimple k hsector T) :
    Submission.Noninterlacing.IndependentContourCertificate
      ↥S (Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
  (placement S F hsupport hsimple k hsector T hsound).certificate
    T (restricted_not_diag S F hsupport hsimple)

end Submission.SectorContour
