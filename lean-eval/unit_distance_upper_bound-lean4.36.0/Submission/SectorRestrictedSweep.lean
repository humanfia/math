import Submission.SectorRotation
import Submission.SectorSweep

namespace Submission.SectorRestrictedSweep

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : SectorIndex) (hsector : F ⊆
    Submission.SectorCombinatorics.sectorEdgesInP P k)
  (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
    Disjoint (chosenArcInterior P e) (chosenArcInterior P f))

include hembedded

/-- Distinct restricted edges inherit disjoint relative interiors from the
embedded selected family. -/
lemma edgeWitness_interiors_disjoint
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (hef : e ≠ f) :
    Disjoint
      (arcInterior
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple e).1)
      (arcInterior
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple f).1) := by
  have horiginal :
      Submission.RestrictedDrawing.originalEdge S F hsupport e ≠
        Submission.RestrictedDrawing.originalEdge S F hsupport f :=
    Submission.RestrictedDrawing.originalEdge_ne
      S F hsupport hef
  simpa [Submission.SectorRotation.edgeWitness,
    chosenArcInterior,
    hsimple
      (Submission.RestrictedDrawing.originalEdge S F hsupport e).2,
    hsimple
      (Submission.RestrictedDrawing.originalEdge S F hsupport f).2] using
    hembedded
      (Submission.RestrictedDrawing.originalEdge S F hsupport e).1
      (Submission.RestrictedDrawing.originalEdge S F hsupport e).2
      (Submission.RestrictedDrawing.originalEdge S F hsupport f).1
      (Submission.RestrictedDrawing.originalEdge S F hsupport f).2
      (Subtype.coe_ne_coe.2 horiginal)

/-- Vertex-disjoint restricted edges have disjoint selected witness
carriers, now expressed in the common positive orientation. -/
lemma edgeWitness_carriers_disjoint
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (hef : e ≠ f) (hvertices : Disjoint e.1.toFinset f.1.toFinset) :
    Disjoint
      (arcCarrier
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple e).1)
      (arcCarrier
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple f).1) := by
  have hpaths :=
    Submission.RestrictedDrawing.disjoint_restrictedEdgePath_ranges
      S F hsupport hsimple hembedded hef hvertices
  simpa [Submission.SectorRotation.edgeWitness,
    Submission.RestrictedDrawing.range_restrictedEdgePath] using hpaths

/-- On every nonempty common sweep interval, two vertex-disjoint restricted
edges retain a fixed transverse order. -/
lemma edgeWitness_crossCoord_order_on_overlap
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (hef : e ≠ f) (hvertices : Disjoint e.1.toFinset f.1.toFinset)
    (hoverlap :
      max
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple e).1.2.1)
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple f).1.2.1) ≤
        min
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple e).1.2.2)
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple f).1.2.2)) :
    let a :=
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).1
    let b :=
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).1
    (∀ u : Submission.SectorSweep.SweepOverlap a b k,
        k.crossCoord
            (Submission.SectorSweep.firstGraphOnOverlap
              P a b
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple e).2
              k
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector e).1
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector e).2 u) <
          k.crossCoord
            (Submission.SectorSweep.secondGraphOnOverlap
              P a b
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple f).2
              k
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector f).1
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector f).2 u)) ∨
      (∀ u : Submission.SectorSweep.SweepOverlap a b k,
        k.crossCoord
            (Submission.SectorSweep.secondGraphOnOverlap
              P a b
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple f).2
              k
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector f).1
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector f).2 u) <
          k.crossCoord
            (Submission.SectorSweep.firstGraphOnOverlap
              P a b
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple e).2
              k
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector e).1
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector e).2 u)) := by
  dsimp only
  exact
    Submission.SectorSweep.crossCoord_order_on_overlap
      P
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).1
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).1
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).2
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).2
      k
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector e).1
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector e).2
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector f).1
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector f).2
      hoverlap
      (edgeWitness_carriers_disjoint
        S F hsupport hsimple hembedded hef hvertices)

/-- The open-overlap transverse order also applies to edges sharing a
vertex, because only their relative interiors enter the comparison. -/
lemma edgeWitness_crossCoord_order_on_openOverlap
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (hef : e ≠ f)
    (hoverlap :
      max
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple e).1.2.1)
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple f).1.2.1) <
        min
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple e).1.2.2)
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple f).1.2.2)) :
    let a :=
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).1
    let b :=
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).1
    (∀ u : Submission.SectorSweep.OpenSweepOverlap a b k,
        k.crossCoord
            (Submission.SectorSweep.firstGraphOnOpenOverlap
              P a b
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple e).2
              k
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector e).1
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector e).2 u) <
          k.crossCoord
            (Submission.SectorSweep.secondGraphOnOpenOverlap
              P a b
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple f).2
              k
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector f).1
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector f).2 u)) ∨
      (∀ u : Submission.SectorSweep.OpenSweepOverlap a b k,
        k.crossCoord
            (Submission.SectorSweep.secondGraphOnOpenOverlap
              P a b
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple f).2
              k
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector f).1
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector f).2 u) <
          k.crossCoord
            (Submission.SectorSweep.firstGraphOnOpenOverlap
              P a b
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple e).2
              k
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector e).1
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector e).2 u)) := by
  dsimp only
  exact
    Submission.SectorSweep.crossCoord_order_on_openOverlap
      P
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).1
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).1
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).2
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).2
      k
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector e).1
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector e).2
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector f).1
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector f).2
      hoverlap
      (edgeWitness_interiors_disjoint
        S F hsupport hsimple hembedded hef)

end Submission.SectorRestrictedSweep
