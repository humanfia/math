import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.DiskFusion
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Meridian.MarkedTriangle
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Meridian.PartialSelection

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set LeanEval.KnotTheory
open Lib.PolyhedralPairs Lib.PolyhedralRegions Lib.PolyhedralTorus Lib.RibbonPresentation Lib.BraidLee
open Lib.LocalTorusComparison (LocalTubeMatching)
open Piccirillo__mapTriangleMoveThroughFinitePL (disk disk_sides)

/-- The frozen proper disk problem for the marked triangular meridian of a tetrahedron. -/
abbrev MeridianDisks :=
  ∀ (t : Fin 4 → R3) (D : Set R3) (h : R3 ≃ₜ R3), AffineIndependent ℝ t →
    D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3) →
    (∀ x ∈ D ∩ frontier (solid t), AffineGerm h x) →
    ∃ (P : Set R3) (f : D ≃ₜ P), HasAffineFormulas f D ∧
      (∀ x : D, x.val ∈ frontier (solid t) → (f x).val = h x.val) ∧
      ∀ x : D, x.val ∉ frontier (solid t) → (f x).val ∈ h '' interior (solid t)

/-- A single proper disk in the image of a tetrahedron supplies the entire
marked spanning disk required to transfer a polygonal link move. -/
theorem relative_disk_filling_of_meridians (meridians : MeridianDisks) : RelativeDiskFilling := by
  intro h a b c C hi reg comp _ safe
  obtain ⟨t,indt,free,disj,section_,outer⟩ := Meridian.cut_marked_triangle h hi comp.isClosed reg safe
  let D := disk a b c
  let B := solid t
  have cd : IsCompact D := (toFinite ({a,b,c} : Set R3)).isCompact_convexHull ℝ
  have pd : HasCutPlanes D := by
    classical
    simpa [D,disk] using cuts_convexHull ({a,b,c} : Finset R3)
  have cb : IsClosed B := ((finite_range t).isCompact_convexHull ℝ).isClosed
  have rim (x : R3) (hx : x ∈ (D ∩ B) ∩ frontier B) : AffineGerm h x :=
    outer x ⟨hx.1.1,(cb.frontier_eq ▸ hx.2).2⟩
  obtain ⟨P,j,forms,agree,proper⟩ := meridians t (D ∩ B) h indt section_ rim
  obtain ⟨k,disp,inj,eq,inside⟩ := Meridian.glue_proper_trace h cd pd cb j forms agree proper outer
  have bd : diskBoundary a b c ⊆ D :=
    union_subset (disk_sides ..).1 (union_subset (disk_sides ..).2.1 (disk_sides ..).2.2)
  refine ⟨k,disp,inj,fun x hx => eq ⟨bd hx,fun hb => disjoint_left.mp disj (interior_subset hb) hx⟩,?_⟩
  intro x hx hc
  by_cases hb : x ∈ interior B
  · obtain ⟨y,hy,hh⟩ := inside ⟨hx,hb⟩
    exact (free (interior_subset hy) (hh ▸ hc)).elim
  · exact safe x hx (eq ⟨hx,hb⟩ ▸ hc)

/-- Local tube matching, relative edge straightening, the proper tetrahedral
meridian disk, and the triangle Markov move suffice for the frozen fusion theorem. -/
theorem common_fusion_of_meridians (tubes : LocalTubeMatching) (segments : SegmentStraightening)
    (meridians : MeridianDisks) (triangle : TriangleMarkov) (b : KnotBraid) (hs : b.toPL.SmoothlySlice) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j :=
  common_fusion_of_disk_filling tubes segments (relative_disk_filling_of_meridians meridians) triangle b hs

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
