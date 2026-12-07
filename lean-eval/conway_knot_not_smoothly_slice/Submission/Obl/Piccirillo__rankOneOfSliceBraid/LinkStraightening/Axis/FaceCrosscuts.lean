-- Adapted from this LOT tree, o154/efd26ca at efd26ca, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/FaceCrosscuts.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RefinedFaceCuts
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PlanarTrace
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.JordanPieces

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

namespace FaceGaps

variable {K : Mesh} {f : ℝ → R3} (G : FaceGaps K f)

theorem ends_on_skeleton (start : f 0 ∈ edgeSkeleton K) (finish : f 1 ∈ edgeSkeleton K)
    (k : Fin (G.cuts.card+2)) : f (G.order.time k) ∈ edgeSkeleton K := by
  have mem := G.order.image.subset (mem_range_self k)
  rcases mem with left | right | cut
  · change G.order.time k = 0 at left
    rwa [left]
  · change G.order.time k = 1 at right
    rwa [right]
  · exact (G.interior.subset cut).2

/-- Each subarc of a level trace, in the affine coordinates of its containing
coarse triangle, is a proper polygonal crosscut of that triangle's Jordan disk. -/
theorem proper_subarc (con : Continuous f) (inj : InjOn f (Icc 0 1)) (pl : Formulas f)
    (start : f 0 ∈ edgeSkeleton K) (finish : f 1 ∈ edgeSkeleton K)
    (off : ∀ u ∈ Icc (0:ℝ) 1, f u ∉ K.vertices) (i : Fin (G.cuts.card+1)) (T : TriangleSheet (G.face i)) :
    IsCrosscut (frontier T.body) ((T.project ∘ f) '' G.order.closedGap i)
      (T.project (f (G.order.time i.castSucc))) (T.project (f (G.order.time i.succ))) := by
  let P := G.order
  let a := P.time i.castSucc
  let b := P.time i.succ
  let g := T.project ∘ f
  have ab : a < b := P.increasing i
  have ca : Continuous g := T.project.continuous_of_finiteDimensional.comp con
  have subset (x : ℝ) (hx : x ∈ Icc a b) := G.closed_arc i hx
  have gi : InjOn g (Icc a b) := (T.project_inj.comp (inj.mono (P.closedGap_subset i)) (G.closed_arc i))
  have arc : _root_.Schoenflies.IsArcBetween (g '' Icc a b) (g a) (g b) := by
    rw [← uIcc_of_le ab.le] at gi ⊢
    exact _root_.Schoenflies.isArcBetween_subarc ca.continuousOn gi (P.in_interval _) (P.in_interval _) ab.ne
  have atEnd (v : ℝ) (hv : v ∈ Icc a b) (sk : f v ∈ edgeSkeleton K) : g v ∈ frontier T.body :=
    (T.on_frontier (subset _ hv)).mpr (coarse_side_of_skeleton (G.member i) (off _ (P.closedGap_subset i hv))
      (subset _ hv) sk)
  refine ⟨T.body_jordan.1,arc,polygonal_interval ca ((Formulas.affine T.project).comp pl) ab,
    atEnd a (left_mem_Icc.mpr ab.le) (G.ends_on_skeleton start finish _),
    atEnd b (right_mem_Icc.mpr ab.le) (G.ends_on_skeleton start finish _),?_⟩
  rintro _ ⟨⟨v,hv,rfl⟩,ne⟩
  change g v ∉ {g a,g b} at ne
  have va : v ≠ a := fun h => ne (Or.inl (congrArg g h))
  have vb : v ≠ b := fun h => ne (Or.inr (congrArg g h))
  have within := T.image_hull.subset (mem_image_of_mem _ (subset v hv))
  rw [T.body_jordan.2]
  by_contra outside
  have bd := (mem_frontier_iff_notMem_interior within).mpr outside
  obtain ⟨u,us,w,ws,_,seg⟩ := (T.on_frontier (subset _ hv)).mp bd
  apply Set.disjoint_left.mp (G.open_arc i) (mem_image_of_mem _ (show v ∈ P.gap i from
    ⟨lt_of_le_of_ne hv.1 va.symm,lt_of_le_of_ne hv.2 vb⟩))
  exact ⟨u,w,K.down_closed (G.member i) (Finset.insert_subset_iff.mpr ⟨us,Finset.singleton_subset_iff.mpr ws⟩)
    (by simp),seg⟩

end FaceGaps

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
