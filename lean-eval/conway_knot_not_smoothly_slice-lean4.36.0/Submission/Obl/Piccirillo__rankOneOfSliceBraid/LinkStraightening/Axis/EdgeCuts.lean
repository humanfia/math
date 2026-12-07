-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/EdgeCuts.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CoarseEdges

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

/-- All contacts with coarse edges, including the two boundary contacts of
each path. A contact on a shared edge is counted only once. -/
abbrev Hit := Σ i, Fin ((D.gaps i).cuts.card+2)

noncomputable def hitTime (a : D.Hit) : ℝ := (D.gaps a.1).order.time a.2
noncomputable def point (a : D.Hit) : R3 := D.path a.1 (D.hitTime a)

theorem hit_time_mem (a : D.Hit) : D.hitTime a ∈ Icc 0 1 :=
  (D.gaps a.1).order.in_interval a.2

theorem point_off (a : D.Hit) : D.point a ∉ K.vertices :=
  D.off_vertices a.1 _ (D.hit_time_mem a)

theorem point_skeleton (a : D.Hit) : D.point a ∈ edgeSkeleton K :=
  (D.gaps a.1).ends_on_skeleton (D.start a.1) (D.finish a.1) a.2

theorem point_injective : Function.Injective D.point := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  by_cases ij : i = j
  · subst j
    have same := D.injective i (D.hit_time_mem ⟨i,a⟩) (D.hit_time_mem ⟨i,b⟩) eq
    exact congrArg (Sigma.mk i) ((D.gaps i).order.time.injective same)
  · exact (Set.disjoint_left.mp (D.disjoint i j ij)
      (mem_image_of_mem _ (D.hit_time_mem ⟨i,a⟩))
      ⟨_,D.hit_time_mem ⟨j,b⟩,eq.symm⟩).elim

theorem hit_of_skeleton (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 1)
    (sk : D.path i t ∈ edgeSkeleton K) : ∃ j, (D.gaps i).order.time j = t := by
  apply (D.gaps i).order.image.symm.subset
  rcases ht.1.eq_or_lt with e | pos
  · exact Or.inl e.symm
  rcases ht.2.eq_or_lt with e | neg
  · exact Or.inr (Or.inl e)
  exact Or.inr (Or.inr ((D.gaps i).interior.symm.subset ⟨⟨pos,neg⟩,sk⟩))

noncomputable def hitEdge (a : D.Hit) : CoarseEdge K :=
  (edge_at_skeleton (D.point_skeleton a) (D.point_off a)).choose

theorem in_hitEdge (a : D.Hit) : D.point a ∈ (D.hitEdge a).hull :=
  (edge_at_skeleton (D.point_skeleton a) (D.point_off a)).choose_spec

abbrev OnEdge (e : CoarseEdge K) := {a : D.Hit // D.hitEdge a = e}

noncomputable def edgeParameter (e : CoarseEdge K) (a : D.OnEdge e) : ℝ := e.coord (D.point a)

theorem on_hull (e : CoarseEdge K) (a : D.OnEdge e) : D.point a ∈ e.hull :=
  (congrArg (fun z : CoarseEdge K => D.point a ∈ z.hull) a.property).mp (D.in_hitEdge a)

theorem parameter_injective (e : CoarseEdge K) : Function.Injective (D.edgeParameter e) := by
  intro a b eq
  apply Subtype.ext
  apply D.point_injective
  exact (e.line_coord (D.on_hull e a)).symm.trans
    ((congrArg e.line eq).trans (e.line_coord (D.on_hull e b)))

noncomputable def edgeCuts (e : CoarseEdge K) : Finset ℝ := by
  classical
  exact Finset.univ.image (D.edgeParameter e)

theorem edgeCuts_card (e : CoarseEdge K) : (D.edgeCuts e).card = Nat.card (D.OnEdge e) := by
  classical
  simp [edgeCuts,Finset.card_image_of_injective _ (D.parameter_injective e),Nat.card_eq_fintype_card]

noncomputable def edgeOrder (e : CoarseEdge K) : OrderedCuts 0 1 (D.edgeCuts e) :=
  order_cuts zero_lt_one _ (by
    rintro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact e.coord_interior (D.on_hull e a) (D.point_off a))

abbrev EdgeGap (e : CoarseEdge K) := Fin ((D.edgeCuts e).card+1)

noncomputable def seam (e : CoarseEdge K) (j : D.EdgeGap e) : Set R3 :=
  e.line '' (D.edgeOrder e).gap j

noncomputable def closedSeam (e : CoarseEdge K) (j : D.EdgeGap e) : Set R3 :=
  e.line '' (D.edgeOrder e).closedGap j

theorem seam_connected (e : CoarseEdge K) (j : D.EdgeGap e) : IsConnected (D.seam e j) :=
  (isConnected_Ioo ((D.edgeOrder e).increasing j)).image _ e.line.continuous_of_finiteDimensional.continuousOn

theorem closedSeam_hull (e : CoarseEdge K) (j : D.EdgeGap e) : D.closedSeam e j ⊆ e.hull :=
  e.hull_eq.symm ▸ image_mono ((D.edgeOrder e).closedGap_subset j)

theorem seam_in_closure (e : CoarseEdge K) (j : D.EdgeGap e) : D.closedSeam e j = closure (D.seam e j) := by
  let P := D.edgeOrder e
  have h := (mapsTo_image e.line (P.gap j)).closure e.line.continuous_of_finiteDimensional
  have cl : closure (P.gap j) = P.closedGap j := closure_Ioo (P.increasing j).ne
  apply subset_antisymm
  · exact (cl ▸ h).image_subset
  · exact closure_minimal (image_mono Ioo_subset_Icc_self)
      ((isCompact_Icc.image e.line.continuous_of_finiteDimensional).isClosed)

theorem seam_clear (e : CoarseEdge K) (j : D.EdgeGap e) (i : Fin n) :
    Disjoint (D.seam e j) (D.path i '' Icc 0 1) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨u,hu,eq⟩ ⟨v,hv,rfl⟩
  have hull : D.path i v ∈ e.hull := D.closedSeam_hull e j
    ⟨u,Ioo_subset_Icc_self hu,eq⟩
  obtain ⟨k,hk⟩ := D.hit_of_skeleton i hv (e.hull_skeleton hull)
  let a : D.Hit := ⟨i,k⟩
  have val : D.point a = D.path i v := congrArg _ hk
  have on : D.hitEdge a = e := (D.hitEdge a).unique (D.point_off a) (D.in_hitEdge a) (val.symm ▸ hull)
  let b : D.OnEdge e := ⟨a,on⟩
  have coord : D.edgeParameter e b = u := (congrArg e.coord (val.trans eq.symm)).trans (e.coord_line u)
  have cut : u ∈ D.edgeCuts e := coord ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)
  apply Set.disjoint_left.mp ((D.edgeOrder e).gap_avoids j) hu
  exact (D.edgeOrder e).image.symm.subset (Or.inr (Or.inr cut))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
