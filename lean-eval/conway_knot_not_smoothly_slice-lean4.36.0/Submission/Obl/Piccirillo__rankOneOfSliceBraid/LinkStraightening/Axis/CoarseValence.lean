-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CoarseValence.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PageBound
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.BoundedShell

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds)

/-- All edges of the clipped complex have at most two incident triangles.
This includes the artificial outer boundary, where clipping may retain only
part of the surface chart. -/
theorem MeasurableShell.restrict_with_polar_valence {h : R3 ≃ₜ R3} (S : MeasurableShell h)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : MeasurableShell h, T.width ≤ δ ∧ (∀ s ∈ T.mesh.faces, s.card ≤ 3) ∧
      (∀ y ∈ T.boundary.space, h.symm y ∈ range axialPoint ∧ 0 < ‖h.symm y‖) ∧
      ∀ p q : R3, p ≠ q → ({p,q} : Finset R3) ∈ T.mesh.faces → (thirds T.mesh p q).ncard ≤ 2 := by
  obtain ⟨T,w,dim,sub,outer,polar⟩ := S.restrict_band_in_surface hδ
  refine ⟨T,w,dim,polar,fun p q pq edge => ?_⟩
  let t : ℝ := 1/2
  have ht : t ∈ Ioo 0 1 := by norm_num [t]
  let x := AffineMap.lineMap p q t
  have mem : x ∈ T.mesh.space := T.mesh.convexHull_subset_space edge (by
    simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using
      lineMap_mem_segment ℝ p q (Ioo_subset_Icc_self ht))
  have ch := S.regular x (sub mem) (outer x mem)
  by_contra! many
  obtain ⟨u,v,z,hu,hv,hz,uv,uz,vz⟩ := (Set.two_lt_ncard_iff (finite_of_ncard_pos (by omega))).mp many
  have bound := (two_pages_exhaust pq hu hv uv ht sub ch).2 hz
  exact Or.elim bound (fun ze => uz ze.symm) (fun ze => vz ze.symm)

theorem MeasurableShell.restrict_with_valence {h : R3 ≃ₜ R3} (S : MeasurableShell h)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : MeasurableShell h, T.width ≤ δ ∧ (∀ s ∈ T.mesh.faces, s.card ≤ 3) ∧
      ∀ p q : R3, p ≠ q → ({p,q} : Finset R3) ∈ T.mesh.faces → (thirds T.mesh p q).ncard ≤ 2 := by
  obtain ⟨T,w,dim,_,valence⟩ := S.restrict_with_polar_valence hδ
  exact ⟨T,w,dim,valence⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
