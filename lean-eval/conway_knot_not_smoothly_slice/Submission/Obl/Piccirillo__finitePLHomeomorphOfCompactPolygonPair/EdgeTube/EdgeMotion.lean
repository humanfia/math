-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/EdgeMotion.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.HeightMotion
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EnclosingTetrahedron
import Submission.Lib.PolyhedralRegions.Polytopes

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (compact_inside_tetrahedron extend_level_motion)
open scoped Topology

/-- Move a free edge with one endpoint attached to a stationary polyhedron.
An affine motion of the edge extends to a finite-affine ambient map whenever
its free part remains disjoint from the stationary set throughout. -/
theorem move_free_edge {K : Set R3} (cK : IsCompact K) (cuts : HasCutPlanes K)
    (q : R3) (v : unitInterval → R3) (cv : Continuous v)
    (ne : ∀ t, q ≠ v t)
    (clear : ∀ t (s : ℝ), s ∈ Ioc (0 : ℝ) 1 → AffineMap.lineMap q (v t) s ∉ K) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ EqOn G id K ∧
      ∀ s ∈ Icc (0 : ℝ) 1, G (AffineMap.lineMap q (v 0) s) = AffineMap.lineMap q (v 1) s := by
  classical
  let edge (t : unitInterval) := AffineMap.lineMap (k := ℝ) q (v t)
  let e (t : unitInterval) : R3 ⊕ ℝ → R3 := Sum.elim id (edge t)
  let V : Bool → Set (R3 ⊕ ℝ)
    | false => Sum.inl '' K
    | true => Sum.inr '' Icc 0 1
  let S := ⋃ i, V i
  have fi (x : R3) : Sum.inl x ∈ S ↔ x ∈ K := by simp [S,V,Bool.exists_bool]
  have ti (x : ℝ) : Sum.inr x ∈ S ↔ x ∈ Icc (0 : ℝ) 1 := by simp [S,V,Bool.exists_bool]
  let sweep (z : unitInterval × unitInterval) := edge z.1 z.2
  have cs : Continuous sweep := by
    dsimp [sweep,edge,AffineMap.lineMap_apply_module']
    fun_prop
  obtain ⟨b,bK⟩ := compact_inside_tetrahedron (cK.union (isCompact_range cs))
  have einj (t : unitInterval) : Function.Injective (edge t) := AffineMap.lineMap_injective _ (ne t)
  have meet (t u : unitInterval) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hk : edge t a ∈ K) :
      edge t a = edge u a := by
    rcases ha.1.eq_or_lt with hz | hp
    · simp [edge,← hz]
    · exact (clear t a ⟨hp,ha.2⟩ hk).elim
  have imageK (t : unitInterval) : e t '' V false = K := by simp [V,e,image_image]
  have imageE (t : unitInterval) : e t '' V true = segment ℝ q (v t) := by
    simp [e,V,image_image,segment_eq_image,edge,AffineMap.lineMap_apply_module]
  obtain ⟨G,_,act,_,cg⟩ := extend_level_motion b (AffineMap.const ℝ R3 (0:ℝ)) V e
    (fun a _ => by cases a <;> dsimp [e,edge,AffineMap.lineMap_apply_module'] <;> fun_prop)
    (fun t => by
      rintro _ ⟨x,hx,rfl⟩
      cases x with
      | inl x => exact bK (Or.inl ((fi x).mp hx))
      | inr s => exact bK (Or.inr ⟨(t,⟨s,(ti s).mp hx⟩),rfl⟩))
    (by
      intro t u x hx y hy eq
      cases x with
      | inl x =>
        cases y with
        | inl y => exact eq
        | inr s =>
          change x = edge t s at eq
          exact eq.trans (meet t u ((ti s).mp hy) (eq ▸ ((fi x).mp hx)))
      | inr s =>
        cases y with
        | inl y =>
          change edge t s = y at eq
          exact (meet t u ((ti s).mp hx) (eq.symm ▸ ((fi y).mp hy))).symm.trans eq
        | inr z => exact congrArg (edge u) (einj t eq))
    (fun _ _ _ _ => rfl)
    (fun t i => by
      cases i
      · rw [imageK]; exact cuts
      · rw [imageE,← convexHull_pair]
        simpa using cuts_convexHull ({q,v t} : Finset R3))
    (fun t u i => by
      cases i
      · exact ⟨AffineMap.id ℝ R3,fun x ⟨z,_,eq⟩ => eq ▸ rfl⟩
      · obtain ⟨L,hq,hv⟩ := Submission.Lib.EdgeCirclePolygon.exists_segment_coordinate (ne t)
        refine ⟨(edge u).comp L,?_⟩
        rintro _ ⟨s,_,rfl⟩
        change edge u s = edge u (L (AffineMap.lineMap q (v t) s))
        apply congrArg (edge u)
        rw [AffineMap.apply_lineMap,hq,hv]
        simp [AffineMap.lineMap_apply_module])
    (0 : unitInterval) 1
  exact ⟨G,cg,fun x hx => act _ ((fi x).mpr hx),fun s hs => act _ ((ti s).mpr hs)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
