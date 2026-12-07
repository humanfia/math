-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/MarkedCarriers.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SimplicialCarriers
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SquareCap

/-! Relative approximation in a prescribed open set. A common target
triangulation makes the homotopy stay in each marked polyhedron at every
source point originally mapped into it. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Lib.CubicalNeighborhood (boxRegion exists_boxRegion boxRegion_cuts)

theorem approximate_preserving_polyhedra {ι : Type*} [Finite ι]
    (marks : ι → Set R3) (cuts : ∀ i, HasCutPlanes (marks i))
    {X O : Set R3} (compact : IsCompact X) (cutX : HasCutPlanes X) (openO : IsOpen O)
    (h : C(R3,R3)) (inside : MapsTo h X O) :
    ∃ (K : SimplicialComplex ℝ R3) (f : C(R3,R3)), K.faces.Finite ∧ K.space = X ∧
      (∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3))) ∧
      (∀ x ∈ X, segment ℝ (h x) (f x) ⊆ O) ∧
      ∀ i, ∀ x ∈ X, h x ∈ marks i → segment ℝ (h x) (f x) ⊆ marks i := by
  classical
  obtain ⟨C,r,_,hin,hout,hcompact,_,_⟩ := exists_boxRegion (compact.image h.continuous)
    openO inside.image_subset
  let V := boxRegion C r
  have hV : MapsTo h X V := fun x hx => interior_subset (hin (mem_image_of_mem h hx))
  obtain ⟨A,hA,_⟩ := boxRegion_cuts C r
  obtain ⟨B,hB⟩ := HasCutPlanes.finite_family marks cuts
  let T := ofForms (A ∪ B)
  have vert : IsUnionOfCells T V := fun x hx y hy => hA x hx y
    (fun L hL hpos => hy L (mem_ofForms (Finset.mem_union_left _ hL)) hpos)
  have mark := hB T (fun L hL => mem_ofForms (Finset.mem_union_right A hL))
  let target := complex T V
  have targetSpace : target.space = V := space_eq_of_cells hcompact.isBounded vert
  obtain ⟨K,f,fin,sp,aff,carry⟩ := approximate_in_carriers target (faces_finite T V) compact
    cutX h (targetSpace.symm ▸ hV)
  refine ⟨K,f,fin,sp,aff,?_,?_⟩
  · intro x hx
    obtain ⟨s,hs,hsx⟩ := target.mem_space_iff.mp (targetSpace.symm ▸ hV hx)
    exact ((convex_convexHull ℝ _).segment_subset hsx (carry x hx s hs hsx)).trans
      ((target.convexHull_subset_space hs).trans (targetSpace.symm ▸ hout))
  · intro i x hx hm
    let D := complex T (V ∩ marks i)
    have sub : D ≤ target := by
      rintro s ⟨ne,chain,z,hz,hd⟩
      exact ⟨ne,chain,z,hz.1,hd⟩
    have unionCells : IsUnionOfCells T (V ∩ marks i) :=
      fun z hz => subset_inter (vert z hz.1) (mark i z hz.2)
    have Dspace : D.space = V ∩ marks i :=
      space_eq_of_cells (hcompact.isBounded.subset inter_subset_left) unionCells
    have member : h x ∈ D.space := by rw [Dspace]; exact ⟨hV hx,hm⟩
    obtain ⟨s,hs,hsx⟩ := D.mem_space_iff.mp member
    exact ((convex_convexHull ℝ _).segment_subset hsx (carry x hx s (sub hs) hsx)).trans
      ((D.convexHull_subset_space hs).trans (Dspace.symm ▸ inter_subset_right))

open Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

/-- A homotopy of the rim transports a disk extension. -/
theorem extend_homotopic_square_rim {Y : Type*} [TopologicalSpace Y] {a b : C(Square,Y)}
    (hom : a.Homotopic b) (d : C(Disk,Y)) (rim : ∀ z, d (includeSquare z) = a z) :
    ∃ e : C(Disk,Y), ∀ z, e (includeSquare z) = b z := by
  let o : Disk := ⟨0,mem_closedBall_zero_iff.mpr (by norm_num)⟩
  let c := ContinuousMap.const Square (d o)
  let H : c.Homotopy a := {
    toContinuousMap := d.comp radialDisk
    map_zero_left := fun z => congrArg d (Subtype.ext (radialDisk_zero z))
    map_one_left := fun z => (congrArg d (radialDisk_one z)).trans (rim z) }
  obtain ⟨J⟩ := hom
  let G := H.trans J
  obtain ⟨e,he⟩ := disk_of_cone G.toContinuousMap
    (fun u v => (G.apply_zero u).trans (G.apply_zero v).symm)
  exact ⟨e,fun z => (congrArg e (radialDisk_one z).symm).trans ((he (1,z)).trans (G.apply_one z))⟩

/-- Essentiality persists when the two rims move along segments in the
marked level, in any chosen ambient coordinates. -/
theorem essential_of_rim_segments (S : Set R3) (e : R3 ≃ₜ R3) (a b : C(Square,R3))
    (inside : ∀ z, segment ℝ (e (a z)) (e (b z)) ⊆ e '' S)
    (essential : ¬∃ d : C(Disk,S), ∀ z, (d (includeSquare z)).val = a z) :
    ¬∃ d : C(Disk,S), ∀ z, (d (includeSquare z)).val = b z := by
  have back {y : R3} (hy : y ∈ e '' S) : e.symm y ∈ S := by
    obtain ⟨x,hx,rfl⟩ := hy
    simpa using hx
  have ha (z : Square) : a z ∈ S := by simpa using back (inside z (left_mem_segment ℝ _ _))
  have hb (z : Square) : b z ∈ S := by simpa using back (inside z (right_mem_segment ℝ _ _))
  let A : C(Square,S) := ⟨fun z => ⟨a z,ha z⟩, a.continuous.subtype_mk _⟩
  let B : C(Square,S) := ⟨fun z => ⟨b z,hb z⟩, b.continuous.subtype_mk _⟩
  let H : A.Homotopy B := {
    toFun := fun p => ⟨e.symm (AffineMap.lineMap (e (a p.2)) (e (b p.2)) (p.1:ℝ)),
      back (inside p.2 (lineMap_mem_segment _ _ _ p.1.property))⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply e.symm.continuous.comp
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    map_zero_left := fun z => Subtype.ext (by simp [A])
    map_one_left := fun z => Subtype.ext (by simp [B]) }
  rintro ⟨d,rim⟩
  obtain ⟨f,hf⟩ := extend_homotopic_square_rim (a := B) (b := A) ⟨H.symm⟩ d
    (fun z => Subtype.ext (rim z))
  exact essential ⟨f,fun z => congrArg Subtype.val (hf z)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
