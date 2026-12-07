-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/RelativeMesh.lean.
-- Adapted from o150/x0392 at 715ed45, RelativeMesh.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SelectionMesh
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Germs
import Submission.Lib.CubicalNeighborhood

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ formula_on_selection_cell isOpen_germ selection_planes)
open Set Metric Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- A compact mark in an open set has a compact polyhedral neighborhood in it. -/
theorem polyhedral_neighborhood {C U : Set R3} (hc : IsCompact C) (ho : IsOpen U) (sub : C ⊆ U) :
    ∃ P : Set R3, IsCompact P ∧ HasCutPlanes P ∧ C ⊆ interior P ∧ P ⊆ U := by
  obtain ⟨B,r,_,hin,hout,cmp,_,_⟩ := Submission.Lib.CubicalNeighborhood.exists_boxRegion hc ho sub
  obtain ⟨G,cuts,_⟩ := Submission.Lib.CubicalNeighborhood.boxRegion_cuts B r
  exact ⟨_,cmp,⟨G,fun A hA x hx y hy => cuts x hx y (fun L hL => hy L (hA hL))⟩,hin,hout⟩

private theorem oscillation_cuts {D : Set R3} (hc : IsCompact D) (f : R3 → R3)
    (cf : Continuous f) {r : ℝ} (hr : 0 < r) :
    ∃ G : Finset (R3 →ᵃ[ℝ] ℝ), ∀ A : Arrangement, G ⊆ A.forms → ∀ x ∈ D,
      ∃ z, MapsTo f (Dc A x) (ball z r) := by
  classical
  have patch (i : D) : ∃ P : Set R3, HasCutPlanes P ∧ i.val ∈ interior P ∧
      MapsTo f P (ball (f i.val) r) := by
    let U := f ⁻¹' ball (f i.val) r
    have op : IsOpen U := isOpen_ball.preimage cf
    have belongs : i.val ∈ U := by
      change dist (f i.val) (f i.val) < r
      simpa using hr
    obtain ⟨P,_,hp,inside,sub⟩ := polyhedral_neighborhood isCompact_singleton op
      (singleton_subset_iff.mpr belongs)
    exact ⟨P,hp,inside (mem_singleton _),sub⟩
  choose P hp hin hout using patch
  obtain ⟨S,hS⟩ := hc.elim_nhds_subcover' (fun x hx => P ⟨x,hx⟩)
    (fun x hx => mem_interior_iff_mem_nhds.mp (hin ⟨x,hx⟩))
  obtain ⟨G,fit⟩ := HasCutPlanes.finite_family (fun i : S => P i.val) (fun i => hp i.val)
  refine ⟨G,fun A hA x hx => ?_⟩
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (hS hx)
  exact ⟨f i.val,fun _ hy => hout i (fit A hA ⟨i,hi⟩ x mem hy)⟩

/-- A compact set of finite-affine germs supplies one family of formulas on
the whole mark. -/
theorem formulas_of_compact_germs {C : Set R3} {f : R3 → R3} (hc : IsCompact C)
    (h : ∀ x ∈ C, Germ f x) :
    ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ C, ∃ L ∈ F, f x = L x := by
  classical
  choose G hG using fun i : C => h i.val i.property
  obtain ⟨S,hS⟩ := hc.elim_nhds_subcover' (fun x hx => {y | ∃ L ∈ G ⟨x,hx⟩, f y = L y})
    (fun x hx => hG ⟨x,hx⟩)
  refine ⟨S.biUnion G,fun x hx => ?_⟩
  obtain ⟨i,hi,L,hL,eq⟩ := mem_iUnion₂.mp (hS hx)
  exact ⟨L,Finset.mem_biUnion.mpr ⟨i,hi,hL⟩,eq⟩

/-- Refine the domain by both oscillation boxes and the affine comparisons on
a fixed patch. The patch becomes a subcomplex, and the homeomorphism is affine
on each face of that subcomplex. -/
theorem relative_mesh {D C : Set R3} (hd : IsCompact D) (cuts : HasCutPlanes D)
    (hc : IsCompact C) (f : R3 → R3) (cf : Continuous f) (good : ∀ x ∈ C, Germ f x)
    {r : ℝ} (hr : 0 < r) :
    ∃ (P : Set R3) (K J : SimplicialComplex ℝ R3), IsCompact P ∧ C ⊆ interior P ∧
      K.faces.Finite ∧ K.space = D ∧ J ≤ K ∧ J.space = D ∩ P ∧
      (∀ s ∈ J.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3))) ∧
      ∀ s ∈ K.faces, ∃ z, MapsTo f (convexHull ℝ (s : Set R3)) (ball z r) := by
  classical
  obtain ⟨P,cp,hp,original,pg⟩ := polyhedral_neighborhood hc (isOpen_germ f) good
  obtain ⟨F,sel⟩ := formulas_of_compact_germs cp (fun _ hx => pg hx)
  obtain ⟨small,osc⟩ := oscillation_cuts hd f cf hr
  obtain ⟨split,ties⟩ := selection_planes F
  obtain ⟨dc,dcuts⟩ := cuts
  obtain ⟨pc,pcuts⟩ := hp
  let A := ofForms ((dc ∪ pc) ∪ (split ∪ small))
  have inc {G : Finset (R3 →ᵃ[ℝ] ℝ)} (sub : G ⊆ (dc ∪ pc) ∪ (split ∪ small)) : G ⊆ A.forms :=
    fun _ hx => mem_ofForms (sub hx)
  have hD := dcuts A (inc (Finset.subset_union_left.trans Finset.subset_union_left))
  have hP := pcuts A (inc (Finset.subset_union_right.trans Finset.subset_union_left))
  have ht := ties A (inc (Finset.subset_union_left.trans Finset.subset_union_right))
  have ho := osc A (inc (Finset.subset_union_right.trans Finset.subset_union_right))
  let K := complex A D
  let J := complex A (D ∩ P)
  have incl : J ≤ K := by
    intro s hs
    obtain ⟨x,hx,sub⟩ := hs.2.2
    exact ⟨hs.1,hs.2.1,x,hx.1,sub⟩
  refine ⟨P,K,J,cp,original,faces_finite A D,space_eq_of_cells hd.isBounded hD,incl,
    space_eq_of_cells (hd.isBounded.subset inter_subset_left) (hD.inter hP),?_,?_⟩
  · intro s hs
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face (T := A) (V := D ∩ P) hs
    obtain ⟨L,_,eq⟩ := formula_on_selection_cell cp.isClosed f cf.continuousOn F sel A hP ht x hx.2
    exact ⟨L,eq.mono sub⟩
  · intro s hs
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face (T := A) (V := D) hs
    obtain ⟨z,ok⟩ := ho x hx
    exact ⟨z,ok.mono_left sub⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
