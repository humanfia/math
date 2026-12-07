-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/LiftedSelection.lean.
-- Adapted from o150/x0392 at 715ed45, LiftedSelection.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SelectionMesh
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.AdaptedNeighborhood

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (mesh_for_selection)
open Set Function Geometry Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- Every lift of a physically finite-affine map from a compact polyhedral
set is a finite union of lifted polyhedral sheets. -/
theorem lifted_sheets_of_selection_image {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) {W : Set R3}
    (cw : IsCompact W) (cut : HasCutPlanes W) (g : W → Y) (cg : Continuous g)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (select : ∀ z : W, ∃ L ∈ F, q (g z) = L z.val) :
    HasSheetPresentation q (range g) := by
  classical
  rcases W.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · subst W
    refine ⟨0,Fin.elim0,?_⟩
    simp only [iUnion_of_empty]
    exact (Set.range_eq_empty_iff.mpr inferInstance).symm
  let f (x : R3) := if h : x ∈ W then g ⟨x,h⟩ else g ⟨p,hp⟩
  have onW (x : W) : f x.val = g x := by simp [f,x.property]
  have cf : ContinuousOn f W := continuousOn_iff_continuous_domRestrict.mpr
    (cg.congr fun x => (onW x).symm)
  have cq := hq.continuous.comp_continuousOn cf
  obtain ⟨K,finite,space,_,form⟩ := mesh_for_selection cw cut hp (q ∘ f) cq F
    (fun x h => by simpa only [Function.comp_apply,onW ⟨x,h⟩] using select ⟨x,h⟩)
  have inside (s : K.faces) : convexHull ℝ (s.val : Set R3) ⊆ W :=
    space ▸ K.convexHull_subset_space s.property
  have piece (s : K.faces) : ∃ P : PolyhedralSheet q,
      P.image = f '' convexHull ℝ (s.val : Set R3) := by
    obtain ⟨L,_,eq⟩ := form _ s.property
    exact polyhedral_sheet_of_affine_lift hq _ f (cf.mono (inside s)) L eq
  choose P setP using piece
  let _ : Fintype K.faces := finite.fintype
  let e := (Fintype.equivFin K.faces).symm
  refine ⟨_,fun j => P (e j),(e.surjective.iUnion_comp (fun s => (P s).image)).trans ?_⟩
  ext y
  constructor
  · intro h
    obtain ⟨s,hs⟩ := mem_iUnion.mp h
    obtain ⟨x,hx,eq⟩ := setP s ▸ hs
    exact ⟨⟨x,inside s hx⟩,(onW _).symm.trans eq⟩
  · rintro ⟨z,rfl⟩
    have inK : z.val ∈ K.space := by rw [space]; exact z.property
    obtain ⟨s,hs,hz⟩ := K.mem_space_iff.mp inK
    apply mem_iUnion.mpr
    refine ⟨⟨s,hs⟩,?_⟩
    rw [setP]
    exact ⟨z.val,hz,onW z⟩

/-- A planar source may be tested for polyhedrality in any affine embedding
into three-space supplied with a left inverse. -/
theorem lifted_sheets_on_affine_plane {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocalHomeomorph q) (ι : E →ᵃ[ℝ] R3) (π : R3 →ᵃ[ℝ] E) (left : LeftInverse π ι)
    {V : Set E} (compact : IsCompact V) (cut : HasCutPlanes (ι '' V)) (g : C(V,Y))
    (F : Finset (E →ᵃ[ℝ] R3)) (form : ∀ x : V, ∃ L ∈ F, q (g x) = L x.val) :
    HasSheetPresentation q (range g) := by
  classical
  let W := ι '' V
  have projects (z : W) : π z.val ∈ V := by
    obtain ⟨x,hx,eq⟩ := z.property
    rw [← eq,left x]
    exact hx
  let p : C(W,V) := ⟨fun z => ⟨π z.val,projects z⟩,
    (π.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
  have onto : Surjective p := fun x => ⟨⟨ι x.val,mem_image_of_mem ι x.property⟩,Subtype.ext (left x.val)⟩
  have covered := lifted_sheets_of_selection_image hq (compact.image ι.continuous_of_finiteDimensional)
    cut (g ∘ p) (g.continuous.comp p.continuous) (F.image (fun L => L.comp π)) (fun z => by
      obtain ⟨L,hL,eq⟩ := form (p z)
      exact ⟨L.comp π,Finset.mem_image_of_mem _ hL,eq⟩)
  rwa [onto.range_comp] at covered

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
