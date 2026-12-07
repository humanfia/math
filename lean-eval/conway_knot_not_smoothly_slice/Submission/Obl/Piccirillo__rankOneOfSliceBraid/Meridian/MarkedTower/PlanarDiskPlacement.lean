-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PlanarDiskPlacement.lean.
-- Adapted from o150/x0392 at 715ed45, PlanarDiskPlacement.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.ProperPlacement
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SelectionMesh
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.MarkedPolygons

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (mesh_for_selection)
open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions (HasCutPlanes)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (SlicePlane)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

open CrossingDiagram (planeDomain lift_plane_point)

/-- A relative general-position disk in the parameters of its original
planar domain. The mesh and the two physical sheets of each crossing remain
available for constructing the signed tubes. -/
structure PlacedProjection {E Y : Type*} [TopologicalSpace E] (D : Set SlicePlane) (π : E → Y) (r : Y → R3) where
  mesh : SimplicialComplex ℝ R3
  finite : mesh.faces.Finite
  coords : PlanarCoordinates mesh
  domain : planeDomain coords = D
  upstairs : R3 → E
  continuous : ContinuousOn upstairs mesh.space
  injective : InjOn upstairs mesh.space
  diagram : PairedDiagram coords (π ∘ upstairs) r

namespace PlacedProjection

variable {D : Set SlicePlane} {E Y : Type*} [TopologicalSpace E] {π : E → Y} {r : Y → R3}
    (N : PlacedProjection D π r)

def disk : SlicePlane → E := N.upstairs ∘ N.coords.lift

theorem into_mesh {x : SlicePlane} (hx : x ∈ D) : N.coords.lift x ∈ N.mesh.space :=
  (lift_plane_point N.coords ⟨x,N.domain.symm ▸ hx⟩).1

theorem continuous_disk : ContinuousOn N.disk D := N.continuous.comp
  N.coords.lift.continuous_of_finiteDimensional.continuousOn (fun _ hx => N.into_mesh hx)

theorem injective_disk : InjOn N.disk D := by
  intro x hx y hy eq
  have h := N.injective (N.into_mesh hx) (N.into_mesh hy) eq
  exact (lift_plane_point N.coords ⟨x,N.domain.symm ▸ hx⟩).2.symm.trans
    ((congrArg N.coords.project h).trans (lift_plane_point N.coords ⟨y,N.domain.symm ▸ hy⟩).2)

theorem data (cv : Convex ℝ D) (reg : closure (interior D) = D) :
    Nonempty (MarkedPolygons D (π ∘ N.disk)) := by
  have c' := N.domain.symm ▸ cv
  have reg' : closure (interior (planeDomain N.coords)) = planeDomain N.coords := by rw [N.domain,reg]
  have h := N.diagram.marked_polygons N.finite reg' c'
  exact (congrArg (fun S => Nonempty (MarkedPolygons S (π ∘ N.disk))) N.domain).mp h

theorem physical_formulas : ∃ F : Finset (SlicePlane →ᵃ[ℝ] R3), ∀ x ∈ D, ∃ L ∈ F, r (π (N.disk x)) = L x := by
  classical
  let := N.finite.fintype
  choose A hA using fun s : N.mesh.faces => N.diagram.faces.affine s.val s.2
  refine ⟨Finset.univ.image (fun s : N.mesh.faces => (A s).comp N.coords.lift),fun x hx => ?_⟩
  obtain ⟨s,hs,hx⟩ := N.mesh.mem_space_iff.mp (N.into_mesh hx)
  exact ⟨(A ⟨s,hs⟩).comp N.coords.lift,Finset.mem_image_of_mem _ (Finset.mem_univ (⟨s,hs⟩ : N.mesh.faces)),hA ⟨s,hs⟩ hx⟩

end PlacedProjection

/-- Starting from just a continuous embedded disk selecting finitely many
physical affine maps, choose the mesh, protect its rim and place its projection
in transverse position. The disk stays inside the prescribed open side away
from the rim, and the original rim parametrization holds on an open collar. -/
theorem place_planar_disk {E Y : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [T2Space Y] (π : E → Y) (pLoc : IsLocalHomeomorph π)
    (two : ∀ a b d : E, π a = π b → π a = π d → a = b ∨ a = d ∨ b = d)
    (r : Y → R3) (rLoc : IsLocalHomeomorph r)
    {D : Set SlicePlane} (dc : IsCompact D) (ne : D.Nonempty) (reg : closure (interior D) = D)
    (u : R3 →ᵃ[ℝ] SlicePlane) (v : SlicePlane →ᵃ[ℝ] R3) (left : LeftInverse u v)
    (cuts : HasCutPlanes (v '' D)) (f : C(D,E)) (inj : Injective f)
    (aff : ∃ F : Finset (SlicePlane →ᵃ[ℝ] R3), ∀ x : D, ∃ L ∈ F, r (π (f x)) = L x.val)
    {R : Set SlicePlane} (cr : IsCompact R) (sub : R ⊆ D) (rim : D \ interior D ⊆ R)
    (clean : ∀ x : D, x.val ∈ R → ∀ y : D, π (f x) = π (f y) → x = y)
    {O : Set Y} (op : IsOpen O) (proper : ∀ x : D, x.val ∉ R → π (f x) ∈ O)
    (W : Set (D × E)) (ow : IsOpen W) (within : ∀ x : D, (x,f x) ∈ W) :
    ∃ (N : PlacedProjection D π r) (U : Set SlicePlane), IsOpen U ∧ R ⊆ U ∧
      (∀ x : D, x.val ∈ U → N.disk x.val = f x) ∧
      (∀ x : D, (x,N.disk x.val) ∈ W) ∧ MapsTo (π ∘ N.disk) (D \ R) O := by
  classical
  let S := v '' D
  have compact : IsCompact S := dc.image v.continuous_of_finiteDimensional
  have uS {x : R3} (hx : x ∈ S) : u x ∈ D := by
    obtain ⟨a,ha,rfl⟩ := hx
    rwa [left a]
  have vu {x : R3} (hx : x ∈ S) : v (u x) = x := by
    obtain ⟨a,_,rfl⟩ := hx
    exact congrArg v (left a)
  let point : S → D := fun x => ⟨u x.val,uS x.2⟩
  have cp : Continuous point := (u.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  obtain ⟨b,hb⟩ := ne
  let h := fun x : R3 => if hx : x ∈ S then f (point ⟨x,hx⟩) else f ⟨b,hb⟩
  have ev (x : S) : h x.val = f (point x) := dite_eq_left x.2
  have cf : ContinuousOn h S := continuousOn_iff_continuous_domRestrict.mpr
    ((f.continuous.comp cp).congr (fun x => (ev x).symm))
  have hf (x : D) : h (v x.val) = f x :=
    (ev ⟨v x.val,mem_image_of_mem v x.2⟩).trans (congrArg f (Subtype.ext (left x.val)))
  have hi : InjOn h S := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ eq
    exact congrArg v (congrArg Subtype.val (inj ((hf ⟨a,ha⟩).symm.trans (eq.trans (hf ⟨b,hb⟩)))))
  obtain ⟨F,hF⟩ := aff
  have physical (x) (hx : x ∈ S) : ∃ L ∈ F.image (fun a => a.comp u), (r ∘ π ∘ h) x = L x := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨A,hA,eq⟩ := hF ⟨a,ha⟩
    exact ⟨A.comp u,Finset.mem_image_of_mem _ hA,(congrArg (r ∘ π) (hf ⟨a,ha⟩)).trans
      (eq.trans (congrArg A (left a).symm))⟩
  obtain ⟨K,fin,space,_,pieces⟩ := mesh_for_selection compact cuts (mem_image_of_mem v hb)
    (r ∘ π ∘ h) ((rLoc.continuous.comp pLoc.continuous).comp_continuousOn cf) _ physical
  let c : PlanarCoordinates K := ⟨u,v,fun _ hx => vu (space ▸ hx)⟩
  have domain : c.project '' K.space = D := by
    change u '' K.space = D
    rw [space]
    exact Subset.antisymm (image_subset_iff.mpr (fun _ hx => uS hx)) (fun a ha =>
      ⟨v a,mem_image_of_mem v ha,left a⟩)
  have region : closure (interior (c.project '' K.space)) = c.project '' K.space := by rw [domain,reg]
  have rimR : v '' R ⊆ K.space := space.symm ▸ image_mono sub
  let z (x : K.space) : D := point ⟨x.val,space ▸ x.2⟩
  have cz : Continuous z := (u.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  let W' := (fun y : K.space × E => (z y.1,y.2)) ⁻¹' W
  have ow' : IsOpen W' := ow.preimage ((cz.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨J,g,V,d,fj,space',pr,lf,cg,ig,fit,ov,rv,fixed,pro,⟨dia⟩⟩ :=
    place_proper_mesh π pLoc two r rLoc K fin c region h (space.symm ▸ cf) (space.symm ▸ hi)
      (fun s hs => (pieces s hs).imp (fun _ H => H.2)) (cr.image v.continuous_of_finiteDimensional) rimR
      (fun x hx out => by
        rw [domain] at out
        exact ⟨u x,rim ⟨uS (space ▸ hx),out⟩,vu (space ▸ hx)⟩)
      (fun x hx y hy eq => by
        obtain ⟨a,ha,rfl⟩ := hx
        obtain ⟨b,hb,rfl⟩ := (space.subset hy : y ∈ S)
        exact congrArg v (congrArg Subtype.val (clean ⟨a,sub ha⟩ ha ⟨b,hb⟩
          ((congrArg π (hf ⟨a,sub ha⟩)).symm.trans (eq.trans (congrArg π (hf ⟨b,hb⟩)))))))
      op (fun x hx => by
        obtain ⟨a,ha,rfl⟩ := (space.subset hx.1 : x ∈ S)
        change π (h (v a)) ∈ O
        rw [hf ⟨a,ha⟩]
        exact proper ⟨a,ha⟩ (fun ar => hx.2 (mem_image_of_mem v ar)))
      W' ow' (fun x => by
        change (z x,h x.val) ∈ W
        rw [ev ⟨x.val,space ▸ x.2⟩]
        exact within (z x))
  have result : planeDomain d = D := by
    change d.project '' J.space = D
    rw [pr,space',domain]
  let N : PlacedProjection D π r := ⟨J,fj,d,result,g,space'.symm ▸ cg,space'.symm ▸ ig,dia⟩
  have val (a : SlicePlane) : N.disk a = g (v a) := congrArg g (DFunLike.congr_fun lf a)
  have lift (x : D) : v x.val ∈ K.space := space.symm ▸ mem_image_of_mem v x.2
  refine ⟨N,v ⁻¹' V,ov.preimage v.continuous_of_finiteDimensional,fun x hx => rv (mem_image_of_mem v hx),?_,?_,?_⟩
  · intro x hx
    exact (val x.val).trans ((fixed ⟨lift x,hx⟩).trans (hf x))
  · intro x
    have fit' := fit ⟨v x.val,lift x⟩
    change (z ⟨v x.val,lift x⟩,g (v x.val)) ∈ W at fit'
    have idz : z ⟨v x.val,lift x⟩ = x := Subtype.ext (left x.val)
    rwa [idz,← val] at fit'
  · intro a ha
    change π (N.disk a) ∈ O
    rw [val]
    exact pro ⟨lift ⟨a,ha.1⟩,fun ⟨b,hb,e⟩ => ha.2 (left.injective e ▸ hb)⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
