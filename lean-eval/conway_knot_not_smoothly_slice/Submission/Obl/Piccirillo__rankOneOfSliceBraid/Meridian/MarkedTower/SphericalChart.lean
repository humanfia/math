-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/SphericalChart.lean.
-- Adapted from o150/x0392 at 715ed45, SphericalChart.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PlanarFilling
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

open Set Function Topology Metric LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (open_range_disk)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

noncomputable section

abbrev RimSphere := sphere (0 : R3) 1

local instance : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Stereographic coordinates with a specified omitted point. -/
def punctured_sphere_chart (n : RimSphere) : ({n}ᶜ : Set RimSphere) ≃ₜ Plane :=
  (Homeomorph.setCongr (stereographic'_source (n := 2) n).symm).trans
    ((stereographic' 2 n).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := 2) n)).trans (Homeomorph.Set.univ Plane)))

/-- A polygon embedded in the sphere leaves a point available for a plane chart. -/
theorem pole_outside_polygon (J : PolygonalCircle) (f : C(J.carrier,RimSphere))
    (hi : Injective f) : ∃ p, p ∉ range f := by
  classical
  by_contra! onto
  let _ : CompactSpace J.carrier := isCompact_iff_compactSpace.mp J.isCompact_carrier
  let e := Equiv.ofBijective f ⟨hi,onto⟩
  let h : J.carrier ≃ₜ RimSphere :=
    (show Continuous e from f.continuous).homeoOfEquivCompactToT2
  let n := f ⟨J.vertex 0,J.vertex_mem_carrier 0⟩
  let k := (punctured_sphere_chart n).symm
  let V := (univ : Set Plane)
  let a (x : V) : Plane := (h.symm (k x.val).val).val
  have ca : Continuous a := continuous_subtype_val.comp (h.symm.continuous.comp
    (continuous_subtype_val.comp (k.continuous.comp continuous_subtype_val)))
  have ia : Injective a := Subtype.val_injective.comp (h.symm.injective.comp
    (Subtype.val_injective.comp (k.injective.comp Subtype.val_injective)))
  have op := open_range_disk (M := Plane) isOpen_univ a ca ia
  have sub : range a ⊆ J.carrier := by rintro _ ⟨x,rfl⟩; exact (h.symm (k x.val).val).property
  have imp := interior_maximal sub op
  rw [J.interior_carrier] at imp
  exact imp (mem_range_self (⟨0,mem_univ _⟩ : V))

/-- Transfer a planar extension of the marked polygon to a sphere chart
which agrees with the entire given rim parametrization. -/
theorem sphere_chart_of_planar_extension {M : Type*} [TopologicalSpace M]
    (s : M ≃ₜ RimSphere) (J : PolygonalCircle) (f : C(J.carrier,M)) (fi : Injective f)
    (extend : ∀ g : C(J.carrier,Plane), Injective g →
      ∃ h : Plane ≃ₜ Plane, ∀ x : J.carrier, h x.val = g x) :
    ∃ k : C(Plane,M), IsOpenEmbedding k ∧ ∀ x : J.carrier, k x.val = f x := by
  let v := (s : C(M,RimSphere)).comp f
  obtain ⟨p,hp⟩ := pole_outside_polygon J v (s.injective.comp fi)
  let c := punctured_sphere_chart p
  have off (x : J.carrier) : v x ∈ ({p}ᶜ : Set RimSphere) :=
    fun he => hp ⟨x,he⟩
  let w : C(J.carrier,({p}ᶜ : Set RimSphere)) := ⟨fun x => ⟨v x,off x⟩,v.continuous.subtype_mk _⟩
  let g := (c : C(_,Plane)).comp w
  have gi : Injective g := c.injective.comp (fun x y eq =>
    fi (s.injective (congrArg Subtype.val eq)))
  obtain ⟨h,hh⟩ := extend g gi
  let k := (s.symm : C(RimSphere,M)).comp ((ContinuousMap.subtypeVal _).comp
    ((h.trans c.symm) : C(Plane,({p}ᶜ : Set RimSphere))))
  refine ⟨k,s.symm.isOpenEmbedding.comp (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    (h.trans c.symm).isOpenEmbedding),fun x => ?_⟩
  change s.symm (c.symm (h x.val)).val = f x
  rw [hh]
  change s.symm (c.symm (c (w x))).val = f x
  rw [c.symm_apply_apply]
  exact s.symm_apply_apply _

/-- Under an open embedding the frontier of a compact polygonal disk is
the image of its prescribed polygon, also in the full target surface. -/
theorem frontier_of_open_polygon_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    (J : PolygonalCircle) {f : Plane → M} (e : IsOpenEmbedding f) :
    frontier (f '' J.closedRegion) = f '' J.carrier := by
  have cl := (J.isCompact_closedRegion.image e.continuous).isClosed
  have pre := e.isOpenMap.preimage_frontier_eq_frontier_preimage e.continuous (f '' J.closedRegion)
  rw [preimage_image_eq _ e.injective,J.frontier_closedRegion] at pre
  ext x
  constructor
  · intro hx
    obtain ⟨z,_,rfl⟩ := cl.frontier_subset hx
    exact ⟨z,pre ▸ hx,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact (pre.ge hz : z ∈ f ⁻¹' frontier (f '' J.closedRegion))

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
