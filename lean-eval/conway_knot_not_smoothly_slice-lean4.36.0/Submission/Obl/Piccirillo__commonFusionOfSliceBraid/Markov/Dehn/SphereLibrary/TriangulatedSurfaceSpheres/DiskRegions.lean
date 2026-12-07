-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/DiskRegions.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceDomain
import LeanPool.ClassificationOfSurfaces.DiskSquare

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology Metric
open LeanEval.Topology.ClassificationOfSurfaces

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

noncomputable abbrev ModelDisk := closedBall (0 : ℂ) 1

/-- A closed disk embedded as a subset of the ambient space. -/
def IsDiskRegion {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  Nonempty (ModelDisk ≃ₜ A)

namespace DiskRegions

def rim (z : Circle) : ModelDisk := ⟨(z:ℂ),z.property.le⟩

theorem continuous_rim : Continuous rim := continuous_subtype_val.subtype_mk _

theorem injective_rim : Injective rim := fun _ _ h => Circle.ext (congrArg (fun z : ModelDisk => z.val) h)

private noncomputable abbrev complexPlaneChart :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) ℂ :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := ℂ)
    (by simp)).toHomeomorph.chartedSpace

private def inside (z : ball (0 : ℂ) 1) : ModelDisk := ⟨z.val,ball_subset_closedBall z.property⟩

private theorem dense_inside (z : ModelDisk) : z ∈ closure (range inside) := by
  rw [closure_subtype]
  have h : Subtype.val '' range inside = ball (0 : ℂ) 1 := by
    ext x
    constructor
    · rintro ⟨y,⟨t,rfl⟩,eq⟩
      exact eq ▸ t.property
    · intro hx
      exact ⟨inside ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  rw [h,closure_ball 0 one_ne_zero]
  exact z.property

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {A B : Set X}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
theorem isClosed_region (e : ModelDisk ≃ₜ A) : IsClosed A := by
  have hc : CompactSpace A := e.compactSpace
  exact isCompact_iff_compactSpace.mpr hc |>.isClosed

omit [T2Space X] in
private theorem inner_iff [PlaneFacts] (e : ModelDisk ≃ₜ A) (z : ModelDisk) :
    (e z).val ∈ interior A ↔ z.val ∈ ball 0 1 := by
  let := complexPlaneChart
  constructor
  · intro h
    let j (x : interior A) : A := ⟨x.val,interior_subset x.property⟩
    let f (x : interior A) : ℂ := (e.symm (j x)).val
    have cj : Continuous j := continuous_subtype_val.subtype_mk _
    have op := open_range_surface isOpen_interior f
      (continuous_subtype_val.comp (e.symm.continuous.comp cj))
      (Subtype.val_injective.comp (e.symm.injective.comp (fun _ _ q => Subtype.ext (congrArg (fun y : A => y.val) q))))
    have sub : range f ⊆ closedBall 0 1 := by rintro _ ⟨x,rfl⟩; exact (e.symm (j x)).property
    have jz : j ⟨(e z).val,h⟩ = e z := Subtype.ext rfl
    have mem : z.val ∈ range f := ⟨⟨(e z).val,h⟩,by simp [f,jz]⟩
    simpa [interior_closedBall _ one_ne_zero] using op.subset_interior_iff.mpr sub mem
  · intro h
    let f (x : ball (0:ℂ) 1) : X := (e (inside x)).val
    have ci : Continuous inside := continuous_subtype_val.subtype_mk _
    have op := open_range_surface isOpen_ball f
      (continuous_subtype_val.comp (e.continuous.comp ci))
      (Subtype.val_injective.comp (e.injective.comp (fun _ _ q => Subtype.ext (congrArg (fun y : ModelDisk => y.val) q))))
    apply op.subset_interior_iff.mpr (show range f ⊆ A by rintro _ ⟨x,rfl⟩; exact (e _).property)
    exact ⟨⟨z.val,h⟩,rfl⟩

/-- The interior of an embedded disk is dense in the disk. -/
theorem closure_interior [PlaneFacts] (e : ModelDisk ≃ₜ A) : closure (interior A) = A := by
  refine Subset.antisymm (closure_minimal interior_subset (isClosed_region e)) ?_
  intro x hx
  let f (z : ModelDisk) : X := (e z).val
  have cf : Continuous f := continuous_subtype_val.comp e.continuous
  have sub : range inside ⊆ f ⁻¹' closure (interior A) := by
    rintro _ ⟨t,rfl⟩
    exact subset_closure ((inner_iff e _).mpr t.property)
  have closed : IsClosed (f ⁻¹' closure (interior A)) := isClosed_closure.preimage cf
  have h := closure_minimal sub closed (dense_inside (e.symm ⟨x,hx⟩))
  change (e (e.symm ⟨x,hx⟩)).val ∈ closure (interior A) at h
  simpa only [Homeomorph.apply_symm_apply] using h

/-- The parametrized rim of an embedded disk is exactly its ambient frontier. -/
theorem rim_range [PlaneFacts] (e : ModelDisk ≃ₜ A) :
    range (fun z : Circle => (e (rim z)).val) = frontier A := by
  rw [frontier,(isClosed_region e).closure_eq]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨(e _).property,fun h => ?_⟩
    have lt := (inner_iff e _).mp h
    exact lt.ne (show dist (z:ℂ) 0 = 1 from z.property)
  · rintro ⟨hx,hn⟩
    let z := e.symm ⟨x,hx⟩
    have hz : (e z).val = x := congrArg Subtype.val (e.apply_symm_apply _)
    have out : z.val ∉ ball 0 1 := fun h => hn (hz ▸ (inner_iff e z).mpr h)
    let w : Circle := ⟨z.val,le_antisymm z.property (le_of_not_gt out)⟩
    exact ⟨w,hz⟩

/-- The boundary identification keeps the disk parametrization pointwise. -/
theorem parametrized_frontier [PlaneFacts] (e : ModelDisk ≃ₜ A) :
    ∃ b : Circle ≃ₜ frontier A, ∀ z, (b z).val = (e (rim z)).val := by
  let f (z : Circle) : X := (e (rim z)).val
  have emb := (continuous_subtype_val.comp (e.continuous.comp continuous_rim)).isClosedEmbedding
    (Subtype.val_injective.comp (e.injective.comp injective_rim))
  exact ⟨emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (rim_range e)),fun _ => rfl⟩

omit [T2Space X] in
theorem empty_interior_of_arc [PlaneFacts] (e : unitInterval ≃ₜ A) : interior A = ∅ := by
  let := pair_plane_chart
  let j (x : interior A) : A := ⟨x.val,interior_subset x.property⟩
  let f (x : interior A) : ℝ × ℝ := ((e.symm (j x) : ℝ),0)
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have cf : Continuous f := (continuous_subtype_val.comp (e.symm.continuous.comp cj)).prodMk continuous_const
  have jf : Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun y : A => y.val) (e.symm.injective (Subtype.ext (congrArg Prod.fst h))))
  have op := open_range_surface isOpen_interior f cf jf
  have sub : range f ⊆ (univ : Set ℝ) ×ˢ {(0:ℝ)} := by rintro _ ⟨x,rfl⟩; exact ⟨trivial,rfl⟩
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨x,hx⟩
  have h := op.subset_interior_iff.mpr sub (mem_range_self (f := f) ⟨x,hx⟩)
  simp [interior_prod_eq] at h

theorem inter_subset_frontier [PlaneFacts] (b : ModelDisk ≃ₜ B)
    (empty : interior (A ∩ B) = ∅) : A ∩ B ⊆ frontier A := by
  rw [interior_inter] at empty
  intro x hx
  refine ⟨subset_closure hx.1,fun hi => ?_⟩
  have hm : x ∈ interior A ∩ closure (interior B) := ⟨hi,by rw [closure_interior b]; exact hx.2⟩
  have h := isOpen_interior.inter_closure hm
  simp [empty] at h

end DiskRegions
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
