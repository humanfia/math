import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.IntrinsicCap
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PlanarDisk.BoundaryMarking
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory
open Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights
open Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas trianglePolygon trianglePolygon_region)
open LeanEval.Topology.ClassificationOfSurfaces.Moise (IntrinsicTwoComplex)
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn

abbrev PlanarModels := ∀ (K : IntrinsicTwoComplex) (u : K.realization → DiskPlane),
  Continuous u → Injective u → ∃ (T : Set DiskPlane) (m : T ≃ₜ K.realization),
    IsCompact T ∧ ChartFormulas m ∧ ChartFormulas m.symm

/-- Barycentric coordinates on a lifted sheet complex have finitely many
inverse affine formulas in the physical projection, even at repeated images. -/
theorem IntrinsicSheetDisk.backward {Y : Type} [TopologicalSpace Y] {q : Y → R3} {P : Set Y}
    (I : IntrinsicSheetDisk q P) :
    ∃ F : Finset (R3 →ᵃ[ℝ] (I.mesh.Vertex → ℝ)), ∀ y : P, ∃ A ∈ F, (I.chart.symm y).val = A (q y.val) := by
  classical
  choose A undo using fun s : I.mesh.faces => affine_inverse_on_face (I.independent s.val s.property)
  refine ⟨Finset.univ.image A,fun y => ?_⟩
  let w := I.chart.symm y
  obtain ⟨s,hs,ws⟩ := w.property.2
  let i : I.mesh.faces := ⟨s,hs⟩
  refine ⟨A i,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
  have coord : q y.val = evaluate I.pos w.val := (congrArg (fun z : P => q z.val) (I.chart.apply_symm_apply y)).symm.trans (I.coordinates w)
  exact (undo i w.val ⟨w.property.1,ws⟩).symm.trans (congrArg (A i) coord.symm)

/-- Repair a marked topological parametrization of a physically triangulated
disk. The ambient coordinate projection is only required to separate points
on an individual simplex. -/
theorem IntrinsicSheetDisk.mark_triangle (models : PlanarModels) {Y : Type} [TopologicalSpace Y]
    {q : Y → R3} {P : Set Y} (I : IntrinsicSheetDisk q P) (b : AffineBasis (Fin 3) ℝ DiskPlane)
    (d : convexHull ℝ (range b) ≃ₜ P) (F : Finset (DiskPlane →ᵃ[ℝ] R3))
    (mark : ∀ x : convexHull ℝ (range b), x.val ∈ frontier (convexHull ℝ (range b)) → ∃ A ∈ F, q (d x).val = A x.val) :
    ∃ p : convexHull ℝ (range b) ≃ₜ P, (∀ x, x.val ∈ frontier (convexHull ℝ (range b)) → p x = d x) ∧
      ∃ G : Finset (DiskPlane →ᵃ[ℝ] R3), ∀ x, ∃ A ∈ G, q (p x).val = A x.val := by
  classical
  let C := convexHull ℝ (range b)
  let a := d.trans I.chart.symm
  let u (x : I.mesh.realization) := (a.symm x).val
  obtain ⟨T,m,ct,mf,mi⟩ := models I.mesh u (continuous_subtype_val.comp a.symm.continuous) (Subtype.val_injective.comp a.symm.injective)
  obtain ⟨B,form⟩ := I.backward
  let J := trianglePolygon b
  have jc : J.closedRegion = C := trianglePolygon_region b
  let k := (Homeomorph.setCongr jc).trans a
  have weights (x : J.closedRegion) (hx : x.val ∈ J.carrier) :
      ∃ L ∈ Finset.image₂ AffineMap.comp B F, (k x).val = L x.val := by
    let y : C := (Homeomorph.setCongr jc) x
    have yr : y.val ∈ frontier C := (J.frontier_closedRegion.symm.trans (congrArg frontier jc)) ▸ hx
    obtain ⟨A,hA,eq⟩ := mark y yr
    obtain ⟨G,hG,read⟩ := form (d y)
    exact ⟨G.comp A,Finset.mem_image₂.mpr ⟨G,hG,A,hA,rfl⟩,read.trans (congrArg G eq)⟩
  obtain ⟨z,fixed,⟨G,pieces⟩,_⟩ := DiskModel.mark_spatial_chart J ct k m mf mi _ weights
  let k' := (Homeomorph.setCongr jc.symm).trans z
  refine ⟨k'.trans I.chart,?_,Finset.image ((evaluate I.pos).toAffineMap.comp ·) G,?_⟩
  · intro x hx
    let y : J.closedRegion := (Homeomorph.setCongr jc.symm) x
    have yr : y.val ∈ J.carrier := (J.frontier_closedRegion.symm.trans (congrArg frontier jc)).symm ▸ hx
    have eq : k' x = I.chart.symm (d x) := Subtype.ext (fixed y yr)
    exact (congrArg I.chart eq).trans (I.chart.apply_symm_apply _)
  · intro x
    obtain ⟨A,hA,e⟩ := pieces ((Homeomorph.setCongr jc.symm) x)
    exact ⟨(evaluate I.pos).toAffineMap.comp A,Finset.mem_image_of_mem _ hA,(I.coordinates (k' x)).trans (congrArg (evaluate I.pos) e)⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
