-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/LiftedSheetDisk.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/LiftedSheetDisk.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/LiftedSheetDisk.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.LiftedCapModel
import Submission.Lib.LiftedPolyhedra

open Set Function Geometry Topology LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel

open Submission.Lib.LiftedPolyhedra
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.MarkedWeights

/-- Each direction of the disk chart has finitely many affine formulas in
physical coordinates. The map itself takes values in the covering space. -/
structure PhysicalDiskFormulas {Y : Type*} [TopologicalSpace Y] (q : Y → R3)
    {D : Set Plane} {B : Set Y} (d : D ≃ₜ B) : Prop where
  forward : ∃ F : Finset (Plane →ᵃ[ℝ] R3), ∀ x : D, ∃ A ∈ F, q (d x).val = A x.val
  inverse : ∃ F : Finset (R3 →ᵃ[ℝ] Plane), ∀ y : B, ∃ A ∈ F, (d.symm y).val = A (q y.val)

private theorem planar_disk_thin {Y : Type*} [TopologicalSpace Y] {q : Y → R3}
    (hq : IsLocalHomeomorph q) {C : Set Plane} {B : Set Y} (e : C ≃ₜ B) : interior B = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨y,hy⟩
  obtain ⟨c,hc,_⟩ := hq y
  let P := interior B ∩ c.source
  let O := c '' P
  have op : IsOpen O := c.isOpen_image_of_subset_source (isOpen_interior.inter c.open_source) inter_subset_right
  have hit : c y ∈ O := mem_image_of_mem _ ⟨hy,hc⟩
  have target {u : R3} (hu : u ∈ O) : u ∈ c.target := by
    obtain ⟨v,hv,rfl⟩ := hu
    exact c.map_source hv.2
  have back {u : R3} (hu : u ∈ O) : c.symm u ∈ P := by
    obtain ⟨v,hv,rfl⟩ := hu
    rwa [c.left_inv hv.2]
  let j (u : O) : B := ⟨c.symm u.val,interior_subset (back u.property).1⟩
  have cj : Continuous j := (c.continuousOn_symm.comp_continuous continuous_subtype_val
    (fun u : O => target u.property)).subtype_mk _
  have ij : Injective j := fun u v eq => Subtype.ext (c.symm.injOn (target u.property)
    (target v.property) (congrArg (fun b : B => b.val) eq))
  have empty := DiskTriangles.empty_interior_of_plane_embedding (Subtype.val ∘ e.symm ∘ j)
    (continuous_subtype_val.comp (e.symm.continuous.comp cj)) (Subtype.val_injective.comp (e.symm.injective.comp ij))
  exact empty.subset (op.interior_eq.symm ▸ hit)

private theorem repair_lifted_cells {Y ι : Type} [TopologicalSpace Y] [T2Space Y] [Fintype ι]
    {q : Y → R3} {T : SimplicialComplex ℝ R3} (K : LiftedCells q T ι)
    (hq : IsLocalHomeomorph q) (J : PolygonalCircle) (e : J.closedRegion ≃ₜ K.space)
    (F : Finset (Plane →ᵃ[ℝ] R3))
    (forms : ∀ x : J.closedRegion, x.val ∈ J.carrier → ∃ A ∈ F, q (e x).val = A x.val) :
    ∃ d : J.closedRegion ≃ₜ K.space, (∀ x : J.closedRegion, x.val ∈ J.carrier → d x = e x) ∧
      PhysicalDiskFormulas q d := by
  classical
  let : Fintype K.vertices := K.finite_vertices.fintype
  have bound (s) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨i,rfl⟩ := K.in_faces.mp hs
    exact LiftedCells.card_le_three_of_thin K hq (planar_disk_thin hq e) i
  obtain ⟨r,project,_⟩ := K.realization hq.isLocallyInjective
  choose L getL using fun i => affine_inverse_on_face (K.independent i)
  let G := Finset.univ.image L
  have inverse (z : K.space) : ∃ A ∈ G, (r.symm z).val = A (q z.val) := by
    obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp (r.symm z).property
    obtain ⟨i,rfl⟩ := K.in_faces.mp hs
    refine ⟨L i,Finset.mem_image_of_mem L (Finset.mem_univ i),?_⟩
    have value := project (r.symm z)
    rw [r.apply_symm_apply] at value
    rw [value,getL i _ ws]
  let p := e.trans r.symm
  obtain ⟨d,fixed,⟨A,hA⟩,⟨I,hI⟩⟩ := marked_weight_chart K.faces bound J p
    (Finset.image₂ AffineMap.comp G F) (fun x hx => by
      obtain ⟨g,hg,eg⟩ := inverse (e x)
      obtain ⟨f,hf,ef⟩ := forms x hx
      exact ⟨g.comp f,Finset.mem_image₂.mpr ⟨g,hg,f,hf,rfl⟩,eg.trans (congrArg g ef)⟩)
  refine ⟨d.trans r,fun x hx => ?_,⟨?_,?_⟩⟩
  · change r (d x) = e x
    rw [fixed x hx]
    exact r.apply_symm_apply _
  · let E := (evaluate K.pos).toAffineMap
    refine ⟨A.image (fun f => E.comp f),fun x => ?_⟩
    obtain ⟨a,ha,ea⟩ := hA x
    exact ⟨E.comp a,Finset.mem_image_of_mem _ ha,(project _).trans (congrArg E ea)⟩
  · refine ⟨Finset.image₂ AffineMap.comp I G,fun y => ?_⟩
    obtain ⟨i,hi,ei⟩ := hI (r.symm y)
    obtain ⟨g,hg,eg⟩ := inverse y
    exact ⟨i.comp g,Finset.mem_image₂.mpr ⟨i,hi,g,hg,rfl⟩,ei.trans (congrArg i eg)⟩

/-- An embedded topological disk upstairs that is a finite union of lifted
polyhedral sheets has a physically PL chart with any prescribed polygonal
rim, even when distinct points of the disk have the same projection. -/
theorem marked_sheet_disk {Y ι : Type} [TopologicalSpace Y] [T2Space Y] [Finite ι]
    {q : Y → R3} (hq : IsLocalHomeomorph q) (P : ι → Submission.Lib.LiftedPolyhedra.PolyhedralSheet q)
    {B : Set Y} (cover : (⋃ i, (P i).image) = B) (J : PolygonalCircle) :
    ∀ (e : J.closedRegion ≃ₜ B) (F : Finset (Plane →ᵃ[ℝ] R3)),
      (∀ x : J.closedRegion, x.val ∈ J.carrier → ∃ A ∈ F, q (e x).val = A x.val) →
      ∃ d : J.closedRegion ≃ₜ B, (∀ x : J.closedRegion, x.val ∈ J.carrier → d x = e x) ∧
        PhysicalDiskFormulas q d := by
  classical
  let S := P
  obtain ⟨G,hG⟩ := HasCutPlanes.finite_family (fun i => (S i).base) (fun i => (S i).cuts)
  let A := ofForms G
  have fit := hG A (fun _ hx => mem_ofForms hx)
  let K := PolyhedralSheet.triangulate S A fit
  let : Fintype ι := Fintype.ofFinite _
  let familyFinite (i : ι) : Fintype (complex A (S i).base).faces := (faces_finite ..).fintype
  let : Fintype (PolyhedralSheet.SimplexIndex S A) := inferInstanceAs (Fintype (Σ i : ι, (complex A (S i).base).faces))
  have fs : K.space = B := (PolyhedralSheet.triangulate_space S A fit).trans cover
  rw [← fs]
  exact repair_lifted_cells K hq J

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
