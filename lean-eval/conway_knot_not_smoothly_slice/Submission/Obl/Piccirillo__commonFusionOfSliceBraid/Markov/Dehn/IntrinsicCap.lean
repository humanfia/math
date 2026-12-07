import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.CapSheets
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.LiftedSurface
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk
import LeanPool.ClassificationOfSurfaces.Moise.IntrinsicComplex

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory
open Lib.PolyhedralRegions Lib.AffineArrangement Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise (IntrinsicTwoComplex)
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary

private theorem no_open_disk_coordinate {X : Type} [TopologicalSpace X] {D : Set DiskPlane}
    (reg : closure (interior D) = D) (e : D ≃ₜ X) (f : X → ℝ) (cf : Continuous f)
    {O : Set X} (op : IsOpen O) (ne : O.Nonempty) : ¬ InjOn f O := by
  intro inj
  obtain ⟨V,ov,Veq⟩ := isOpen_induced_iff.mp (op.preimage e.continuous)
  obtain ⟨x,xo⟩ := ne
  let p := e.symm x
  have xv : p.val ∈ V := by
    change p ∈ Subtype.val ⁻¹' V
    rw [Veq]
    simpa [p] using xo
  have pc : p.val ∈ closure (interior D) := reg.symm ▸ p.property
  obtain ⟨a,av,ad⟩ := mem_closure_iff.mp pc V ov xv
  let U := V ∩ interior D
  let j (z : U) : D := ⟨z.val,interior_subset z.property.2⟩
  have into (z : U) : e (j z) ∈ O := Veq.subset z.property.1
  let b := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × ℝ) (F := DiskPlane)
    (by simp [DiskPlane,Module.finrank_prod])).toHomeomorph
  let g (z : U) := b (f (e (j z)),0)
  have og := Piccirillo__collarTriangulatedRegion.open_range_disk (ov.inter isOpen_interior) g
    (b.continuous.comp ((cf.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))).prodMk continuous_const))
    (fun z w he => Subtype.ext (congrArg (fun y : D => y.val) (e.injective (inj (into z) (into w) (congrArg Prod.fst (b.injective he))))))
  have line : b ⁻¹' range g ⊆ (univ : Set ℝ) ×ˢ {(0:ℝ)} := by
    rintro y ⟨z,equal⟩
    exact ⟨trivial,congrArg Prod.snd (b.injective equal).symm⟩
  let z : U := ⟨a,av,ad⟩
  have hit : (f (e (j z)),0) ∈ b ⁻¹' range g := ⟨z,rfl⟩
  have inside := (og.preimage b.continuous).subset_interior_iff.mpr line hit
  simp [interior_prod_eq] at inside

variable {V : Type} [Fintype V] [DecidableEq V]

-- Adapted from this LOT tree, o022/x0272 891cb6e, TriangulatedSurfaceSpheres/PureSurfaceFaces.lean.
-- Here boundary charts are allowed and the dense open plane part detects all lower faces.
/-- On a face with at most two vertices, one coordinate determines the point. -/
private theorem coordinate_on_edge {s : Finset V} (card : s.card ≤ 2) {a : V} (ha : a ∈ s) :
    InjOn (fun w : V → ℝ => w a) (face s) := by
  have small : (s.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
  intro w hw u hu eq
  ext j
  by_cases hj : j ∈ s
  · by_cases hja : j = a
    · exact hja.symm ▸ eq
    have sub : s ⊆ {a,j} := by
      intro k hk
      by_cases he : k = a
      · simp [he]
      · have kj := Finset.card_le_one.mp small _ (Finset.mem_erase.mpr ⟨he,hk⟩) _ (Finset.mem_erase.mpr ⟨hja,hj⟩)
        simp [kj]
    have h₁ := mass_of_face (face_mono sub hw)
    have h₂ := mass_of_face (face_mono sub hu)
    simp [mass,Ne.symm hja] at h₁ h₂
    change w a = u a at eq
    linarith
  · rw [hw.2 j hj,hu.2 j hj]

/-- On a plane-charted realization of cells of dimension at most two, the
triangles cover the whole realization, even when lower faces are listed separately. -/
private theorem disk_body_eq_triangles (C : Finset (Finset V)) {D : Set DiskPlane}
    (reg : closure (interior D) = D) (e : D ≃ₜ body C)
    (bound : ∀ s ∈ C, s.card ≤ 3) : body C = body (C.filter (fun s => s.card = 3)) := by
  classical
  let D (s : Finset V) : Set (body C) := Subtype.val ⁻¹' face s
  have cl (s : Finset V) : IsClosed (D s) := (compact_face s).isClosed.preimage continuous_subtype_val
  let small := C.filter (fun s => s.card ≤ 2)
  have nowhere (s : small) : IsNowhereDense (D s.val) := by
    apply (cl s.val).isNowhereDense_iff.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro ⟨p,hp⟩
    have hw : p.val ∈ face s.val := interior_subset (s := D s.val) hp
    obtain ⟨a,ha⟩ : s.val.Nonempty := by
      by_contra! empty
      have mass := mass_of_face hw
      rw [empty] at mass
      simp [MarkedWeights.mass] at mass
    apply no_open_disk_coordinate reg e (fun w : body C => w.val a) ((continuous_apply a).comp continuous_subtype_val)
      isOpen_interior ⟨p,hp⟩
    intro x hx y hy he
    exact Subtype.ext (coordinate_on_edge (Finset.mem_filter.mp s.property).2 ha
      (show x.val ∈ face s.val from interior_subset (s := D s.val) hx) (show y.val ∈ face s.val from interior_subset (s := D s.val) hy) he)
  let big := C.filter (fun s => s.card = 3)
  let large := ⋃ s : big, D s.val
  have clL : IsClosed large := isClosed_iUnion_of_finite fun s => cl s.val
  have all : largeᶜ ⊆ ⋃ s : small, D s.val := by
    intro w hw
    obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp w.property
    by_cases he : s.card = 3
    · exact (hw (mem_iUnion.mpr ⟨⟨s,Finset.mem_filter.mpr ⟨hs,he⟩⟩,hm⟩)).elim
    · have le := bound _ hs
      exact mem_iUnion.mpr ⟨⟨s,Finset.mem_filter.mpr ⟨hs,by omega⟩⟩,hm⟩
  have n := IsNowhereDense.iUnion nowhere
  have none := n.mono all
  have empty : largeᶜ ⊆ ∅ := clL.isOpen_compl.interior_eq.symm.subset.trans ((interior_mono subset_closure).trans none.subset)
  apply Subset.antisymm
  · intro w hw
    have mem : (⟨w,hw⟩ : body C) ∈ large := by_contra fun h => empty h
    obtain ⟨s,hs⟩ := mem_iUnion.mp mem
    exact mem_iUnion₂.mpr ⟨s.val,s.property,hs⟩
  · intro w hw
    obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨s,(Finset.mem_filter.mp hs).1,hm⟩

/-- The realization supplies a single affine reading of all physical coordinates
and finitely many affine inverse formulas in each individual simplex. -/
structure IntrinsicSheetDisk {Y : Type} [TopologicalSpace Y] (q : Y → R3) (P : Set Y) where
  mesh : IntrinsicTwoComplex
  pos : mesh.Vertex → R3
  chart : mesh.realization ≃ₜ P
  coordinates : ∀ x, q (chart x).val = evaluate pos x.val
  independent : ∀ s ∈ mesh.faces, AffineIndependent ℝ (fun v : s => pos v.val)

/-- A finite-sheet embedded disk in an etale ambient has a pure intrinsic
triangulation, with the original physical coordinates on every triangle. -/
theorem intrinsic_disk_of_sheets {Y ι : Type} [TopologicalSpace Y] [T2Space Y] [Finite ι]
    {q : Y → R3} (hq : IsLocalHomeomorph q) {P : Set Y} (thin : interior P = ∅)
    (S : ι → PolyhedralSheet q) (cover : (⋃ i, (S i).image) = P) {D : Set DiskPlane}
    (reg : closure (interior D) = D) (d : D ≃ₜ P) : Nonempty (IntrinsicSheetDisk q P) := by
  classical
  obtain ⟨G,cut⟩ := HasCutPlanes.finite_family (fun i => (S i).base) (fun i => (S i).cuts)
  let T := ofForms G
  have fit := cut T (fun _ hx => mem_ofForms hx)
  let F := PolyhedralSheet.triangulate S T fit
  let := Fintype.ofFinite ι
  let (i : ι) : Fintype (complex T (S i).base).faces := (faces_finite ..).fintype
  let : Fintype (PolyhedralSheet.SimplexIndex S T) := inferInstanceAs (Fintype (Σ i : ι, (complex T (S i).base).faces))
  let : Fintype F.vertices := F.finite_vertices.fintype
  have space := (PolyhedralSheet.triangulate_space S T fit).trans cover
  obtain ⟨e,phys,_⟩ := F.realization hq.isLocallyInjective
  let H := e.trans (Homeomorph.setCongr space)
  have bound (s) (hs : s ∈ F.faces) : s.card ≤ 3 := by
    obtain ⟨i,rfl⟩ := F.in_faces.mp hs
    exact TriangulatedSurfaceSpheres.LiftedCells.card_le_three_of_thin F hq (space ▸ thin) i
  have all := disk_body_eq_triangles F.faces reg (d.trans H.symm) bound
  let M : IntrinsicTwoComplex := ⟨F.vertices,F.faces.filter (fun s => s.card = 3),fun _ hs => (Finset.mem_filter.mp hs).2⟩
  have domain : GeometricRealization M.Vertex M.faces = body F.faces :=
    GeometricRealization.eq_biUnion_geometricFace.trans all.symm
  refine ⟨⟨M,F.pos,(Homeomorph.setCongr domain).trans H,fun w => phys ⟨w.val,domain.subset w.property⟩,?_⟩⟩
  intro s hs
  obtain ⟨i,rfl⟩ := F.in_faces.mp (Finset.mem_filter.mp hs).1
  exact F.independent i

theorem BoundaryCap.intrinsic {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {W : Set A.lift.ambient} {N : TerminalRegion A W} (H : BoundaryCap N) :
    Nonempty (IntrinsicSheetDisk A.lift.projection H.carrier) := by
  let := A.lift.hausdorff
  obtain ⟨n,S,cover⟩ := H.sheets
  have sub : H.carrier ⊆ frontier N.carrier := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have thin := eq_empty_of_subset_empty ((interior_mono sub).trans_eq (interior_frontier N.compact.isClosed))
  have reg : closure (interior H.domain) = H.domain :=
    ((convex_convexHull ..).closure_interior_eq_closure_of_nonempty_interior
      ⟨_,H.basis.centroid_mem_interior_convexHull⟩).trans ((finite_range H.basis).isCompact_convexHull ℝ).isClosed.closure_eq
  exact intrinsic_disk_of_sheets A.lift.localProjection thin S cover reg (H.parameter.trans H.chart)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
