import Submission.Lib.LiftedPolyhedra

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory
open Lib.PolyhedralRegions Lib.AffineArrangement Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights

/-- The regular-neighborhood mesh records the marked set and finitely many
additional closed physical polyhedra as full subcomplexes on each sheet. -/
structure RelativeNeighborhoodMesh {Y ι : Type} [TopologicalSpace Y] (q : Y → R3) (S U : Set Y) (P : ι → Set R3) where
  Vertex : Type
  [finiteVertex : Fintype Vertex]
  [decideVertex : DecidableEq Vertex]
  faces : Finset (Finset Vertex)
  marked : Finset Vertex
  side : ι → Finset Vertex
  patch : Set Y
  chart : body faces ≃ₜ patch
  pos : Vertex → R3
  coordinates : ∀ w : body faces, q (chart w).val = evaluate pos w.val
  independent : ∀ s ∈ faces, AffineIndependent ℝ (fun v : s => pos v.val)
  contains : S ⊆ patch
  recognizes : ∀ w : body faces, w.val ∈ face marked ↔ (chart w).val ∈ S
  recognizesSide : ∀ j (w : body faces), w.val ∈ face (side j) ↔ q (chart w).val ∈ P j
  positiveStar : ∀ w : body faces, 0 < mass marked w.val → (chart w).val ∈ interior patch ∩ U

def clipSheet {Y : Type*} [TopologicalSpace Y] {q : Y → R3} (T : PolyhedralSheet q)
    (P : Set R3) (closed : IsClosed P) (cut : HasCutPlanes P) : PolyhedralSheet q where
  base := T.base ∩ P
  compact := T.compact.inter_right closed
  cuts := by
    classical
    obtain ⟨F,hF⟩ := T.cuts
    obtain ⟨G,hG⟩ := cut
    exact ⟨F ∪ G,fun A contain => (hF A (Finset.union_subset_iff.mp contain).1).inter
      (hG A (Finset.union_subset_iff.mp contain).2)⟩
  sectionMap := T.sectionMap
  continuous := T.continuous.mono inter_subset_left
  project := fun x hx => T.project x hx.1

theorem clip_image {Y : Type*} [TopologicalSpace Y] {q : Y → R3} (T : PolyhedralSheet q)
    (P : Set R3) (closed : IsClosed P) (cut : HasCutPlanes P) :
    (clipSheet T P closed cut).image = T.image ∩ q ⁻¹' P := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hp⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,show q (T.sectionMap x) ∈ P by rwa [T.project x hx]⟩
  · rintro ⟨⟨x,hx,rfl⟩,hp⟩
    exact ⟨x,⟨hx,(T.project x hx) ▸ hp⟩,rfl⟩

/-- Choose an ambient triangulation that resolves the lifted sheets of the
disk and every specified physical side at once. -/
theorem relative_neighborhood_mesh {Y ι κ : Type} [TopologicalSpace Y] [T2Space Y] [Finite ι] [Finite κ]
    {q : Y → R3} (hq : IsLocalHomeomorph q) (P : ι → PolyhedralSheet q)
    {U : Set Y} (op : IsOpen U) (inside : (⋃ i, (P i).image) ⊆ U) (A : κ → Set R3)
    (closed : ∀ j, IsClosed (A j)) (cut : ∀ j, HasCutPlanes (A j)) :
    Nonempty (RelativeNeighborhoodMesh q (⋃ i, (P i).image) U A) := by
  classical
  let S := ⋃ i, (P i).image
  have comp : IsCompact S := isCompact_iUnion (fun i => (P i).compact_image)
  obtain ⟨m,outer,so,within⟩ := PolyhedralSheet.patches_around hq comp op inside
  let D := ⋃ i, (outer i).image
  obtain ⟨n,inner,si,smaller⟩ := PolyhedralSheet.patches_around hq comp isOpen_interior so
  let B := ⋃ i, (inner i).image
  let I := ι ⊕ Fin n ⊕ Fin m ⊕ (κ × Fin m)
  let R : I → PolyhedralSheet q := Sum.elim P (Sum.elim inner (Sum.elim outer
    (fun z => clipSheet (outer z.2) (A z.1) (closed z.1) (cut z.1))))
  let J : Set I := range Sum.inl
  let K : Set I := range (fun i : Fin n => Sum.inr (Sum.inl i))
  let layer (j : κ) : Set I := range (fun i : Fin m => Sum.inr (Sum.inr (Sum.inr (j,i))))
  have sJ : (⋃ i ∈ J, (R i).image) = S := by simp [J,R,S]
  have bK : (⋃ i ∈ K, (R i).image) = B := by simp [K,R,B]
  have sideEq (j : κ) : (⋃ i ∈ layer j, (R i).image) = D ∩ q ⁻¹' A j := by
    simp [layer,R,D,clip_image,iUnion_inter]
  have all : (⋃ i, (R i).image) = D := by
    apply Subset.antisymm
    · apply iUnion_subset
      rintro (i | i | i | ⟨j,i⟩) x hx
      · exact interior_subset (so (mem_iUnion.mpr ⟨i,hx⟩))
      · exact interior_subset (smaller (mem_iUnion.mpr ⟨i,hx⟩))
      · exact mem_iUnion.mpr ⟨i,hx⟩
      · exact mem_iUnion.mpr ⟨i,((clip_image (outer i) (A j) (closed j) (cut j)).subset hx).1⟩
    · apply iUnion_subset
      exact fun i => subset_iUnion (fun a => (R a).image) (Sum.inr (Sum.inr (Sum.inl i)))
  obtain ⟨G,hG⟩ := HasCutPlanes.finite_family (fun i => (R i).base) (fun i => (R i).cuts)
  let T := ofForms G
  have fit := hG T (fun _ hx => mem_ofForms hx)
  let F := PolyhedralSheet.triangulate R T fit
  let : Fintype I := Fintype.ofFinite _
  let (i : I) : Fintype (complex T (R i).base).faces := (faces_finite ..).fintype
  let : Fintype (PolyhedralSheet.SimplexIndex R T) := inferInstanceAs (Fintype (Σ i : I, (complex T (R i).base).faces))
  let : Fintype F.vertices := F.finite_vertices.fintype
  have df : F.space = D := (PolyhedralSheet.triangulate_space R T fit).trans all
  obtain ⟨e,coords,form⟩ := F.realization hq.isLocallyInjective
  let vertices (W : Set Y) := Finset.univ.filter (fun v : F.vertices => v.val ∈ W)
  have recognizes (Z : Set I) (W : Set Y) (eq : (⋃ i ∈ Z, (R i).image) = W) (w : body F.faces) :
      w.val ∈ face (vertices W) ↔ (e w).val ∈ W := by
    rw [← eq]
    apply PolyhedralSheet.induced_subfamily R T fit hq.isLocallyInjective Z _ _ e form
    intro v
    simp [vertices]
  have mS := recognizes J S sJ
  have wB := recognizes K B bK
  refine ⟨{ Vertex := F.vertices, faces := F.faces, marked := vertices S, side := fun j => vertices (D ∩ q ⁻¹' A j),
             patch := F.space, chart := e, pos := F.pos, coordinates := coords, independent := ?_,
             contains := (so.trans interior_subset).trans df.symm.subset, recognizes := mS,
             recognizesSide := ?_, positiveStar := ?_ }⟩
  · intro s hs
    obtain ⟨i,rfl⟩ := F.in_faces.mp hs
    exact F.independent i
  · intro j w
    exact (recognizes (layer j) _ (sideEq j) w).trans (and_iff_right (df.subset (e w).property))
  · intro w hw
    have iy := smaller (positive_star_inside e (vertices S) (vertices B) S B mS wB si w hw)
    exact ⟨interior_mono df.symm.subset iy,within (interior_subset iy)⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
