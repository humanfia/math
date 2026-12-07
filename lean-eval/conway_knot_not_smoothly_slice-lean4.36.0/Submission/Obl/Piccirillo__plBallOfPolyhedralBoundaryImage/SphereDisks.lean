-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SphereDisks.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskMarkings

noncomputable section
open Set Topology LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- The two closed sides of a polygonal loop have parametrizations by the same
plane polygon, agreeing pointwise all along its boundary. -/
structure DiskDivision (S : Set R3) (J : Moise.PolygonalCircle) (u : DiskPlane → R3) where
  side : Bool → Set R3
  chart : ∀ i, J.closedRegion ≃ₜ side i
  cover : side false ∪ side true = S
  overlap : side false ∩ side true = u '' J.carrier
  on_rim : ∀ i (x : J.closedRegion), x.val ∈ J.carrier → (chart i x).val = u x.val
  forward : ∀ i, ChartFormulas (chart i)
  backward : ∀ i, ChartFormulas (chart i).symm

private theorem regular_part_of_chart {S K : Set R3} (e : SurfacePatch S)
    (hc : IsCompact K) (hs : K ⊆ e.source)
    (hr : closure (interior (e.toFun '' K)) = e.toFun '' K) :
    closure (interior (Subtype.val ⁻¹' K : Set S)) = Subtype.val ⁻¹' K := by
  let A := (Subtype.val ⁻¹' K : Set S)
  obtain ⟨_,hi⟩ := e.image_frontier_interior hc hs
  apply (hc.isClosed.preimage continuous_subtype_val).closure_interior_subset.antisymm
  intro x hx
  apply closure_subtype.mpr
  have hm : e.toFun x.val ∈ closure (interior (e.toFun '' K)) := hr.symm ▸ mem_image_of_mem _ hx
  have he := image_closure_subset_closure_image e.continuous_backward (mem_image_of_mem e.invFun hm)
  have hsub : e.invFun '' interior (e.toFun '' K) ⊆ Subtype.val '' interior A := by
    rw [← hi,image_image]
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy,(e.left_inv' (hs (show y ∈ A from interior_subset hy))).symm⟩
  exact e.left_inv' (hs hx) ▸ closure_mono hsub he

private theorem complementary_part {S K : Set R3} (hS : IsCompact S)
    (hc : IsCompact K) (hK : K ⊆ S) (hp : ¬ S ⊆ K)
    (hne : (interior (Subtype.val ⁻¹' K : Set S)).Nonempty)
    (hr : closure (interior (Subtype.val ⁻¹' K : Set S)) = Subtype.val ⁻¹' K) :
    ∃ L : Set R3, IsCompact L ∧ L ⊆ S ∧ ¬ S ⊆ L ∧
      (interior (Subtype.val ⁻¹' L : Set S)).Nonempty ∧
      frontier (Subtype.val ⁻¹' L : Set S) = frontier (Subtype.val ⁻¹' K) ∧
      K ∪ L = S ∧ K ∩ L = Subtype.val '' frontier (Subtype.val ⁻¹' K : Set S) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let A := (Subtype.val ⁻¹' K : Set S)
  let B := (interior A)ᶜ
  let L := (Subtype.val : S → R3) '' B
  have hB : IsClosed B := isOpen_interior.isClosed_compl
  have hL : (Subtype.val ⁻¹' L : Set S) = B := Subtype.val_injective.preimage_image B
  have hA : IsClosed A := hc.isClosed.preimage continuous_subtype_val
  have hBi : interior B = Aᶜ := (interior_compl (s := interior A)).trans (congrArg (·ᶜ) hr)
  have hfr : frontier B = frontier A := by
    rw [hB.frontier_eq,hA.frontier_eq,hBi]
    ext x; simp [B]; tauto
  refine ⟨L,hB.isCompact.image continuous_subtype_val,fun _ ⟨y,_,hy⟩ => hy ▸ y.2,?_,?_,hL ▸ hfr,?_,?_⟩
  · obtain ⟨x,hx⟩ := hne
    intro hall
    exact (show x ∈ B from hL ▸ hall x.2) hx
  · obtain ⟨z,hz,hn⟩ := not_subset.mp hp
    rw [hL,hBi]
    exact ⟨⟨z,hz⟩,hn⟩
  · have hLS : L ⊆ S := by rintro _ ⟨y,_,rfl⟩; exact y.2
    apply Subset.antisymm (union_subset hK hLS)
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inl h
    · exact Or.inr ⟨⟨x,hx⟩,(fun hi => h (show (⟨x,hx⟩ : S) ∈ A from interior_subset hi)),rfl⟩
  · rw [hA.frontier_eq]
    ext x
    constructor
    · rintro ⟨hx,⟨y,hy,rfl⟩⟩
      exact ⟨y,⟨hx,hy⟩,rfl⟩
    · rintro ⟨y,⟨hy,hb⟩,rfl⟩
      exact ⟨hy,⟨y,hb,rfl⟩⟩

/-- A specified compact side with a single polygonal rim determines both marked
disk charts on the sphere. The other side meets the first in exactly that rim. -/
theorem disk_division_with_side (b : AffineBasis (Fin 4) ℝ R3) {K : Set R3}
    (hc : IsCompact K) (hK : K ⊆ frontier (solid b)) (hp : ¬ frontier (solid b) ⊆ K)
    (hne : (interior (Subtype.val ⁻¹' K : Set (frontier (solid b)))).Nonempty)
    (J : Moise.PolygonalCircle) (u : DiskPlane → R3) (hu : ContinuousOn u J.carrier)
    (hi : InjOn u J.carrier)
    (hrim : u '' J.carrier = Subtype.val '' frontier (Subtype.val ⁻¹' K : Set (frontier (solid b))))
    (F : Finset (DiskPlane →ᵃ[ℝ] R3)) (hF : ∀ x ∈ J.carrier, ∃ A ∈ F, u x = A x) :
    ∃ d : DiskDivision (frontier (solid b)) J u, d.side false = K := by
  obtain ⟨e,T,hT,hs,him,_⟩ := recognize_surface_disk b hc hK hp hne J u hu hi hrim F hF
  have hr : closure (interior (e.toFun '' K)) = e.toFun '' K := by
    rw [him]
    exact (hT.convex.closure_interior_eq_closure_of_nonempty_interior hT.infinite_interior.nonempty).trans
      hT.isCompact.isClosed.closure_eq
  have hS := (finite_range b).isCompact_convexHull ℝ
  obtain ⟨L,hcL,hL,hpL,hneL,hrimL,hcov,hcap⟩ := complementary_part
    (hS.of_isClosed_subset isClosed_frontier hS.isClosed.frontier_subset) hc hK hp hne (regular_part_of_chart e hc hs hr)
  obtain ⟨d,hd,hdF,hdI⟩ := mark_surface_disk b hc hK hp hne J u hu hi hrim F hF
  obtain ⟨q,hq,hqF,hqI⟩ := mark_surface_disk b hcL hL hpL hneL J u hu hi (hrimL ▸ hrim) F hF
  let sides : Bool → Set R3 := fun i => if i then L else K
  let m : ∀ i, J.closedRegion ≃ₜ sides i := fun i => match i with | false => d | true => q
  refine ⟨⟨sides,m,hcov,hcap.trans hrim.symm,?_,?_,?_⟩,rfl⟩
  · rintro (_|_); exact hd; exact hq
  · rintro (_|_); exact hdF; exact hqF
  · rintro (_|_); exact hdI; exact hqI

/-- A finitely affine polygonal loop in a tetrahedral sphere divides the entire
sphere into two closed finitely affine disks with the exact specified marking. -/
theorem divide_tetrahedral_sphere (b : AffineBasis (Fin 4) ℝ R3)
    (J : Moise.PolygonalCircle) (u : DiskPlane → R3) (hu : ContinuousOn u J.carrier)
    (hi : InjOn u J.carrier) (hS : u '' J.carrier ⊆ frontier (solid b))
    (hp : ¬ frontier (solid b) ⊆ u '' J.carrier) (F : Finset (DiskPlane →ᵃ[ℝ] R3))
    (hF : ∀ x ∈ J.carrier, ∃ A ∈ F, u x = A x) :
    Nonempty (DiskDivision (frontier (solid b)) J u) := by
  classical
  obtain ⟨e,hs,hv⟩ := tetrahedron_convex_patch b (J.isCompact_carrier.image_of_continuousOn hu) hS hp
  have hm : MapsTo u J.carrier e.source := image_subset_iff.mp hs
  obtain ⟨G,hG⟩ := e.forward_formulas
  have hGF (x) (hx : x ∈ J.carrier) : ∃ L ∈ Finset.image₂ AffineMap.comp G F,
      (e.toFun ∘ u) x = L x := by
    obtain ⟨A,hA,ha⟩ := hF x hx
    obtain ⟨M,hM,he⟩ := hG (u x)
    exact ⟨M.comp A,Finset.mem_image₂.mpr ⟨M,hM,A,hA,rfl⟩,he.trans (congrArg M ha)⟩
  obtain ⟨P,hP⟩ := polygon_image_of_formulas J (e.continuous_forward.comp_continuousOn hu)
    (e.toPartialEquiv.injOn.comp hi hm) _ hGF
  have hC : P.closedRegion ⊆ e.target := compact_subset_convex_of_frontier P.isCompact_closedRegion hv (by
    rw [P.frontier_closedRegion,hP]
    exact image_subset_iff.mpr (fun _ hx => e.map_source' (hm hx)))
  let K := e.invFun '' P.closedRegion
  have hKs : K ⊆ e.source := image_subset_iff.mpr (fun _ hx => e.map_target' (hC hx))
  have hKi : e.toFun '' K = P.closedRegion := by
    rw [show e.toFun '' K = (e.toFun ∘ e.invFun) '' P.closedRegion from image_image ..]
    exact ((show EqOn (e.toFun ∘ e.invFun) id P.closedRegion from fun _ hx => e.right_inv' (hC hx)).image_eq).trans (image_id _)
  have hc : IsCompact K := P.isCompact_closedRegion.image e.continuous_backward
  obtain ⟨hfr,hin⟩ := e.image_frontier_interior hc hKs
  rw [hKi,P.frontier_closedRegion] at hfr
  rw [hKi,P.interior_closedRegion] at hin
  have hiK := (Set.image_nonempty.mp (hin.symm ▸ P.isConnected_interiorRegion.nonempty))
  have hcong : EqOn (fun x : frontier (solid b) => e.invFun (e.toFun x.val)) Subtype.val
      (frontier (Subtype.val ⁻¹' K)) := by
    intro x hx
    exact e.left_inv' (hKs ((hc.isClosed.preimage continuous_subtype_val).frontier_subset hx))
  have hrim : u '' J.carrier = Subtype.val '' frontier (Subtype.val ⁻¹' K : Set (frontier (solid b))) := by
    calc
      _ = e.invFun '' P.carrier := by
        rw [hP,image_image]
        exact (show EqOn (e.invFun ∘ (e.toFun ∘ u)) u J.carrier from fun _ hx => e.left_inv' (hm hx)).image_eq.symm
      _ = _ := by rw [← hfr,image_image]; exact hcong.image_eq
  have hpK : ¬ frontier (solid b) ⊆ K := by
    intro hall
    have hA : (Subtype.val ⁻¹' K : Set (frontier (solid b))) = univ := eq_univ_of_forall (fun x => hall x.2)
    have hn := hrim ▸ J.carrier_nonempty.image u
    simp [hA] at hn
  obtain ⟨d,_⟩ := disk_division_with_side b hc (hKs.trans e.source_subset) hpK hiK J u hu hi hrim F hF
  exact ⟨d⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
