-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/MarkedDivision.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MarkedSurface
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskWelding

/-! Dividing an intrinsically marked polyhedral sphere along a prescribed PL loop. -/

open Set LeanEval.KnotTheory Function
open scoped Topology
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace DiskDivision

variable {S T : Set R3} {J : PolygonalCircle} {u v : DiskPlane → R3}

theorem compact_side (D : DiskDivision S J u) (i : Bool) : IsCompact (D.side i) := by
  let _ : CompactSpace J.closedRegion := isCompact_iff_compactSpace.mp J.isCompact_closedRegion
  exact isCompact_iff_compactSpace.mpr (D.chart i).compactSpace

theorem connected_side (D : DiskDivision S J u) (i : Bool) : IsConnected (D.side i) := by
  let _ : ConnectedSpace J.closedRegion := isConnected_iff_connectedSpace.mp J.isConnected_closedRegion
  exact isConnected_iff_connectedSpace.mpr ((D.chart i).surjective.connectedSpace (D.chart i).continuous)

theorem rim_subset (D : DiskDivision S J u) (i : Bool) : u '' J.carrier ⊆ D.side i := by
  rw [← D.overlap]
  cases i
  · exact inter_subset_left
  · exact inter_subset_right

theorem side_off_rim (D : DiskDivision S J u) (i : Bool) : ¬ D.side i ⊆ u '' J.carrier := by
  obtain ⟨z,hz⟩ := J.isConnected_interiorRegion.nonempty
  let x : J.closedRegion := ⟨z,subset_closure hz⟩
  intro hs
  obtain ⟨y,hy,he⟩ := hs (D.chart i x).2
  let w : J.closedRegion := ⟨y,J.closedRegion_eq_union ▸ Or.inr hy⟩
  have h := (D.chart i).injective (Subtype.ext ((D.on_rim i w hy).trans he))
  exact (show z ∈ J.carrierᶜ from J.interior_union_exterior ▸ Or.inl hz) ((show y = z from congrArg Subtype.val h) ▸ hy)

/-- Transport both disk markings and the prescribed rim values through an intrinsic
finite-affine change of surface coordinates. -/
theorem transport (D : DiskDivision S J u) (e : S ≃ₜ T) (ef : ChartFormulas e)
    (eg : ChartFormulas e.symm) {f : R3 → R3} (fc : Continuous f)
    (fe : ∀ x : S, f x.val = (e x).val) (hr : EqOn (f ∘ u) v J.carrier) :
    Nonempty (DiskDivision T J v) := by
  classical
  have hin : InjOn f S := fun x hx y hy he => congrArg Subtype.val (e.injective
    (Subtype.ext ((fe ⟨x,hx⟩).symm.trans (he.trans (fe ⟨y,hy⟩)))))
  have hT : f '' S = T := by
    refine Subset.antisymm (image_subset_iff.mpr fun x hx => show f x ∈ T by rw [fe ⟨x,hx⟩]; exact (e ⟨x,hx⟩).2) ?_
    intro y hy
    exact ⟨_,(e.symm ⟨y,hy⟩).2,(fe _).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩))⟩
  let V (i : Bool) := f '' D.side i
  let k (i : Bool) : D.side i ≃ₜ V i := compactImageChart (D.compact_side i) f fc.continuousOn
    (hin.mono (D.side_subset i)) rfl
  have hk (i) (x : D.side i) : (k i x).val = f x.val := rfl
  obtain ⟨F,hF⟩ := ef
  obtain ⟨G,hG⟩ := eg
  have kf (i) : ChartFormulas (k i) := by
    refine ⟨F,fun x => ?_⟩
    rw [hk,fe ⟨x.val,D.side_subset i x.2⟩]
    exact hF _
  have kg (i) : ChartFormulas (k i).symm := by
    refine ⟨G,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := (k i).surjective y
    rw [Homeomorph.symm_apply_apply,hk,fe ⟨x.val,D.side_subset i x.2⟩]
    simpa only [Homeomorph.symm_apply_apply] using hG (e ⟨x.val,D.side_subset i x.2⟩)
  refine ⟨⟨V,fun i => (D.chart i).trans (k i),?_,?_,?_,fun i => (D.forward i).trans (kf i),
    fun i => (kg i).trans (D.backward i)⟩⟩
  · change f '' D.side false ∪ f '' D.side true = T
    rw [← image_union,D.cover,hT]
  · change f '' D.side false ∩ f '' D.side true = v '' J.carrier
    rw [← hin.image_inter (D.side_subset false) (D.side_subset true),D.overlap,image_image]
    exact hr.image_eq
  · intro i x hx
    change (k i (D.chart i x)).val = v x.val
    rw [hk,D.on_rim i x hx]
    exact hr hx

end DiskDivision

namespace Slicing

/-- The separation theorem for the tetrahedral model transports to any marked
sphere, with exact rim values in its original ambient coordinates. -/
theorem divide_marked_sphere (b : AffineBasis (Fin 4) ℝ R3) {S : Set R3}
    (e : frontier (solid b) ≃ₜ S) (ef : ChartFormulas e) (eg : ChartFormulas e.symm)
    (J : PolygonalCircle) (u : DiskPlane → R3) (hc : ContinuousOn u J.carrier)
    (hi : InjOn u J.carrier) (hr : u '' J.carrier ⊆ S) (hp : ¬ S ⊆ u '' J.carrier)
    (F : Finset (DiskPlane →ᵃ[ℝ] R3)) (hF : ∀ z ∈ J.carrier, ∃ L ∈ F, u z = L z) :
    Nonempty (DiskDivision S J u) := by
  classical
  let K := frontier (solid b)
  have hcK : IsCompact K := (finite_range b).isCompact_convexHull ℝ |>.of_isClosed_subset
    isClosed_frontier ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hcK
  have hcS := isCompact_iff_compactSpace.mpr e.compactSpace
  obtain ⟨f,hf⟩ := extend_surface_chart isClosed_frontier e
  obtain ⟨g,hg⟩ := extend_surface_chart hcS.isClosed e.symm
  let v := g ∘ u
  have hu (z) (hz : z ∈ J.carrier) : u z ∈ S := hr (mem_image_of_mem _ hz)
  have hv (z) (hz : z ∈ J.carrier) : v z = (e.symm ⟨u z,hu z hz⟩).val := hg ⟨u z,hu z hz⟩
  have hvc : ContinuousOn v J.carrier := g.continuous.comp_continuousOn hc
  have hvi : InjOn v J.carrier := by
    intro x hx y hy h
    exact hi hx hy (congrArg Subtype.val (e.symm.injective (Subtype.ext
      ((hv x hx).symm.trans (h.trans (hv y hy))))))
  have hvs : v '' J.carrier ⊆ K := image_subset_iff.mpr fun z hz => show v z ∈ K by rw [hv z hz]; exact (e.symm ⟨_,hu z hz⟩).2
  have hvr : EqOn (f ∘ v) u J.carrier := by
    intro z hz
    change f (v z) = u z
    rw [hv z hz,hf,e.apply_symm_apply]
  have hvp : ¬ K ⊆ v '' J.carrier := by
    intro h
    apply hp
    intro y hy
    obtain ⟨z,hz,he⟩ := h (e.symm ⟨y,hy⟩).2
    exact ⟨z,hz,(hvr hz).symm.trans ((congrArg f he).trans
      ((hf _).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩))))⟩
  obtain ⟨G,hG⟩ := eg
  have hvF (z) (hz : z ∈ J.carrier) : ∃ M ∈ Finset.image₂ AffineMap.comp G F, v z = M z := by
    obtain ⟨L,hL,he⟩ := hF z hz
    obtain ⟨N,hN,hn⟩ := hG ⟨u z,hu z hz⟩
    exact ⟨N.comp L,Finset.mem_image₂.mpr ⟨N,hN,L,hL,rfl⟩,(hv z hz).trans (hn.trans (congrArg N he))⟩
  obtain ⟨D⟩ := divide_tetrahedral_sphere b J v hvc hvi hvs hvp _ hvF
  exact D.transport e ef ⟨G,hG⟩ f.continuous hf hvr

end Slicing
end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
