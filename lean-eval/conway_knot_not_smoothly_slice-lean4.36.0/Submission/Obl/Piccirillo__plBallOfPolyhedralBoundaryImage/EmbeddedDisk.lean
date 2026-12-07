-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/EmbeddedDisk.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereDisks
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SurfaceOpenness

noncomputable section
open Set Topology LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

-- From this line's earlier o061 work by x0146, Surface.lean (396a6d9).
theorem charted_tetrahedron_boundary (b : AffineBasis (Fin 4) ℝ R3) :
    Nonempty (ChartedSpace DiskPlane (frontier (solid b))) := by
  obtain ⟨e,_,_,he⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (range b)) ⟨_,b.centroid_mem_interior_convexHull⟩
    ((finite_range b).isCompact_convexHull ℝ).isBounded
  exact ⟨((e.image (frontier (solid b))).trans (Homeomorph.setCongr he)).symm.chartedSpace⟩

private theorem map_surface_interior {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace DiskPlane X] [ChartedSpace DiskPlane Y] {P : Set X} {Q : Set Y}
    (d : P ≃ₜ Q) (z : P) (hz : z.val ∈ interior P) : (d z).val ∈ interior Q := by
  let i : interior P → P := inclusion interior_subset
  let f (y : interior P) := (d (i y)).val
  have ho := open_surface_range isOpen_interior f
    (continuous_subtype_val.comp (d.continuous.comp (continuous_inclusion _)))
    (Subtype.val_injective.comp (d.injective.comp (inclusion_injective _)))
  have hsub : range f ⊆ Q := by rintro _ ⟨y,rfl⟩; exact (d (i y)).2
  exact interior_maximal hsub ho (mem_range_self (f := f) ⟨z.val,hz⟩)

/-- A homeomorphism between subsets of surfaces preserves their ambient
interior points in both directions. -/
theorem interior_on_surfaces {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace DiskPlane M] [ChartedSpace DiskPlane N] {A : Set M} {B : Set N}
    (q : A ≃ₜ B) (x : A) : x.val ∈ interior A ↔ (q x).val ∈ interior B :=
  ⟨map_surface_interior q x,fun h => by simpa using map_surface_interior q.symm (q x) h⟩

/-- Regard a subset of an embedded surface as an intrinsic subset of the surface. -/
def inSurface {S K : Set R3} (hs : K ⊆ S) : K ≃ₜ (Subtype.val ⁻¹' K : Set S) where
  toFun x := ⟨⟨x.val,hs x.2⟩,x.2⟩
  invFun y := ⟨y.val.val,y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The ambient representative of a map on a plane disk, for use on its rim. -/
def diskTrace {A : Set DiskPlane} {K : Set R3} (d : A ≃ₜ K) (x : DiskPlane) : R3 := by
  classical
  exact if h : x ∈ A then (d ⟨x,h⟩).val else 0

theorem diskTrace_apply {A : Set DiskPlane} {K : Set R3} (d : A ≃ₜ K) (x : A) :
    diskTrace d x.val = (d x).val := by simp [diskTrace,x.2]

/-- Given a PL disk embedded in a tetrahedral sphere, fill its complementary
disk with matching rim values. The chart on the original disk is preserved on
its whole domain. -/
theorem division_of_embedded_disk (b : AffineBasis (Fin 4) ℝ R3) (J : Moise.PolygonalCircle)
    {K : Set R3} (hK : K ⊆ frontier (solid b)) (d : J.closedRegion ≃ₜ K) (hd : ChartFormulas d) :
    ∃ D : DiskDivision (frontier (solid b)) J (diskTrace d),
      D.side false = K ∧ ∀ x, (D.chart false x).val = (d x).val := by
  classical
  let S := frontier (solid b)
  let A := (Subtype.val ⁻¹' K : Set S)
  let q := d.trans (inSurface hK)
  let _ := (charted_tetrahedron_boundary b).some
  let _ : CompactSpace J.closedRegion := isCompact_iff_compactSpace.mp J.isCompact_closedRegion
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr d.compactSpace
  have hA : IsClosed A := hc.isClosed.preimage continuous_subtype_val
  have hsub : J.carrier ⊆ J.closedRegion := J.frontier_closedRegion ▸ J.isCompact_closedRegion.isClosed.frontier_subset
  have hfr (x : J.closedRegion) : x.val ∈ J.carrier ↔ (q x).val ∈ frontier A := by
    rw [← J.frontier_closedRegion,J.isCompact_closedRegion.isClosed.frontier_eq,hA.frontier_eq]
    have hy : (q x).val ∈ A := (q x).2
    simpa only [mem_sdiff,x.2,hy,true_and] using not_congr (interior_on_surfaces q x)
  have hp : ¬ S ⊆ K := by
    intro h
    obtain ⟨x,hx⟩ := J.carrier_nonempty
    have he : A = univ := eq_univ_of_forall (fun y => h y.2)
    have hn := (hfr ⟨x,hsub hx⟩).mp hx
    simp [he] at hn
  obtain ⟨y,hy⟩ := J.isConnected_interiorRegion.nonempty
  have hy' : y ∈ interior J.closedRegion := J.interior_closedRegion ▸ hy
  let z : J.closedRegion := ⟨y,interior_subset hy'⟩
  have hn : (interior A).Nonempty := ⟨(q z).val,(interior_on_surfaces q z).mp hy'⟩
  have hu : ContinuousOn (diskTrace d) J.closedRegion := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp d.continuous).congr (fun x => (diskTrace_apply d x).symm))
  have hi : InjOn (diskTrace d) J.closedRegion := by
    intro x hx y hy he
    exact congrArg Subtype.val (d.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩)
      (Subtype.ext ((diskTrace_apply d ⟨x,hx⟩).symm.trans (he.trans (diskTrace_apply d ⟨y,hy⟩)))))
  have hr : diskTrace d '' J.carrier = Subtype.val '' frontier A := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      let v : J.closedRegion := ⟨x,hsub hx⟩
      exact ⟨(q v).val,(hfr v).mp hx,(diskTrace_apply d v).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      let v := q.symm ⟨x,hA.frontier_subset hx⟩
      have he : q v = ⟨x,hA.frontier_subset hx⟩ := q.apply_symm_apply _
      exact ⟨v.val,(hfr v).mpr (he ▸ hx),(diskTrace_apply d v).trans (congrArg (fun w : A => w.val.val) he)⟩
  obtain ⟨F,hF⟩ := hd
  obtain ⟨D,hDK⟩ := disk_division_with_side b hc hK hp hn J (diskTrace d)
    (hu.mono hsub) (hi.mono hsub) hr F (fun x hx => (diskTrace_apply d ⟨x,hsub hx⟩) ▸ hF ⟨x,hsub hx⟩)
  have hreg : closure (interior J.closedRegion) = J.closedRegion := by rw [J.interior_closedRegion]; rfl
  have hdI : ChartFormulas d.symm := inverse_formulas_of_regular_source d J.isCompact_closedRegion hreg F hF
  let c := d.trans (Homeomorph.setCongr hDK.symm)
  let chart : ∀ i, J.closedRegion ≃ₜ D.side i := fun i => match i with | false => c | true => D.chart true
  refine ⟨{ D with chart := chart, on_rim := ?_, forward := ?_, backward := ?_ },hDK,fun _ => rfl⟩
  · rintro (_|_) x hx
    · exact (diskTrace_apply d x).symm
    · exact D.on_rim _ x hx
  · rintro (_|_)
    · exact ⟨F,hF⟩
    · exact D.forward true
  · rintro (_|_)
    · obtain ⟨G,hG⟩ := hdI
      exact ⟨G,fun x => hG ((Homeomorph.setCongr hDK) x)⟩
    · exact D.backward true

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
