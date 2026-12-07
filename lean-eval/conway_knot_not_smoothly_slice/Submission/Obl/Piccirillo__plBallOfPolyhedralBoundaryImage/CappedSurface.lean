-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CappedSurface.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MarkedDivision
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutDecrease

/-! Flat disk surgery on a marked polyhedral sphere, with the induced markings. -/

open Set Filter Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace DiskDivision

variable {S K : Set R3} {J : PolygonalCircle} {u : DiskPlane → R3}

theorem cap_marking (D : DiskDivision S J u) (i : Bool) (d : J.closedRegion ≃ₜ K)
    (df : ChartFormulas d) (dg : ChartFormulas d.symm)
    (hr : ∀ x : J.closedRegion, x.val ∈ J.carrier → (d x).val = u x.val)
    (hi : D.side i ∩ K = u '' J.carrier) :
    ∃ e : S ≃ₜ (D.side i ∪ K : Set R3), ChartFormulas e := by
  let sides (j : Bool) := if j then K else D.side i
  let charts (j : Bool) : J.closedRegion ≃ₜ sides j :=
    match j with | false => D.chart i | true => d
  let E : DiskDivision (D.side i ∪ K) J u :=
    { side := sides
      chart := charts
      cover := rfl
      overlap := hi
      on_rim := by rintro (_|_); exact D.on_rim i; exact hr
      forward := by rintro (_|_); exact D.forward i; exact df
      backward := by rintro (_|_); exact D.backward i; exact dg }
  obtain ⟨e,he,_⟩ := D.compare E
  exact ⟨e,he⟩

/-- Removing the rim of either side leaves a connected set dense in that side. -/
theorem free_side (D : DiskDivision S J u) (i : Bool) :
    IsConnected (D.side i \ u '' J.carrier) ∧ closure (D.side i \ u '' J.carrier) = D.side i := by
  let d := D.chart i
  let r : C(J.closedRegion,R3) := ⟨fun z => (d z).val,continuous_subtype_val.comp d.continuous⟩
  obtain ⟨f,hf⟩ := ContinuousMap.exists_restrict_eq J.isCompact_closedRegion.isClosed r
  have hn (z : J.closedRegion) : f z.val = (d z).val := DFunLike.congr_fun hf z
  have hI (z : J.closedRegion) : (d z).val ∈ u '' J.carrier ↔ z.val ∈ J.carrier := by
    constructor
    · rintro ⟨y,hy,he⟩
      let w : J.closedRegion := ⟨y,J.closedRegion_eq_union ▸ Or.inr hy⟩
      have hw : w = z := d.injective (Subtype.ext ((D.on_rim i w hy).trans he))
      simpa only [← hw] using hy
    · intro hz
      exact ⟨z.val,hz,(D.on_rim i z hz).symm⟩
  have him : f '' J.interiorRegion = D.side i \ u '' J.carrier := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      let w : J.closedRegion := ⟨z,subset_closure hz⟩
      rw [hn w]
      exact ⟨(d w).2,fun hh => (show z ∈ J.carrierᶜ from J.interior_union_exterior ▸ Or.inl hz) ((hI w).mp hh)⟩
    · intro y hy
      obtain ⟨z,hz⟩ := d.surjective ⟨y,hy.1⟩
      have hyz : (d z).val = y := congrArg Subtype.val hz
      have hnot : z.val ∉ J.carrier := fun h => hy.2 (hyz ▸ (hI z).mpr h)
      have hm : z.val ∈ J.interiorRegion ∪ J.carrier := J.closedRegion_eq_union ▸ z.2
      exact ⟨z.val,hm.resolve_right hnot,(hn z).trans (congrArg Subtype.val hz)⟩
  refine ⟨him ▸ J.isConnected_interiorRegion.image _ f.continuous.continuousOn,
    (closure_minimal sdiff_subset (D.compact_side i).isClosed).antisymm ?_⟩
  intro y hy
  obtain ⟨z,hz⟩ := d.surjective ⟨y,hy⟩
  rw [← him,← show f z.val = y from (hn z).trans (congrArg Subtype.val hz)]
  exact image_closure_subset_closure_image f.continuous (mem_image_of_mem _ z.2)

end DiskDivision

namespace Slicing

/-- The two faces of the level-plane cap are independent markings of the same disk. -/
theorem level_disk_chart (q : Frame) (c : ℝ) (J : PolygonalCircle) :
    ∃ d : J.closedRegion ≃ₜ (level q c '' J.closedRegion), ChartFormulas d ∧
      ChartFormulas d.symm ∧ ∀ x, (d x).val = level q c x.val := by
  have hi : Function.Injective (level q c) := Function.HasLeftInverse.injective ⟨flatten q,flatten_level q c⟩
  let d := compactImageChart J.isCompact_closedRegion (level q c)
    (level q c).continuous_of_finiteDimensional.continuousOn hi.injOn rfl
  have hd (x : J.closedRegion) : (d x).val = level q c x.val := rfl
  refine ⟨d,⟨{level q c},fun x => ⟨level q c,by simp,hd x⟩⟩,
    ⟨{flatten q},fun y => ⟨flatten q,by simp,?_⟩⟩,hd⟩
  obtain ⟨x,rfl⟩ := d.surjective y
  rw [Homeomorph.symm_apply_apply,hd,flatten_level]

theorem cap_intersection {S : Set R3} {J : PolygonalCircle} {q : Frame} {c : ℝ}
    (D : DiskDivision S J (level q c)) (hc : J.closedRegion ∩ (level q c) ⁻¹' S = J.carrier)
    (i : Bool) : D.side i ∩ level q c '' J.closedRegion = level q c '' J.carrier := by
  apply Subset.antisymm
  · rintro _ ⟨hs,z,hz,rfl⟩
    exact ⟨z,hc ▸ ⟨hz,D.side_subset i hs⟩,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨D.rim_subset i (mem_image_of_mem _ hz),⟨z,J.closedRegion_eq_union ▸ Or.inr hz,rfl⟩⟩

/-- Either piece closed by the innermost flat disk has an intrinsic PL sphere marking. -/
theorem mark_flat_cap {S : Set R3} {J : PolygonalCircle} {q : Frame} {c : ℝ}
    (D : DiskDivision S J (level q c)) (hc : J.closedRegion ∩ (level q c) ⁻¹' S = J.carrier)
    (i : Bool) : ∃ e : S ≃ₜ (D.side i ∪ level q c '' J.closedRegion : Set R3), ChartFormulas e := by
  obtain ⟨d,df,dg,hd⟩ := level_disk_chart q c J
  exact D.cap_marking i d df dg (fun x _ => hd x) (cap_intersection D hc i)

end Slicing
end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
