-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/AnnularCut.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.WallCaps

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- Sew a disk to the preserved part of a planar parametrization.  The two finite lists
of ambient affine formulas suffice on the sewn chart, even across the common rim. -/
theorem replace_planar_region {T A : Set Plane} {P : Set R3}
    (ct : IsCompact T) (ca : IsClosed A) (at' : A ⊆ T)
    (u : Plane → R3) (cu : ContinuousOn u (T \ interior A)) (iu : InjOn u (T \ A))
    (d : A ≃ₜ P) (df : ChartFormulas d)
    (rim : ∀ x : A, x.val ∈ frontier A → (d x).val = u x.val)
    (clear : Disjoint P (u '' (T \ A)))
    (F : Finset (Plane →ᵃ[ℝ] R3)) (form : ∀ x ∈ T \ A, ∃ L ∈ F, u x = L x) :
    ∃ f : T ≃ₜ ↥(P ∪ u '' (T \ A)), ChartFormulas f ∧
      (∀ (x : T) (hx : x.val ∈ A), (f x).val = (d ⟨x.val,hx⟩).val) ∧
      ∀ x : T, x.val ∉ interior A → (f x).val = u x.val := by
  classical
  let v (x : Plane) : R3 := if hx : x ∈ A then (d ⟨x,hx⟩).val else u x
  have vin (x : A) : v x.val = (d x).val := dite_eq_left x.2
  have vout : EqOn v u (T \ interior A) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact (vin ⟨x,ha⟩).trans (rim ⟨x,ha⟩ ⟨subset_closure ha,hx.2⟩)
    · exact dite_eq_right ha
  have cvA : ContinuousOn v A := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp d.continuous).congr fun x => (vin x).symm)
  have union_eq : A ∪ (T \ interior A) = T := by
    refine (union_subset at' sdiff_subset).antisymm fun x hx => ?_
    exact (Classical.em (x ∈ A)).imp_right fun hn => ⟨hx,fun hi => hn (interior_subset hi)⟩
  have cv : ContinuousOn v T := union_eq ▸
    cvA.union_of_isClosed (cu.congr vout) ca (ct.isClosed.sdiff isOpen_interior)
  have sep {x y : Plane} (hx : x ∈ A) (hy : y ∈ T \ A) : v x ≠ v y := by
    rw [vin ⟨x,hx⟩,show v y = u y from dite_eq_right hy.2]
    exact fun e => disjoint_left.mp clear (d ⟨x,hx⟩).2 ⟨y,hy,e.symm⟩
  have iv : InjOn v T := by
    intro x hx y hy he
    by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
    · exact congrArg Subtype.val (d.injective (Subtype.ext
        ((vin ⟨x,xa⟩).symm.trans (he.trans (vin ⟨y,ya⟩)))))
    · exact (sep xa ⟨hy,ya⟩ he).elim
    · exact (sep ya ⟨hx,xa⟩ he.symm).elim
    · exact iu ⟨hx,xa⟩ ⟨hy,ya⟩ (by simpa [v,xa,ya] using he)
  have image_eq : v '' T = P ∪ u '' (T \ A) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      by_cases xa : x ∈ A
      · exact Or.inl ((vin ⟨x,xa⟩) ▸ (d ⟨x,xa⟩).2)
      · exact Or.inr ⟨x,⟨hx,xa⟩,(show v x = u x from dite_eq_right xa).symm⟩
    · rintro y (hy | ⟨x,hx,rfl⟩)
      · obtain ⟨x,ex⟩ := d.surjective ⟨y,hy⟩
        exact ⟨x.val,at' x.2,(vin x).trans (congrArg Subtype.val ex)⟩
      · exact ⟨x,hx.1,dite_eq_right hx.2⟩
  let f := compactImageChart ct v cv iv image_eq
  obtain ⟨G,hG⟩ := df
  refine ⟨f,⟨G ∪ F,fun x => ?_⟩,fun x hx => vin ⟨x.val,hx⟩,fun x hx => vout ⟨x.2,hx⟩⟩
  by_cases xa : x.val ∈ A
  · obtain ⟨L,hL,e⟩ := hG ⟨x.val,xa⟩
    exact ⟨L,Finset.mem_union_left F hL,(vin ⟨x.val,xa⟩).trans e⟩
  · obtain ⟨L,hL,e⟩ := form x.val ⟨x.2,xa⟩
    exact ⟨L,Finset.mem_union_right G hL,(show v x.val = u x.val from dite_eq_right xa).trans e⟩

/-- The pointwise marking on an inner circle may be read in the parameter plane.
A finite-affine return map on that circle identifies the two polygon parameters. -/
theorem sew_polygonal_cap {T : Set Plane} (ct : IsCompact T) (J K : PolygonalCircle)
    (jt : J.closedRegion ⊆ T) (u : Plane → R3) (cu : Continuous u) (iu : Injective u)
    {P : Set R3} (d : K.closedRegion ≃ₜ P) (df : ChartFormulas d)
    (v : Plane → Plane) (cv : ContinuousOn v K.carrier) (iv : InjOn v K.carrier)
    (im : v '' K.carrier = J.carrier)
    (G : Finset (Plane →ᵃ[ℝ] Plane)) (gv : ∀ x ∈ K.carrier, ∃ L ∈ G, v x = L x)
    (agree : ∀ x : K.closedRegion, x.val ∈ K.carrier → (d x).val = u (v x.val))
    (clear : Disjoint P (u '' (T \ J.closedRegion)))
    (F : Finset (Plane →ᵃ[ℝ] R3)) (form : ∀ x ∈ T \ J.closedRegion, ∃ L ∈ F, u x = L x) :
    ∃ f : T ≃ₜ ↥(P ∪ u '' (T \ J.closedRegion)), ChartFormulas f ∧
      ∀ x : T, x.val ∉ J.interiorRegion → (f x).val = u x.val := by
  obtain ⟨a,_,af,ar,_⟩ := mark_polygon_to_polygon K J v cv iv im G gv
  have seam (x : J.closedRegion) (hx : x.val ∈ frontier J.closedRegion) :
      ((a.symm.trans d) x).val = u x.val := by
    obtain ⟨y,hy,ey⟩ := im.symm ▸ (J.frontier_closedRegion ▸ hx : x.val ∈ J.carrier)
    let z : K.closedRegion := ⟨y,K.closedRegion_eq_union ▸ Or.inr hy⟩
    have ez : a z = x := Subtype.ext ((ar z hy).trans ey)
    rw [← ez]
    change (d (a.symm (a z))).val = u (a z).val
    rw [a.symm_apply_apply,agree z hy,ar z hy]
  obtain ⟨f,hf,_,hout⟩ := replace_planar_region ct J.isCompact_closedRegion.isClosed jt u
    cu.continuousOn iu.injOn (a.symm.trans d) (af.trans df) seam clear F form
  exact ⟨f,hf,fun x hx => hout x (J.interior_closedRegion ▸ hx)⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
