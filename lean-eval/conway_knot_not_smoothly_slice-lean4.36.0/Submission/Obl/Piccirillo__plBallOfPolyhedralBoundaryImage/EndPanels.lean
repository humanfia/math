-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/EndPanels.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CylinderSurface
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.InnermostPolygon

/-! Vertical polygon walls with arbitrary planar panels at the ends of a slab. -/

open Set Filter Topology
open scoped Classical
noncomputable section
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism

def EndPanels (a b : ℝ) (F : Finset PolygonalCircle) (S : Set Space) : Prop :=
  ∀ x ∈ S, x.2 = a ∨ x.2 = b ∨ x.2 ∈ Ioo a b ∧ ∃ J ∈ F, x.1 ∈ J.carrier

abbrev capFace (J : PolygonalCircle) (t : ℝ) := J.closedRegion ×ˢ ({t} : Set ℝ)

noncomputable def horizontalPlane (t : ℝ) : Plane ≃ₜ (univ ×ˢ ({t} : Set ℝ) : Set Space) where
  toFun z := ⟨(z,t),mem_univ _,rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (show p.val.2 = t from p.2.2).symm)
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

/-- A permitted wall is either completely present across the closed slab, or
the same open-slab cover holds after erasing that wall. -/
theorem EndPanels.wall_or_erase {S : Set Space} [ChartedSpace Plane S] (hs : IsClosed S)
    {a b : ℝ} (hab : a < b) {F : Finset PolygonalCircle} (hF : EndPanels a b F S)
    (sep : ∀ J ∈ F, ∀ K ∈ F, J ≠ K → Disjoint J.carrier K.carrier)
    {J : PolygonalCircle} (hj : J ∈ F) :
    J.carrier ×ˢ Icc a b ⊆ S ∨ EndPanels a b (F.erase J) S := by
  classical
  let D := J.carrier ×ˢ Ioo a b
  by_cases hh : (S ∩ D).Nonempty
  · left
    let other := ⋃ K ∈ F.erase J, K.carrier
    have hclosed : IsClosed other := (F.erase J).finite_toSet.isClosed_biUnion fun K _ => K.isClosed_carrier
    let W := otherᶜ ×ˢ Ioo a b
    let R := frontier (J.closedRegion ×ˢ Icc a b)
    let _ := (polygon_prism_surface J hab).some
    have hW : S ∩ W ⊆ R := by
      rintro x ⟨hx,hw⟩
      obtain ha|hb|⟨_,K,hK,hm⟩ := hF x hx
      · exact (hw.2.1.ne' ha).elim
      · exact (hw.2.2.ne hb).elim
      have he : K = J := by_contra fun hn => hw.1 (mem_iUnion₂.mpr ⟨K,Finset.mem_erase.mpr ⟨hn,hK⟩,hm⟩)
      exact (polygon_prism_frontier J hab.le).symm.subset (Or.inr ⟨he ▸ hm,Ioo_subset_Icc_self hw.2⟩)
    have hD : D ⊆ R ∩ W := by
      intro x hx
      refine ⟨(polygon_prism_frontier J hab.le).symm.subset (Or.inr ⟨hx.1,Ioo_subset_Icc_self hx.2⟩),?_,hx.2⟩
      rintro hm
      obtain ⟨K,hK,hk⟩ := mem_iUnion₂.mp hm
      obtain ⟨hne,hkF⟩ := Finset.mem_erase.mp hK
      exact disjoint_left.mp (sep K hkF J hj hne) hk hx.1
    have inside := surface_patch_contains (N := R) hs (hclosed.isOpen_compl.prod isOpen_Ioo) hW hD
      (J.isConnected_carrier.isPreconnected.prod isPreconnected_Ioo) hh
    have he : closure D = J.carrier ×ˢ Icc a b := by
      rw [show D = _ from rfl,closure_prod_eq,J.isClosed_carrier.closure_eq,closure_Ioo hab.ne]
    exact he ▸ closure_minimal inside hs
  · right
    intro x hx
    refine (hF x hx).imp_right fun h => h.imp_right ?_
    rintro ⟨ht,K,hK,hm⟩
    exact ⟨ht,K,Finset.mem_erase.mpr ⟨fun (he : K = J) => hh ⟨x,hx,he ▸ hm,ht⟩,hK⟩,hm⟩

/-- On the inside of an innermost rim, the end panel either contains the whole
closed disk or meets the disk only on its rim. -/
theorem EndPanels.cap_or_clear {S : Set Space} [ChartedSpace Plane S] (hs : IsClosed S)
    {a b : ℝ} {F : Finset PolygonalCircle} (hF : EndPanels a b F S)
    {J : PolygonalCircle} (inside : ∀ K ∈ F, Disjoint J.interiorRegion K.carrier)
    {t o : ℝ} (ends : ({a,b} : Set ℝ) = {t,o}) (hne : t ≠ o)
    (rim : J.carrier ×ˢ ({t} : Set ℝ) ⊆ S) :
    capFace J t ⊆ S ∨ J.closedRegion ∩ (fun z => (z,t)) ⁻¹' S = J.carrier := by
  let N := (univ ×ˢ ({t} : Set ℝ) : Set Space)
  let _ : ChartedSpace Plane N := (horizontalPlane t).chartedSpace
  let W := J.interiorRegion ×ˢ ({o}ᶜ : Set ℝ)
  let V := J.interiorRegion ×ˢ ({t} : Set ℝ)
  have hW : S ∩ W ⊆ N := by
    rintro x ⟨hx,hw⟩
    refine ⟨mem_univ _,?_⟩
    have ht : x.2 ∈ ({a,b} : Set ℝ) := by
      rcases hF x hx with ha|hb|⟨_,K,hK,hc⟩
      · exact Or.inl ha
      · exact Or.inr hb
      · exact (disjoint_left.mp (inside K hK) hw.1 hc).elim
    exact (ends.subset ht).resolve_right hw.2
  by_cases hh : (S ∩ V).Nonempty
  · have hv : V ⊆ N ∩ W := fun x hx => ⟨⟨mem_univ _,hx.2⟩,hx.1,
        fun he => hne ((show x.2 = t from hx.2).symm.trans he)⟩
    have hin := surface_patch_contains hs (J.isOpen_interiorRegion.prod isClosed_singleton.isOpen_compl)
      hW hv (J.isConnected_interiorRegion.isPreconnected.prod isPreconnected_singleton) hh
    refine Or.inl fun x hx => ?_
    rcases J.closedRegion_eq_union.subset hx.1 with hi|hr
    · exact hin ⟨hi,hx.2⟩
    · exact rim ⟨hr,hx.2⟩
  · refine Or.inr (Subset.antisymm (fun z hz => (J.closedRegion_eq_union.subset hz.1).resolve_left
        (fun hi => hh ⟨(z,t),hz.2,hi,rfl⟩)) ?_)
    exact fun z hz => ⟨J.closedRegion_eq_union.symm.subset (Or.inr hz),rim ⟨hz,rfl⟩⟩

theorem eq_prism_of_both_caps {S : Set Space} [ChartedSpace Plane S] (hs : IsPreconnected S)
    (J : PolygonalCircle) {a b : ℝ} (hab : a < b) (hw : J.carrier ×ˢ Icc a b ⊆ S)
    (lo : capFace J a ⊆ S) (hi : capFace J b ⊆ S) :
    frontier (J.closedRegion ×ˢ Icc a b) = S := by
  let _ := (polygon_prism_surface J hab).some
  have hc := J.isCompact_closedRegion.prod (isCompact_Icc (a := a) (b := b))
  apply compact_surface_eq (hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset) _ hs
  · rw [polygon_prism_frontier J hab.le]
    rintro x (hx|hx)
    · exact hx.2.elim (fun he => lo ⟨hx.1,he⟩) (fun he => hi ⟨hx.1,he⟩)
    · exact hw hx
  · obtain ⟨z,hz⟩ := J.carrier_nonempty
    exact ⟨(z,a),(polygon_prism_frontier J hab.le).symm.subset (Or.inr ⟨hz,le_rfl,hab.le⟩)⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
