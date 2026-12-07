-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/OriginalSections.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutHistory

/-! Recognizing the original complete slice circles behind all retained disk markings. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- A polygonal circle contained in another one is the entire circle. -/
theorem equal_circles_of_subset (J K : PolygonalCircle) (h : J.carrier ⊆ K.carrier) :
    J.carrier = K.carrier := by
  have parts {T : Set SlicePlane} (hc : IsPreconnected T) (hk : T ⊆ K.carrierᶜ) :
      T ⊆ J.interiorRegion ∨ T ⊆ J.exteriorRegion := by
    apply hc.subset_or_subset J.isOpen_interiorRegion J.isOpen_exteriorRegion J.disjoint_interior_exterior
    rw [J.interior_union_exterior]
    exact hk.trans (compl_subset_compl.mpr h)
  have ho := parts K.isConnected_exteriorRegion.isPreconnected (K.interior_union_exterior ▸ subset_union_right)
  have houter := ho.resolve_left (fun hh => K.not_isBounded_exteriorRegion (J.isBounded_interiorRegion.subset hh))
  have hin := parts K.isConnected_interiorRegion.isPreconnected (K.interior_union_exterior ▸ subset_union_left)
  have hinner := hin.resolve_right (fun hh => by
    have hthin : J.interiorRegion ⊆ K.carrier := by
      intro z hz
      by_contra hn
      have hs : z ∈ K.interiorRegion ∪ K.exteriorRegion := K.interior_union_exterior.symm ▸ hn
      exact disjoint_left.mp J.disjoint_interior_exterior hz (hs.elim (fun hi => hh hi) (fun he => houter he))
    have hthin' := interior_maximal hthin J.isOpen_interiorRegion
    rw [K.interior_carrier] at hthin'
    exact J.isConnected_interiorRegion.nonempty.ne_empty (eq_empty_iff_forall_notMem.mpr fun _ hz => hthin' hz))
  have he : J.closedRegion = K.closedRegion := by
    refine Subset.antisymm ?_ (closure_mono hinner)
    intro z hz
    by_contra hK
    have hk : z ∉ K.carrier := fun hk => hK (K.closedRegion_eq_union ▸ Or.inr hk)
    have hm : z ∈ K.interiorRegion ∪ K.exteriorRegion := K.interior_union_exterior.symm ▸ hk
    have hext := hm.resolve_left (fun hi => hK (subset_closure hi))
    exact disjoint_left.mp J.disjoint_closedRegion_exteriorRegion hz (houter hext)
  exact J.frontier_closedRegion.symm.trans ((congrArg frontier he).trans K.frontier_closedRegion)

theorem PolygonSection.index_of_circle {ι : Type*} [Finite ι] {V : Set SlicePlane}
    {P : ι → PolygonalCircle} (h : PolygonSection V P) (J : PolygonalCircle) (hj : J.carrier ⊆ V) :
    ∃ i, J.carrier = (P i).carrier := by
  obtain ⟨i,hi⟩ := h.component_of_connected J.isConnected_carrier hj
  exact ⟨i,equal_circles_of_subset J (P i) hi⟩

theorem CutHistory.rim_original {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    {a : HorizontalDisk} (ha : a ∈ h.caps) : a.rim q ⊆ O :=
  (h.meet a ha).symm.subset.trans (inter_subset_left.trans h.wall_subset)

/-- Each cap rim is one of the complete original section circles at that height. -/
theorem CutHistory.original_circle {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    {a : HorizontalDisk} (ha : a ∈ h.caps) {ι : Type*} [Finite ι] {P : ι → PolygonalCircle}
    (hp : PolygonSection ((level q a.1) ⁻¹' O) P) : ∃ i, a.2.carrier = (P i).carrier :=
  hp.index_of_circle a.2 (image_subset_iff.mp (h.rim_original ha))

/-- Off the old cap planes the retained surface is both open and closed in the original
one. The ambient restriction V may be any set of points outside those planes. -/
theorem CutHistory.clopen_off_caps {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    (V : Set R3) (hV : ∀ x ∈ V, height q x ∉ Prod.fst '' h.caps) :
    IsClopen (Subtype.val ⁻¹' S : Set ↥(O ∩ V : Set R3)) := by
  have he : (Subtype.val ⁻¹' S : Set ↥(O ∩ V : Set R3)) = Subtype.val ⁻¹' h.wall := by
    ext x
    exact ⟨fun hx => h.at_fresh (hV x.val x.2.2) hx rfl,fun hx => h.wall_in hx⟩
  rw [he]
  refine ⟨h.wall_closed.preimage continuous_subtype_val,isOpen_iff_mem_nhds.mpr ?_⟩
  intro x hx
  have hr (a : HorizontalDisk) (ha : a ∈ h.caps) (hz : x.val ∈ a.rim q) : False :=
    hV _ x.2.2 ⟨a,ha,(HorizontalDisk.height_on (a.rim_subset q hz)).symm⟩
  have hl := h.locally_original x.val hx hr
  filter_upwards [continuous_subtype_val.continuousAt.eventually hl] with y hy
  exact hy.mpr y.2.1

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
