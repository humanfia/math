-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/RepairCapChart.lean.
-- Adapted from o150/x0392 at 715ed45, RepairCapChart.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.LiftedSheetDisk
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.AnnulusCap

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (glue_compact_charts)
open Set Function Topology LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Lib.LiftedPolyhedra

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- Reparametrize only the compact inner disk by physical affine formulas.
Every exterior parameter, including the full outer annulus, stays fixed. -/
theorem repair_sheet_cap_chart {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) {T : Set Plane} (ct : IsCompact T)
    (g : C(T,Y)) (gi : Injective g) (J : PolygonalCircle) (within : J.closedRegion ⊆ T)
    (sheets : HasSheetPresentation q (g '' (Subtype.val ⁻¹' J.closedRegion)))
    (F : Finset (Plane →ᵃ[ℝ] R3)) (outer : ∀ z : T, z.val ∉ J.interiorRegion →
      ∃ L ∈ F, q (g z) = L z.val) :
    ∃ k : C(T,Y), Injective k ∧ range k = range g ∧
      (∀ z : T, z.val ∉ J.interiorRegion → k z = g z) ∧
      (∀ z : T, z.val ∈ J.closedRegion → k z ∈ g '' (Subtype.val ⁻¹' J.closedRegion)) ∧
      ∃ G : Finset (Plane →ᵃ[ℝ] R3), ∀ z : T, ∃ L ∈ G, q (k z) = L z.val := by
  classical
  let b := g.comp (ContinuousMap.inclusion within)
  have rb : range b = g '' (Subtype.val ⁻¹' J.closedRegion) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x.val,within x.property⟩,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x.val,hx⟩,rfl⟩
  let _ : CompactSpace J.closedRegion := isCompact_iff_compactSpace.mp J.isCompact_closedRegion
  let e := (b.continuous.isClosedEmbedding (gi.comp (inclusion_injective within))).isEmbedding.toHomeomorph
  have off {z : Plane} (hz : z ∈ J.carrier) : z ∉ J.interiorRegion := by
    rw [← J.frontier_interiorRegion] at hz
    exact fun h => hz.2 (J.isOpen_interiorRegion.interior_eq.symm ▸ h)
  obtain ⟨n,P,pres⟩ := sheets
  obtain ⟨d,mark,aff⟩ := TerminalModel.DiskModel.marked_sheet_disk hq P (pres.trans rb.symm) J e F
    (fun z hz => outer ⟨z.val,within z.property⟩ (off hz))
  let B := T \ J.interiorRegion
  have cb : IsCompact B := ct.inter_right J.isOpen_interiorRegion.isClosed_compl
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp cb
  let v := g.comp (ContinuousMap.inclusion (show B ⊆ T from sdiff_subset))
  let a := (v.continuous.isClosedEmbedding (gi.comp (inclusion_injective (show B ⊆ T from sdiff_subset)))).isEmbedding.toHomeomorph
  have cover : J.closedRegion ∪ B = T := by
    apply Subset.antisymm (union_subset within sdiff_subset)
    intro z hz
    by_cases h : z ∈ J.interiorRegion
    · exact Or.inl (J.closedRegion_eq_union ▸ Or.inl h)
    · exact Or.inr ⟨hz,h⟩
  have edge (z : J.closedRegion) (out : z.val ∉ J.interiorRegion) : z.val ∈ J.carrier :=
    (J.closedRegion_eq_union.subset z.property).resolve_left out
  have common (z : J.closedRegion) (w : B) : (d z).val = (a w).val ↔ z.val = w.val := by
    constructor
    · intro eq
      let t := e.symm (d z)
      have same : e t = d z := e.apply_symm_apply _
      have gw : g ⟨t.val,within t.property⟩ = g ⟨w.val,w.property.1⟩ :=
        (congrArg Subtype.val same).trans eq
      have tw : t.val = w.val := congrArg Subtype.val (gi gw)
      have tz : t = z := d.injective ((mark t (edge t (tw.symm ▸ w.property.2))).trans same)
      exact tz ▸ tw
    · intro zw
      have h := mark z (edge z (zw.symm ▸ w.property.2))
      exact (congrArg Subtype.val h).trans (congrArg g (Subtype.ext zw))
  obtain ⟨h,inC,inB⟩ := glue_compact_charts J.isCompact_closedRegion cb d a common
  let u := (Homeomorph.setCongr cover.symm).trans h
  let k : C(T,Y) := ⟨fun x => (u x).val,continuous_subtype_val.comp u.continuous⟩
  have kin (z : T) (inc : z.val ∈ J.closedRegion) : k z = (d ⟨z.val,inc⟩).val := inC _ inc
  have kout (z : T) (ex : z.val ∉ J.interiorRegion) : k z = g z := inB _ ⟨z.property,ex⟩
  have range_eq : range k = range g := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      rcases (u z).property with ⟨w,eq⟩|⟨w,eq⟩
      · exact ⟨⟨w.val,within w.property⟩,eq⟩
      · exact ⟨⟨w.val,w.property.1⟩,eq⟩
    · rintro ⟨z,rfl⟩
      have member : g z ∈ range b ∪ range v := by
        by_cases inc : z.val ∈ J.closedRegion
        · exact Or.inl ⟨⟨z.val,inc⟩,rfl⟩
        · have ex : z.val ∉ J.interiorRegion := fun hz => inc (J.closedRegion_eq_union ▸ Or.inl hz)
          exact Or.inr ⟨⟨z.val,z.property,ex⟩,rfl⟩
      obtain ⟨x,eq⟩ := u.surjective ⟨g z,member⟩
      exact ⟨x,congrArg Subtype.val eq⟩
  obtain ⟨G,form⟩ := aff.forward
  refine ⟨k,Subtype.val_injective.comp u.injective,range_eq,kout,fun z hz => ?_,G ∪ F,fun z => ?_⟩
  · rw [kin z hz,← rb]
    exact (d ⟨z.val,hz⟩).property
  · by_cases inc : z.val ∈ J.closedRegion
    · obtain ⟨L,hL,eq⟩ := form ⟨z.val,inc⟩
      exact ⟨L,Finset.mem_union_left _ hL,(congrArg q (kin z inc)).trans eq⟩
    · have ex : z.val ∉ J.interiorRegion := fun hz => inc (J.closedRegion_eq_union ▸ Or.inl hz)
      obtain ⟨L,hL,eq⟩ := outer z ex
      exact ⟨L,Finset.mem_union_right _ hL,(congrArg q (kout z ex)).trans eq⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
