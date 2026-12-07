-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/RegionSheets.lean.
-- Adapted from o150/x0392 at 715ed45, RegionSheets.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.AdaptedNeighborhood

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

private theorem cell_on_marked_sheet {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocallyInjective q) (P Q : PolyhedralSheet q)
    (A : Arrangement) (pfit : IsUnionOfCells A P.base) (qfit : IsUnionOfCells A Q.base)
    {x : R3} (hx : x ∈ P.base) (hit : P.sectionMap x ∈ Q.image) :
    MapsTo P.sectionMap (Dc A x) Q.image := by
  obtain ⟨z,hz,eq⟩ := hit
  have zx : z = x := (Q.project z hz).symm.trans ((congrArg q eq).trans (P.project x hx))
  subst z
  have psub := pfit x hx
  have qsub := qfit x hz
  have agree := (T2Space.isSeparatedMap q).eqOn_of_comp_eqOn hq (Dc_convex x).isPreconnected
    (P.continuous.mono psub) (Q.continuous.mono qsub)
    (fun z h => (P.project z (psub h)).trans (Q.project z (qsub h)).symm) (self_mem_Dc x) eq.symm
  exact fun z hz => ⟨z,qsub hz,(agree hz).symm⟩

private theorem cuts_on_region_sheet {Y ι : Type*} [TopologicalSpace Y] [T2Space Y] [Finite ι]
    {q : Y → R3} (hq : IsLocallyInjective q) (P : PolyhedralSheet q) (Q : ι → PolyhedralSheet q)
    {B C : Set Y} (pc : P.image ⊆ B) (cl : IsClosed C) (mark : B ∩ (⋃ i, (Q i).image) ⊆ C)
    (cut : ∀ z ∈ frontier (Subtype.val ⁻¹' C : Set B), z.val ∈ ⋃ i, (Q i).image) :
    HasCutPlanes (P.base ∩ P.sectionMap ⁻¹' C) := by
  classical
  obtain ⟨F,pfit⟩ := P.cuts
  obtain ⟨G,qfit⟩ := HasCutPlanes.finite_family (fun i => (Q i).base) (fun i => (Q i).cuts)
  refine ⟨F ∪ G,fun A h x hx => ?_⟩
  obtain ⟨hf,hg⟩ := Finset.union_subset_iff.mp h
  have closes := P.continuous.preimage_isClosed_of_isClosed P.compact.isClosed cl
  have base := pfit A hf x hx.1
  have onmark {z : R3} (zb : z ∈ P.base) (zm : P.sectionMap z ∈ ⋃ i, (Q i).image) :
      MapsTo P.sectionMap (Dc A z) (⋃ i, (Q i).image) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp zm
    exact (cell_on_marked_sheet hq P (Q i) A (pfit A hf) (qfit A hg i) zb hi).mono_right
      (subset_iUnion (fun j => (Q j).image) i)
  by_cases marked : P.sectionMap x ∈ ⋃ i, (Q i).image
  · exact fun z hz => ⟨base hz,mark ⟨pc ⟨z,base hz,rfl⟩,onmark hx.1 marked hz⟩⟩
  let W := Cc A x
  have wb : W ⊆ P.base := (Cc_subset_Dc x).trans base
  let a (w : W) : B := ⟨P.sectionMap w.val,pc ⟨w.val,wb w.property,rfl⟩⟩
  have ca : Continuous a :=
    (continuousOn_iff_continuous_domRestrict.mp (P.continuous.mono wb)).subtype_mk _
  let H := (Subtype.val ⁻¹' C : Set B)
  have ch : IsClosed H := cl.preimage continuous_subtype_val
  have free (w : W) : a w ∉ frontier H := by
    intro edge
    have touch := onmark (wb w.property) (cut (a w) edge)
    have atx : x ∈ Dc A w.val := (Dc_eq_of_mem_Cc w.property).symm ▸ self_mem_Dc x
    exact marked (touch atx)
  have sep : range a ⊆ interior H ∪ Hᶜ := by
    rintro _ ⟨w,rfl⟩
    by_cases hw : a w ∈ H
    · exact Or.inl (by by_contra h; exact free w ⟨subset_closure hw,h⟩)
    · exact Or.inr hw
  let _ : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp (convex_open_cell A x).isPreconnected
  have side := (isPreconnected_range ca).subset_or_subset isOpen_interior ch.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) sep
  have full : Cc A x ⊆ P.base ∩ P.sectionMap ⁻¹' C := by
    rcases side with pos | neg
    · exact fun z hz => ⟨wb hz,(show a ⟨z,hz⟩ ∈ H from interior_subset (pos (mem_range_self (⟨z,hz⟩ : W))))⟩
    · exact False.elim (neg (mem_range_self (⟨x,self_mem_Cc x⟩ : W)) hx.2)
  exact (closed_cell_subset_closure A x).trans (closure_minimal full closes)

/-- A closed part of a finite polyhedral surface is polyhedral if it
contains a polyhedral mark covering its relative frontier. This applies
also to surfaces upstairs in a covering space. -/
theorem sheets_of_marked_relative_frontier {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocallyInjective q) {B C R : Set Y}
    (ambient : HasSheetPresentation q B) (rim : HasSheetPresentation q R)
    (cl : IsClosed C) (sub : C ⊆ B) (mark : B ∩ R ⊆ C)
    (cut : ∀ z ∈ frontier (Subtype.val ⁻¹' C : Set B), z.val ∈ R) :
    HasSheetPresentation q C := by
  obtain ⟨n,P,p⟩ := ambient
  obtain ⟨m,Q,rfl⟩ := rim
  have pc (i : Fin n) : (P i).image ⊆ B := p ▸ subset_iUnion (fun j => (P j).image) i
  let K (i : Fin n) : PolyhedralSheet q := {
    base := (P i).base ∩ (P i).sectionMap ⁻¹' C
    compact := (P i).compact.of_isClosed_subset
      ((P i).continuous.preimage_isClosed_of_isClosed (P i).compact.isClosed cl) inter_subset_left
    cuts := cuts_on_region_sheet hq (P i) Q (pc i) cl mark cut
    sectionMap := (P i).sectionMap
    continuous := (P i).continuous.mono inter_subset_left
    project := fun z hz => (P i).project z hz.1 }
  refine ⟨n,K,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    exact hx.2
  · intro y hy
    obtain ⟨i,x,hx,eq⟩ := mem_iUnion.mp (p.symm ▸ sub hy)
    have inside : (P i).sectionMap x ∈ C := eq.symm ▸ hy
    exact mem_iUnion.mpr ⟨i,x,⟨hx,inside⟩,eq⟩

theorem HasSheetPresentation.compact {Y : Type*} [TopologicalSpace Y] {q : Y → R3}
    {S : Set Y} (h : HasSheetPresentation q S) : IsCompact S := by
  obtain ⟨n,P,rfl⟩ := h
  exact isCompact_iUnion (fun i => (P i).compact_image)

/-- Intersections of lifted sheet families remain polyhedral, including
overlaps of sheets whose projections coincide. -/
theorem HasSheetPresentation.inter {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocallyInjective q) {S T : Set Y}
    (s : HasSheetPresentation q S) (t : HasSheetPresentation q T) :
    HasSheetPresentation q (S ∩ T) := by
  have cl := s.compact.isClosed.inter t.compact.isClosed
  apply sheets_of_marked_relative_frontier hq s t cl inter_subset_left Subset.rfl
  intro z hz
  exact ((cl.preimage continuous_subtype_val).frontier_subset hz).2

theorem HasSheetPresentation.union {Y : Type*} [TopologicalSpace Y] {q : Y → R3}
    {S T : Set Y} (s : HasSheetPresentation q S) (t : HasSheetPresentation q T) :
    HasSheetPresentation q (S ∪ T) := by
  obtain ⟨n,P,rfl⟩ := s
  obtain ⟨m,Q,rfl⟩ := t
  let R := Sum.elim P Q
  let e := (Fintype.equivFin (Fin n ⊕ Fin m)).symm
  refine ⟨_,fun i => R (e i),?_⟩
  rw [e.surjective.iUnion_comp (fun i => (R i).image)]
  exact iUnion_sum (s := fun i => (R i).image)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
