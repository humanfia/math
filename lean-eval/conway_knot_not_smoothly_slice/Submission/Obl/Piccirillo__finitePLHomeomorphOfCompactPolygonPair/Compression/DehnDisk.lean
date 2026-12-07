-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/DehnDisk.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SquareCap
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.PolygonChart

/-! A finite singular polyhedral disk with a clean collar for a polygon
bounding an embedded topological disk. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.TorusChartGluing
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

/-- Data for applying a disk filling to the inside edge of a polygonal collar.
The outer edge is the model core. The protected part of the collar lies at
depth strictly less than one. -/
structure DiskCollarModel where
  side : Set R3
  lid : Set R3
  lower : Set R3
  normal : Square
  readLid : C(R3,Disk)
  sideCompact : IsCompact side
  lidCompact : IsCompact lid
  lowerCompact : IsCompact lower
  sideCuts : Submission.Lib.PolyhedralRegions.HasCutPlanes side
  lidCuts : Submission.Lib.PolyhedralRegions.HasCutPlanes lid
  sideTube : side ⊆ tube
  coreSide : core ⊆ side
  lowerSide : lower ⊆ side
  lowerDepth : ∀ ⦃x⦄, x ∈ lower → depth x < 1
  seam : ∀ ⦃x⦄, x ∈ side → x ∈ lid →
    ∃ z : Square, readLid x = includeSquare z ∧ (rimPoint (z,normal)).val = x

private def boxDiskModel : DiskCollarModel where
  side := capSides
  lid := capLid
  lower := lowerSides
  normal := verticalNormal
  readLid := lidParameter
  sideCompact := compact_capSides
  lidCompact := compact_capLid
  lowerCompact := compact_lowerSides
  sideCuts := cuts_capSides
  lidCuts := cuts_capLid
  sideTube := sides_in_tube
  coreSide := core_in_sides
  lowerSide := inter_subset_left
  lowerDepth := fun _ hx => (capSide_depth hx.1).trans_lt (hx.2.trans_lt (by norm_num))
  seam := fun _ hs ht => lidParameter_seam hs ht

/-- For a tube about the boundary of a topological disk, approximate the filling
outside the tube while preserving the vertical collar. Every point on the
lower half of that collar has a unique preimage in the entire disk model. -/
theorem collared_polyhedral_disk_on (M : DiskCollarModel) {D U : Set R3} (e : Chart D)
    (ha : e.HasAffineFormulas) (hU : IsOpen U) (he : e.carrier ⊆ U) (d : C(Disk,R3))
    (hu : range d ⊆ U) (hd : Injective d)
    (hm : range (fun z : Square => d (includeSquare z)) = e.mark) :
    ∃ f : C(R3,R3), AffineOnPolytopes f (M.side ∪ M.lid) ∧ MapsTo f (M.side ∪ M.lid) U ∧
      f '' core = e.mark ∧ InjOn f M.side ∧
      ∀ x ∈ M.lower, ∀ y ∈ (M.side ∪ M.lid), f x = f y → x = y := by
  classical
  obtain ⟨c,γ,y,hpl,hcore,front,hpar,hγ⟩ :=
    polyhedral_compressing_direction e M.normal ha he d hu hd hm
  obtain ⟨fill,hfill⟩ := disk_extension_of_contraction γ y hγ
  let side (x : R3) := if h : x ∈ tube then (c ⟨x,h⟩).val else 0
  have onTube {x : R3} (hx : x ∈ tube) : side x = (c ⟨x,hx⟩).val := dite_eq_left hx
  have cSide : ContinuousOn side tube := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp c.continuous).congr (fun x => (onTube x.property).symm))
  let top : C(R3,R3) := ⟨fun x => (fill (M.readLid x)).val,
    continuous_subtype_val.comp (fill.continuous.comp M.readLid.continuous)⟩
  have seam {x : R3} (hs : x ∈ M.side) (ht : x ∈ M.lid) : side x = top x := by
    obtain ⟨z,hz,hmz⟩ := M.seam hs ht
    rw [onTube (M.sideTube hs)]
    change _ = (fill (M.readLid x)).val
    rw [hz,hfill,hpar]
    exact congrArg (fun t : tube => (c t).val) (Subtype.ext hmz.symm)
  let h := M.side.piecewise side top
  have hs : EqOn h side M.side := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have ht : EqOn h top M.lid := by
    intro x hx
    by_cases hh : x ∈ M.side
    · exact (hs hh).trans (seam hh hx)
    · exact piecewise_eq_of_notMem _ _ _ hh
  have hc : ContinuousOn h (M.side ∪ M.lid) :=
    ((cSide.mono M.sideTube).congr hs).union_of_isClosed (top.continuous.continuousOn.congr ht)
      M.sideCompact.isClosed M.lidCompact.isClosed
  obtain ⟨A,hA⟩ := hpl
  have aff := affineOnPolytopes_of_selection M.sideCompact M.sideCuts
    (hc.mono (show M.side ⊆ (M.side ∪ M.lid) from subset_union_left)) A (by
      intro x hx
      have htube := M.sideTube hx
      obtain ⟨L,hL,eq⟩ := hA ⟨x,htube⟩ htube
      exact ⟨L,hL,(hs hx).trans ((onTube htube).trans eq)⟩)
  let Z := h '' M.lower
  have Zc : IsCompact Z := M.lowerCompact.image_of_continuousOn
    (hc.mono (M.lowerSide.trans subset_union_left))
  have Zi : Z ⊆ interior e.carrier := by
    rintro _ ⟨x,hx,rfl⟩
    have xt := M.sideTube (M.lowerSide hx)
    rw [hs (M.lowerSide hx),onTube xt]
    by_contra hf
    have f₀ : x ∈ frontier tube := (front ⟨x,xt⟩).mpr ⟨subset_closure (c _).property,hf⟩
    rw [frontier_tube] at f₀
    exact (M.lowerDepth hx).ne f₀
  have clear : h '' M.lid ⊆ U \ Z := by
    rintro _ ⟨x,hx,rfl⟩
    rw [ht hx]
    exact ⟨(fill (M.readLid x)).property.1,fun hbad => (fill (M.readLid x)).property.2 (Zi hbad)⟩
  obtain ⟨δ,hδ,room⟩ := (M.lidCompact.image_of_continuousOn
    (hc.mono subset_union_right)).exists_thickening_subset_open (hU.sdiff Zc.isClosed) clear
  obtain ⟨f,fs,fp,near⟩ := approximate_relative_polyhedron (M.sideCompact.union M.lidCompact)
    (M.sideCuts.union M.lidCuts) M.sideCuts subset_union_left hc aff hδ
  have sideFormula {x : R3} (hx : x ∈ M.side) :
      f x = (c ⟨x,M.sideTube hx⟩).val := (fs hx).trans ((hs hx).trans (onTube _))
  have lidClear : MapsTo f M.lid (U \ Z) := by
    intro x hx
    exact room (mem_thickening_iff.mpr ⟨h x,mem_image_of_mem h hx,near x (Or.inr hx)⟩)
  have inj : InjOn f M.side := by
    intro x hx q hq hh
    rw [sideFormula hx,sideFormula hq] at hh
    exact congrArg (fun t : tube => t.val) (c.injective (Subtype.ext hh))
  refine ⟨f,fp,fun x hx => ?_,?_,inj,?_⟩
  · rcases hx with hs|ht
    · rw [sideFormula hs]
      exact he (c _).property
    · exact (lidClear ht).1
  · ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [sideFormula (M.coreSide hx)]
      exact (hcore _).mp hx
    · intro hv
      let q : e.carrier := ⟨v,interior_subset (chart_mark_interior e hv)⟩
      let x := c.symm q
      have eq : (c x).val = v := congrArg Subtype.val (c.apply_symm_apply q)
      have hx : x.val ∈ core := (hcore x).mpr (eq.symm ▸ hv)
      exact ⟨x.val,hx,(sideFormula (M.coreSide hx)).trans eq⟩
  · intro x hx q hq hh
    rcases hq with sq|tq
    · exact inj (M.lowerSide hx) sq hh
    · have hmem : f x ∈ Z := fs (M.lowerSide hx) ▸ mem_image_of_mem h hx
      exact False.elim ((lidClear tq).2 (hh ▸ hmem))

/-- For a tube about the boundary of a topological disk, approximate the filling
outside the tube while preserving the vertical collar. Every point on the
lower half of that collar has a unique preimage in the entire disk model. -/
theorem collared_polyhedral_disk_of_chart {D U : Set R3} (e : Chart D)
    (ha : e.HasAffineFormulas) (hU : IsOpen U) (he : e.carrier ⊆ U) (d : C(Disk,R3))
    (hu : range d ⊆ U) (hd : Injective d)
    (hm : range (fun z : Square => d (includeSquare z)) = e.mark) :
    ∃ f : C(R3,R3), AffineOnPolytopes f squareCap ∧ MapsTo f squareCap U ∧
      f '' core = e.mark ∧ InjOn f capSides ∧
      ∀ x ∈ lowerSides, ∀ y ∈ squareCap, f x = f y → x = y :=
  collared_polyhedral_disk_on boxDiskModel e ha hU he d hu hd hm

/-- Every polygon bounding an embedded disk in an open set has a finite
polyhedral singular spanning disk there. Its whole boundary collar is embedded
and its lower half is disjoint from every other sheet. -/
theorem collared_polyhedral_disk_of_polygon {P : PLKnot} (hP : P.IsSimple)
    {U : Set R3} (hU : IsOpen U) (d : C(Disk,R3)) (hu : range d ⊆ U) (hd : Injective d)
    (hm : range (fun z : Square => d (includeSquare z)) = P.image) :
    ∃ f : C(R3,R3), AffineOnPolytopes f squareCap ∧ MapsTo f squareCap U ∧
      f '' core = P.image ∧ InjOn f capSides ∧
      ∀ x ∈ lowerSides, ∀ y ∈ squareCap, f x = f y → x = y := by
  have pin : P.image ⊆ U := by
    rw [← hm]
    rintro _ ⟨z,rfl⟩
    exact hu (mem_range_self _)
  obtain ⟨e,em,ha⟩ := Piccirillo__productTubeOfEdgeCircle.TubeModel.chart_of_polygon hP
    (hU.interior_eq.symm ▸ pin)
  exact em ▸ collared_polyhedral_disk_of_chart e ha hU (e.inside.trans interior_subset) d hu hd (hm.trans em.symm)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
