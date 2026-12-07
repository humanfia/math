-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/TubeInterior.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/TubeInterior.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/TubeInterior.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TubeFibers
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart

/-! Interior points of a tube over an embedded arc in a locally Euclidean space. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology LeanEval.KnotTheory
open Piccirillo__productTubeOfEdgeCircle.TubeModel (open_image)
open SpatialPrism (square)

noncomputable section

/-- A continuous injection of an open Euclidean parameter set has open
image in a space locally projected to three-space. -/
theorem open_range_three {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (d : X ≃ₜ R3) {q : Y → R3} (hq : IsLocalHomeomorph q) {U : Set X}
    (op : IsOpen U) (f : U → Y) (c : Continuous f) (inj : Injective f) : IsOpen (range f) := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a,rfl⟩
  obtain ⟨H,ha,Hq⟩ := hq (f a)
  let W := f ⁻¹' H.source
  have openW : IsOpen W := H.open_source.preimage c
  let V := d '' (Subtype.val '' W)
  have openV : IsOpen V := d.isOpenMap _ (op.isOpenMap_subtype_val _ openW)
  let g (x : R3) := if h : d.symm x ∈ U then q (f ⟨d.symm x,h⟩) else 0
  have evaluate (x : U) : g (d x.val) = q (f x) := by simp [g,x.property]
  have back (x : V) : d.symm x.val ∈ U := by
    obtain ⟨_,⟨z,_,rfl⟩,eq⟩ := x.property
    rw [← eq,d.symm_apply_apply]
    exact z.property
  let take (x : V) : U := ⟨d.symm x.val,back x⟩
  have takeW (x : V) : f (take x) ∈ H.source := by
    obtain ⟨_,⟨z,hz,rfl⟩,eq⟩ := x.property
    have ez : take x = z := Subtype.ext (by change d.symm x.val = z.val; rw [← eq,d.symm_apply_apply])
    exact ez ▸ hz
  have cTake : Continuous take := (d.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have rep (x : V) : g x.val = q (f (take x)) := dite_eq_left (back x)
  have cg : ContinuousOn g V := continuousOn_iff_continuous_domRestrict.mpr
    ((hq.continuous.comp (c.comp cTake)).congr fun x => (rep x).symm)
  have ig : InjOn g V := by
    intro x hx y hy eq
    let u : V := ⟨x,hx⟩
    let v : V := ⟨y,hy⟩
    have ef : q (f (take u)) = q (f (take v)) := (rep u).symm.trans (eq.trans (rep v))
    have ex := inj (H.injOn (takeW u) (takeW v) ((congrFun Hq _).symm.trans (ef.trans (congrFun Hq _))))
    exact d.symm.injective (congrArg Subtype.val ex)
  have baseOpen := open_image openV cg ig
  have point : q (f a) ∈ g '' V :=
    ⟨d a.val,mem_image_of_mem d (mem_image_of_mem Subtype.val (show a ∈ W from ha)),evaluate a⟩
  have nb := (H.open_source.inter (baseOpen.preimage hq.continuous)).mem_nhds
    (show f a ∈ H.source ∩ q ⁻¹' (g '' V) from ⟨ha,point⟩)
  apply Filter.mem_of_superset nb
  rintro y ⟨hy,z,hz,eq⟩
  let v : V := ⟨z,hz⟩
  have same : q (f (take v)) = q y := (rep v).symm.trans eq
  exact ⟨take v,H.injOn (takeW v) hy ((congrFun Hq _).symm.trans (same.trans (congrFun Hq _)))⟩

/-- The curve contains an open arc through each of its points. Its
parameter interval need not have a specified length or speed. -/
def HasCoreArcs {Y : Type*} [TopologicalSpace Y] (K : Set Y) : Prop :=
  ∀ y ∈ K, ∃ (U : Set ℝ) (_ : IsOpen U) (f : U → Y), Continuous f ∧ Injective f ∧ y ∈ range f ∧ range f ⊆ K

theorem tube_inner_mem {Y : Type*} [TopologicalSpace Y] {q : Y → R3} (hq : IsLocalHomeomorph q)
    {K P : Set Y} {ε : ℝ} (arcs : HasCoreArcs K) (chart : (K ×ˢ square ε) ≃ₜ P)
    (p : K ×ˢ square ε) (inside : p.val.2 ∈ interior (square ε)) : (chart p).val ∈ interior P := by
  obtain ⟨U,op,f,c,inj,⟨t,eq⟩,along⟩ := arcs p.val.1 p.property.1
  let V := U ×ˢ interior (square ε)
  let z (v : V) : K ×ˢ square ε :=
    ⟨(f ⟨v.val.1,v.property.1⟩,v.val.2),along (mem_range_self _),interior_subset v.property.2⟩
  have cz : Continuous z := ((c.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have iz : Injective z := by
    intro x y h
    have first := inj (congrArg (fun a : K ×ˢ square ε => a.val.1) h)
    exact Subtype.ext (Prod.ext (congrArg Subtype.val first) (congrArg (fun a : K ×ˢ square ε => a.val.2) h))
  let d := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × (ℝ × ℝ)) (F := R3)
    (by simp [Module.finrank_prod,R3])).toHomeomorph
  have oo := open_range_three d hq (op.prod isOpen_interior) (fun v => (chart (z v)).val)
    (continuous_subtype_val.comp (chart.continuous.comp cz)) (Subtype.val_injective.comp (chart.injective.comp iz))
  have subimage : range (fun v : V => (chart (z v)).val) ⊆ P := by
    rintro _ ⟨v,rfl⟩
    exact (chart (z v)).property
  apply interior_maximal subimage oo
  let x : V := ⟨(t.val,p.val.2),t.property,inside⟩
  have ex : z x = p := Subtype.ext (Prod.ext eq rfl)
  exact ⟨x,congrArg (fun w => (chart w).val) ex⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
