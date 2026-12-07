-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/ResolveMarkings.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/ResolveMarkings.lean.
-- Adapted from LOT o011, branch x0254, 8fc1d1d, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/ResolveMarkings.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.GermResolution
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ExtendPairings
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.MarkedPolygons

/-! Resolve the immersed polygonal disk in its given planar parameters. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Piccirillo__plBallOfPolyhedralBoundaryImage (DiskPlane ChartFormulas)
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints (MarkedPolygons)
open CapAttachments (PhysicalFormulas)
open LeanEval.KnotTheory (R3)

noncomputable section

variable {Y E : Type*} {D : Set DiskPlane} {f : DiskPlane → Y} (C : MarkedPolygons D f)
  (outer : PolygonalCircle) (region : outer.closedRegion = D) (A : PairedIndex C.Index C.mate)

def markedFamily : NestedPolygons (A.Orbit × Bool) :=
  A.polygons outer C.circle (fun i => region ▸ C.deep i) C.disjoint

theorem caps_of_marking : Nonempty (PairedCaps (markedFamily C outer region A) f) := by
  let J := markedFamily C outer region A
  have shift (i : A.Orbit × Bool) : (C.circle (C.mate (A.name i))).carrier = J.rim (some (partner A.Orbit i)) :=
    congrArg (fun j => (C.circle j).carrier) (A.flip i)
  let mark (i : A.Orbit × Bool) : J.rim (some i) ≃ₜ J.rim (some (partner A.Orbit i)) :=
    (C.partner (A.name i)).trans (Homeomorph.setCongr (shift i))
  apply paired_caps_of_marked_rims J mark
  · intro i
    obtain ⟨F,hF⟩ := C.inverseAffine (A.name i)
    exact ⟨F,fun x => hF ((Homeomorph.setCongr (shift i)).symm x)⟩
  · intro i x
    exact C.partner_value (A.name i) x
  · intro i x hx y hy eq
    rcases C.exact_partner (A.name i) ⟨x,hx⟩ (C.carrier_in _ hy) eq with same|other
    · exact same.symm
    · exact (disjoint_left.mp (C.disjoint (C.distinct (A.name i)).symm) hy (other ▸ (C.partner _ ⟨x,hx⟩).property)).elim
  · intro x hx y hy eq ne
    obtain ⟨j,a,ha,hb⟩ := ((C.coincidences x (region ▸ hx) y (region ▸ hy)).mp eq).resolve_left ne
    obtain ⟨i,rfl⟩ := A.name.surjective j
    exact ⟨i,ha ▸ a.property,hb ▸ shift i ▸ (C.partner (A.name i) a).property⟩

variable [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Y → E}

include outer region in
/-- Turning a finite paired polygon diagram into a PL embedded disk preserves
the specified open image constraint and the original boundary parametrization. -/
theorem resolve_marking {position : Y → R3} (loc : IsLocalHomeomorph position)
    (cf : ContinuousOn f D) (fml : PhysicalFormulas q (D.domRestrict f))
    (tubes : ∀ i, Nonempty (SheetTube q f (C.circle i) (C.circle (C.mate i))))
    {U : Set Y} (op : IsOpen U) (around : ∀ i, f '' (C.circle i).carrier ⊆ U) :
    ∃ g : DiskPlane → Y, ContinuousOn g D ∧ InjOn g D ∧ EqOn g f (frontier D) ∧
      g '' D ⊆ f '' D ∪ U ∧ PhysicalFormulas q (D.domRestrict g) := by
  classical
  subst D
  let := C.finite
  obtain ⟨A⟩ := has_paired_index C.involutive C.distinct
  let : Finite A.Orbit := A.finite_orbit
  let J := markedFamily C outer rfl A
  obtain ⟨P⟩ := caps_of_marking C outer rfl A
  have germs (c : A.Orbit) : Nonempty (ComponentGerm q P c) := by
    obtain ⟨T⟩ := tubes (A.name (c,true))
    have e : C.mate (A.name (c,true)) = A.name (c,false) := A.flip _
    rw [e] at T
    exact ⟨⟨T⟩⟩
  obtain ⟨g,cg,inject,aff,fixed,within⟩ := resolve_germs P loc cf fml
    (fun c => (germs c).some) op (fun c => around (A.name (c,true)))
  let h (x : DiskPlane) := if hx : x ∈ J.cap none then g ⟨x,hx⟩ else f x
  have read (x : J.cap none) : h x.val = g x := dite_eq_left x.property
  have cd : ContinuousOn h (J.cap none) := continuousOn_iff_continuous_domRestrict.mpr (cg.congr (fun x => (read x).symm))
  refine ⟨h,cd,?_,?_,?_,?_⟩
  · intro x hx y hy eq
    let a : J.cap none := ⟨x,hx⟩
    let b : J.cap none := ⟨y,hy⟩
    exact congrArg Subtype.val (inject ((read a).symm.trans (eq.trans (read b))))
  · intro x hx
    have rim : x ∈ J.rim none := by
      change x ∈ outer.carrier
      rwa [← outer.frontier_closedRegion]
    let a : J.cap none := ⟨x,J.rim_in_cap _ rim⟩
    exact (read a).trans (fixed a rim)
  · rintro _ ⟨x,hx,rfl⟩
    let a : J.cap none := ⟨x,hx⟩
    exact read a ▸ within (mem_range_self a)
  · obtain ⟨F,hF⟩ := aff
    refine ⟨F,fun x => ?_⟩
    let a : J.cap none := ⟨x.val,x.property⟩
    obtain ⟨L,hL,eq⟩ := hF a
    exact ⟨L,hL,(congrArg q (read a)).trans eq⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
