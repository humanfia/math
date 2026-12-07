-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/SheetPatch.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/SheetPatch.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/SheetPatch.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.AxisCrossing
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TubeRestriction

/-! Coorienting each actual sheet inside a fixed marked product neighborhood. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open Piccirillo__plBallOfPolyhedralBoundaryImage (DiskPlane)
open Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

noncomputable section

def takeAxis (first : Bool) (w : ℝ × ℝ) : ℝ := if first then w.1 else w.2

theorem continuous_takeAxis (s : Bool) : Continuous (takeAxis s) := by
  cases s
  · exact continuous_snd
  · exact continuous_fst

private theorem pair_from_axes (s : Bool) {v w : ℝ × ℝ} (eq : takeAxis s v = takeAxis s w)
    (otherV : takeAxis (!s) v = 0) (otherW : takeAxis (!s) w = 0) : v = w := by
  cases s
  · exact Prod.ext (otherV.trans otherW.symm) eq
  · exact Prod.ext eq (otherV.trans otherW.symm)

variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Y → E} {K P : Set Y} {ε : ℝ}

namespace ProjectedTube
variable (T : ProjectedTube q K P ε)

def scalar (s : Bool) (y : Y) : ℝ := by
  classical
  exact if h : y ∈ P then takeAxis s (T.chart.symm ⟨y,h⟩).val.2 else 0

theorem scalar_in (s : Bool) (x : P) : T.scalar s x.val = takeAxis s (T.chart.symm x).val.2 :=
  dite_eq_left x.property

end ProjectedTube

/-- On one open source patch a single locally embedded sheet occupies one
axis. The zero section is its entire marked polygon in this patch. -/
structure SheetPatch (T : ProjectedTube q K P ε) (f : DiskPlane → Y) (J : PolygonalCircle) (s : Bool) where
  domain : Set DiskPlane
  isOpen : IsOpen domain
  contains : J.carrier ⊆ domain
  into : MapsTo f domain P
  continuousOn : ContinuousOn f domain
  injOn : InjOn f domain
  flat : ∀ x ∈ domain, T.scalar (!s) (f x) = 0
  rim : ∀ x ∈ domain, T.scalar s (f x) = 0 ↔ x ∈ J.carrier

namespace SheetPatch

variable {T : ProjectedTube q K P ε} {f : DiskPlane → Y} {J : PolygonalCircle} {s : Bool}
    (B : SheetPatch T f J s)

def restrict {U : Set DiskPlane} (op : IsOpen U) (ju : J.carrier ⊆ U) (ub : U ⊆ B.domain) :
    SheetPatch T f J s :=
  ⟨U,op,ju,B.into.mono_left ub,B.continuousOn.mono ub,B.injOn.mono ub,fun x hx => B.flat x (ub hx),
    fun x hx => B.rim x (ub hx)⟩

/-- Compactness, planar invariance of domain, and the two connected sides
of the source polygon select a single sign on a whole open collar. -/
theorem signed_collar (mark : K ≃ₜ J.carrier) : ∃ (W : Set DiskPlane) (keep : Bool),
    IsOpen W ∧ J.carrier ⊆ W ∧ W ⊆ B.domain ∧ ∀ x ∈ W,
    (x ∈ J.closedRegion → orientedAxis keep (T.scalar s (f x)) ≤ 0) ∧
    (x ∉ J.closedRegion → 0 ≤ orientedAxis keep (T.scalar s (f x))) := by
  let h (x : DiskPlane) := T.scalar s (f x)
  have coord (U : Set DiskPlane) (sub : U ⊆ B.domain) : Continuous (fun x : U =>
      T.chart.symm ⟨f x.val,B.into (sub x.property)⟩) :=
    T.chart.symm.continuous.comp ((continuousOn_iff_continuous_domRestrict.mp (B.continuousOn.mono sub)).subtype_mk _)
  have formula (x : DiskPlane) (hx : x ∈ B.domain) :
      h x = takeAxis s (T.chart.symm ⟨f x,B.into hx⟩).val.2 := T.scalar_in s ⟨f x,B.into hx⟩
  have ch : ContinuousOn h B.domain := continuousOn_iff_continuous_domRestrict.mpr
    (((continuous_takeAxis s).comp (continuous_snd.comp (continuous_subtype_val.comp (coord B.domain Subset.rfl)))).congr
      (fun x => (formula _ x.property).symm))
  apply polygon_collar_sign J B.isOpen B.contains ch B.rim
  intro W ow jw sub
  obtain ⟨d,cd,injD,unit⟩ := direction_on_core J mark
  let z (x : W) := T.chart.symm ⟨f x.val,B.into (sub x.property)⟩
  let base (x : W) : K := ⟨(z x).val.1,(z x).property.1⟩
  let dir (x : W) := d (base x)
  have cdir : Continuous dir := cd.comp (((continuous_fst.comp (continuous_subtype_val.comp (coord W sub))).subtype_mk _))
  have recover : Injective (fun x : W => (dir x,h x.val)) := by
    intro x y e
    have along := congrArg Subtype.val (injD (congrArg Prod.fst e : d (base x) = d (base y)))
    have reading (x : W) : takeAxis (!s) (z x).val.2 = 0 :=
      (T.scalar_in (!s) ⟨f x.val,B.into (sub x.property)⟩).symm.trans (B.flat _ (sub x.property))
    have xy : (z x).val.2 = (z y).val.2 := pair_from_axes s
      ((formula _ (sub x.property)).symm.trans ((congrArg Prod.snd e).trans (formula _ (sub y.property)))) (reading x) (reading y)
    have zeq : z x = z y := Subtype.ext (Prod.ext along xy)
    exact Subtype.ext (B.injOn (sub x.property) (sub y.property) (congrArg Subtype.val (T.chart.symm.injective zeq)))
  let p : W := ⟨J.vertex 0,jw (J.vertex_mem_carrier 0)⟩
  have margin (x : W) : 0 < (ε+1)+h x.val := by
    have bound : -ε ≤ takeAxis s (z x).val.2 := by
      have a := (z x).property.2.1.1
      have b := (z x).property.2.2.1
      cases s <;> simp only [takeAxis,Bool.false_eq_true,ite_false,ite_true]
      · exact b
      · exact a
    rw [formula x.val (sub x.property)]
    change 0 < (ε+1)+takeAxis s (z x).val.2
    linarith
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := axis_crosses ow p dir (fun x : W => h x.val) cdir
    (continuousOn_iff_continuous_domRestrict.mp (ch.mono sub)) (fun x => unit (base x)) recover
    ((B.rim p.val (sub p.property)).mpr (J.vertex_mem_carrier 0)) (ε+1) margin
  exact ⟨⟨x.val,x.property,hx⟩,⟨y.val,y.property,hy⟩⟩

end SheetPatch

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
