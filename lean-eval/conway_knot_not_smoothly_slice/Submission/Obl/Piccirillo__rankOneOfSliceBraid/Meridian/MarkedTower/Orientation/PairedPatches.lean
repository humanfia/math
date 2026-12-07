-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/PairedPatches.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/PairedPatches.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/PairedPatches.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.ComponentWindow
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.ProjectedMarking
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.MarkedPatch

/-! Marked solid tubes together with their two disjoint, embedded open
preimage patches. Both transverse labels are identified on the actual disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal.Cells

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets hiding Plane

open Set Function Geometry LeanEval.KnotTheory Filter Topology
open PlanarCoordinates PolygonClocks.Meridian SpatialPrism
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : R3 → Y} {M : CrossingDiagram K f} {c : PlanarCoordinates K} [Fintype K.vertices] {q : Y → R3}
    {S : M.SignedTraversal c q} (C : S.Cells) (H : ImmersedFaces K (q ∘ f)) (cf : ContinuousOn f K.space)
    (R : M.CurveRealization c) (A : ∀ v, ArcChart (C.arc H cf v))

abbrev componentTube (i : M.graph.ConnectedComponent) (ε : ℝ) :=
  liftedTube (fun v : i => A v.val) ε

structure Patches (i : M.graph.ConnectedComponent) (ε : ℝ) where
  tube : ProjectedTube q (C.componentCore H cf i) (C.componentTube H cf A i ε) ε
  value : ∀ (v : i) (p : brick ε), (tube.chart (liftedMark (C.componentArc H cf i) v p)).val = (A v.val).liftCell ε p.val
  center : ∀ (k : C.componentCore H cf i) (h0 : (0 : ℝ × ℝ) ∈ square ε), (tube.chart ⟨(k.val,0),k.property,h0⟩).val = k.val
  arcs : HasCoreArcs (C.componentCore H cf i)
  core_inside : C.componentCore H cf i ⊆ interior (C.componentTube H cf A i ε)
  mark : ∀ s, (R.circle (sideComponent M s i)).carrier ≃ₜ C.componentCore H cf i
  parametrizes : ∀ s x, (mark s x).val = f (c.lift x.val)
  sheet : ∀ s, SheetPatch tube (f ∘ c.lift) (R.circle (sideComponent M s i)) s
  apart : Disjoint (sheet true).domain (sheet false).domain
  inside_domain : ∀ s, (sheet s).domain ⊆ interior (c.project '' K.space)

theorem patches (fin : K.faces.Finite) (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (c.project '' K.space))
    (hq : IsLocalHomeomorph q) (two : AtMostTwo K f) (i : M.graph.ConnectedComponent) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Nonempty (C.Patches H cf R A i ε) := by
  classical
  let := CrossingPair.finite K f fin
  let : Finite M.nodes := ((finite_range M.a).union (finite_range M.b)).to_subtype
  obtain ⟨W,apart⟩ := C.paired_windows H cf R two fin clean i
  choose mark param using C.polygon_mark H cf fin R two i
  have ax := eventually_all.mpr (fun s : Bool => C.window_axes H cf R two fin reg A (W s))
  filter_upwards [C.component_gluing H cf fin hq two A i,ax,self_mem_nhdsWithin] with ε G axes pos
  change 0 < ε at pos
  let L := C.componentArc H cf i
  let B (v : i) := A v.val
  let P := C.componentTube H cf A i ε
  let Z := C.componentCore H cf i
  have G' : LiftedGluing (S.componentNext i) B ε := G
  obtain ⟨D⟩ := chart_of_lifted_gluing G' pos.le
  obtain ⟨V,chart⟩ := D.exists_projected G' pos
  let T : ProjectedTube q Z P ε := V.changePhysical physicalCoordinates.symm q (fun _ => (physicalCoordinates.symm_apply_apply _).symm)
  have value (v : i) (x : brick ε) : (T.chart (liftedMark L v x)).val = (A v.val).liftCell ε x.val := by
    change (V.chart (liftedMark L v x)).val = _
    rw [chart]
    exact D.value v x
  have centered := marked_tube_center (T := V) pos.le value
  have arcs : HasCoreArcs Z := lifted_core_has_arcs G' pos.le (fun v => C.arc_joins H cf v.val) (by
    intro v eq
    have id : S.next v.val = v.val := (congrArg Subtype.val eq).symm
    exact M.graph.loopless.irrefl v.val ((S.adjacent _ _).mpr (Or.inl id)))
  have inner : Z ⊆ interior P := marked_core_interior hq arcs pos T.chart centered
  have patches (s : Bool) : ∃ K' : SheetPatch T (f ∘ c.lift) (R.circle (sideComponent M s i)) s, K'.domain ⊆ (W s).region := by
    apply T.patch_of_flat s pos.le inner centered (mark s) (param s) (W s).isOpen (W s).contains (W s).continuous (W s).injective
    intro x hx hit
    obtain ⟨v,p,hp,eq⟩ := mem_iUnion.mp hit
    let z : brick ε := ⟨p,hp⟩
    let y : P := ⟨f (c.lift x),hit⟩
    have read : T.chart.symm y = liftedMark L v z := T.chart.injective
      ((T.chart.apply_symm_apply y).trans (Subtype.ext (eq.symm.trans (value v z).symm)))
    have flat := axes s v x hx p (mem_brick.mp hp) eq.symm
    rw [show T.scalar (!s) ((f ∘ c.lift) x) = takeAxis (!s) (T.chart.symm y).val.2 from T.scalar_in _ y,read]
    cases s <;> exact flat
  choose sheet sub using patches
  exact ⟨⟨T,value,fun k _ => centered k,arcs,inner,mark,param,sheet,apart.mono (sub true) (sub false),fun s => (sub s).trans (W s).interior⟩⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal.Cells
