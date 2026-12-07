-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/ComponentTubes.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/ComponentTubes.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/ComponentTubes.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.ComponentOrbits
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.ThinAxes
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.CoreArcs
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ProjectedTube

/-! Marked solid tori about the actual component curves in an intermediate
cover, with their two original polygonal parameter circles. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal.Cells

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Geometry Function LeanEval.KnotTheory Filter Topology
open PlanarCoordinates PolygonClocks.Meridian SpatialPrism

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : R3 → Y} {M : CrossingDiagram K f} {c : PlanarCoordinates K} [Fintype K.vertices] {q : Y → R3}
    {S : M.SignedTraversal c q}
variable (C : S.Cells) (H : ImmersedFaces K (q ∘ f)) (cf : ContinuousOn f K.space)

abbrev componentArc (i : M.graph.ConnectedComponent) (v : i) := C.arc H cf v.val

abbrev componentCore (i : M.graph.ConnectedComponent) := liftedCore (C.componentArc H cf i)

theorem component_gluing (fin : K.faces.Finite) (hq : IsLocalHomeomorph q) (two : AtMostTwo K f)
    (A : ∀ v, ArcChart (C.arc H cf v)) (i : M.graph.ConnectedComponent) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), LiftedGluing (S.componentNext i) (fun v : i => A v.val) ε := by
  classical
  let := CrossingPair.finite K f fin
  let : Finite M.nodes := ((finite_range M.a).union (finite_range M.b)).to_subtype
  have loc : IsLocalHomeomorph (physicalCoordinates ∘ q) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isLocalHomeomorph.comp hq
  let N := S.componentNext i
  have joins (v : i) : (C.mark v.val).cell.Follows (C.mark (N v).val).cell := C.joins v.val
  have coherent (v : i) : (C.componentArc H cf i v).path 1 = (C.componentArc H cf i (N v)).path 0 := C.arc_joins H cf v.val
  apply lifted_cycle_embedded (C := fun v : i => (C.mark v.val).cell) (L := C.componentArc H cf i)
    N (fun v : i => A v.val) loc.isLocallyInjective joins coherent
  intro v w diff nxt prv
  apply disjoint_left.mpr
  rintro y ⟨a,rfl⟩ ⟨b,eq⟩
  have same := ((i.mem_supp_iff _).mp v.property).trans ((i.mem_supp_iff _).mp w.property).symm
  rcases S.core_simple two same (s := a) (t := b) eq.symm with h|h|h
  · exact diff (Subtype.ext h)
  · exact nxt (Subtype.ext h)
  · exact prv (Subtype.ext h)

omit [T2Space Y] in
theorem core_image (i : M.graph.ConnectedComponent) :
    C.componentCore H cf i = (fun z : R3 × R3 => f z.1) '' M.orderedCurve i := by
  ext y
  constructor
  · rintro h
    obtain ⟨v,t,rfl⟩ := mem_iUnion.mp h
    exact ⟨_,(S.ordered_points i _).mpr ⟨v,t,rfl⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨v,t,rfl⟩ := (S.ordered_points i z).mp hz
    exact mem_iUnion_of_mem v (mem_range_self t)

theorem homeo_of_core (fin : K.faces.Finite) (R : M.CurveRealization c) (two : AtMostTwo K f)
    (i : M.graph.ConnectedComponent) : ∃ e : M.orderedCurve i ≃ₜ C.componentCore H cf i,
      ∀ z, (e z).val = f z.val.1 := by
  let fwd (z : M.orderedCurve i) : C.componentCore H cf i :=
    ⟨f z.val.1,(C.core_image H cf i).symm ▸ mem_image_of_mem _ z.property⟩
  have inj : Injective fwd := fun a b eq => Subtype.ext (S.ordered_injective R two i a.property b.property (congrArg Subtype.val eq))
  have sur : Surjective fwd := by
    intro y
    have hy : y.val ∈ (fun z : R3 × R3 => f z.1) '' M.orderedCurve i := C.core_image H cf i ▸ y.property
    obtain ⟨z,hz,eq⟩ := hy
    exact ⟨⟨z,hz⟩,Subtype.ext eq⟩
  have cont : Continuous fwd := (cf.comp_continuous (continuous_fst.comp continuous_subtype_val)
    (fun z : M.orderedCurve i => (M.valid_ordered z.property).1)).subtype_mk _
  let := isCompact_iff_compactSpace.mp (M.orderedCurve_compact fin i)
  let e := Equiv.ofBijective fwd ⟨inj,sur⟩
  exact ⟨(show Continuous e from cont).homeoOfEquivCompactToT2,fun _ => rfl⟩

/-- Both source polygons independently parametrize exactly the same image
core. Their markings are the original disk map in planar coordinates. -/
theorem polygon_mark (fin : K.faces.Finite) (R : M.CurveRealization c) (two : AtMostTwo K f)
    (i : M.graph.ConnectedComponent) (side : Bool) :
    ∃ e : (R.circle (sideComponent M side i)).carrier ≃ₜ C.componentCore H cf i,
      ∀ x, (e x).val = f (c.lift x.val) := by
  obtain ⟨g,fg⟩ := C.homeo_of_core H cf fin R two i
  cases side
  · obtain ⟨p,fp⟩ := M.project_curve c R fin two (M.componentExchange i)
    let w := M.swapCurve i
    refine ⟨(p.symm.trans w.symm).trans g,?_⟩
    intro x
    obtain ⟨z,rfl⟩ := p.surjective x
    change (g (w.symm (p.symm (p z)))).val = f (c.lift (p z).val)
    simp only [Homeomorph.symm_apply_apply,fg,fp,c.left (M.valid_ordered z.property).1]
    exact (M.valid_ordered z.property).2.2.2.symm
  · obtain ⟨p,fp⟩ := M.project_curve c R fin two i
    refine ⟨p.symm.trans g,?_⟩
    intro x
    obtain ⟨z,rfl⟩ := p.surjective x
    change (g (p.symm (p z))).val = f (c.lift (p z).val)
    simp only [Homeomorph.symm_apply_apply,fg,fp,c.left (M.valid_ordered z.property).1]

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal.Cells
