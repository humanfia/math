-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/ThinAxes.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/ThinAxes.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/ThinAxes.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.CellSheets

/-! Finite positive-width tube tests for every point of a closed source patch. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal.Cells

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory Filter Topology
open PlanarCoordinates
open PolygonClocks.Meridian SpatialPrism

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : R3 → Y}
    {M : CrossingDiagram K f} {c : PlanarCoordinates K} [Fintype K.vertices] {q : Y → R3}
    {S : M.SignedTraversal c q} (C : S.Cells) (H : ImmersedFaces K (q ∘ f)) (cf : ContinuousOn f K.space)

/-- Every point in a closed source patch missing the opposite occurrence of
the core obeys the actual transverse coordinate equation in all narrow cells. -/
theorem narrow_axes (A : ∀ v, ArcChart (C.arc H cf v)) (two : AtMostTwo K f) (fin : K.faces.Finite)
    (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (side : Bool) (Z : Set R3) (cl : IsClosed Z) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (v : M.nodes), (∀ t, sourceSide (!side) (S.arcPoint v t) ∉ Z) →
      ∀ x ∈ K.space ∩ Z, ∀ p : PrismCoordinates, inBox ε p →
        f x = (A v).liftCell ε p → (if side then p.1.2 else p.1.1) = 0 := by
  classical
  let := CrossingPair.finite K f fin
  let : Finite M.nodes := ((finite_range M.a).union (finite_range M.b)).to_subtype
  have thin (a : ℝ) : ∀ᶠ ε in 𝓝 (0:ℝ), a * ε < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simp)
  let F (v : M.nodes) := (C.mark v).cell.frame
  have bounds : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ v, (|(F v).l| + |(F v).m|)*ε < 1 ∧
      (|(F v).l/(F v).a| + |(F v).m/(F v).b|)*ε < 1 := eventually_all.mpr fun v => (thin _).and (thin _)
  have charts := eventually_all.mpr (fun v => (A v).small_cells)
  filter_upwards [C.narrow_support H cf A two fin side Z cl,bounds.filter_mono nhdsWithin_le_nhds,
    charts.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε support bound charts pos v miss x hx p hp eq
  obtain ⟨u,hu,tri,hit⟩ := c.triangles_cover fin reg x hx.1
  have near := support v miss u hu tri x ⟨hit,hx.2⟩ p hp eq
  obtain ⟨t,rfl⟩ := expand_surjective (show 0 < ε from pos) hp
  exact C.cell_axis H side (show 0 < ε from pos).le (bound v).1 (bound v).2 hp near hit
    ((congrArg (physicalCoordinates ∘ q) eq).trans ((A v).project_cell (charts v t)))

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal.Cells
