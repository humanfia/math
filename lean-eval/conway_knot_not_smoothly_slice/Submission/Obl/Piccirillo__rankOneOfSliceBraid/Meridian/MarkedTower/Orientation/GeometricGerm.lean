-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/GeometricGerm.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/GeometricGerm.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/GeometricGerm.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.PairedPatches
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ComponentGerm

/-! The unsigned germ required for simultaneous resolution is furnished by
the actual marked crossing of the placed disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets hiding Plane

open Set Function Geometry LeanEval.KnotTheory Filter Topology
open PlanarCoordinates PolygonClocks.Meridian SpatialPrism
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

noncomputable section
variable {I Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}

omit [T2Space Y] in
private theorem tube_of_marking {a b : PolygonalCircle} {g : Plane → Y}
    {Z U : Set Y} {ε : ℝ} (pos : 0 < ε) (tube : ProjectedTube q Z U ε) (eq : Z = g '' a.carrier)
    (center : ∀ (k : Z) (zero : (0 : ℝ × ℝ) ∈ square ε), (tube.chart ⟨(k.val,0),k.property,zero⟩).val = k.val)
    (arcs : HasCoreArcs Z) (first : SheetPatch tube g a true) (second : SheetPatch tube g b false) :
    Nonempty (SheetTube q g a b) := by
  subst Z
  exact ⟨⟨U,ε,pos,tube,fun k => center k (zero_mem_square pos.le),arcs,first,second⟩⟩

variable {K : SimplicialComplex ℝ R3} {f : R3 → Y} {M : CrossingDiagram K f} {c : PlanarCoordinates K}

/-- The whole physical chart, its true core, both sheet equations and the
open preimage patches are consequences of affine general position and the
clean two-sheeted disk, for every component of the given realization. -/
theorem geometric_sheet_tube (R : M.CurveRealization c) (H : ImmersedFaces K (q ∘ f)) (gen : RegularCrossings K f (q ∘ f))
    (cf : ContinuousOn f K.space) (hq : IsLocalHomeomorph q) (fin : K.faces.Finite)
    (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (c.project '' K.space))
    (two : AtMostTwo K f) (i : M.graph.ConnectedComponent) :
    Nonempty (SheetTube q (f ∘ c.lift) (R.circle i) (R.circle (M.componentExchange i))) := by
  classical
  let verts : K.vertices.Finite := K.vertices_eq.symm ▸ fin.biUnion (fun s _ => s.finite_toSet)
  let := verts.fintype
  obtain ⟨S⟩ := M.signed_traversal c q H gen fin reg clean
  obtain ⟨C⟩ := S.cells H gen fin reg clean
  obtain ⟨A⟩ := C.charts H cf hq
  obtain ⟨ε,⟨B⟩,pos⟩ := ((C.patches H cf R A fin reg clean hq two i).and self_mem_nhdsWithin).exists
  change 0 < ε at pos
  have core : C.componentCore H cf i = (f ∘ c.lift) '' (R.circle i).carrier := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,eq⟩ := (B.mark true).surjective ⟨y,hy⟩
      exact ⟨z.val,z.property,(B.parametrizes true z).symm.trans (congrArg Subtype.val eq)⟩
    · rintro ⟨z,hz,rfl⟩
      exact (congrArg (· ∈ C.componentCore H cf i) (B.parametrizes true ⟨z,hz⟩)).mp (B.mark true ⟨z,hz⟩).property
  exact tube_of_marking pos B.tube core B.center B.arcs (B.sheet true) (B.sheet false)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram
