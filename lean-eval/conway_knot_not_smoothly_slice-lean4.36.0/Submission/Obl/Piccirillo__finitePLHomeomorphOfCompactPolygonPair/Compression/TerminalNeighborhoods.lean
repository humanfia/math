-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/TerminalNeighborhoods.lean.
import Submission.Lib.LiftedPolyhedra
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.LiftedAffineImages
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TerminalSections

/-! The last stage of the actual affine compression has arbitrarily small
compact collared neighborhoods on which every double cover has a section. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Topology Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (PolyhedralSheet HasHalfSpaceCharts)
open Submission.Lib.PolyhedralRegions (cuts_convexHull)
open Submission.Lib.LiftedPolyhedra.MarkedWeights (CollaredNeighborhood)

namespace AffineLevelDisk
variable {ρ : R3 → ℝ} {O : Set R3} (A : AffineLevelDisk ρ O)

theorem polyhedral_sheets (L : LiftedDisk A.baseMap) :
    ∃ P : A.mesh.faces → PolyhedralSheet L.projection, (⋃ i, (P i).image) = range L.disk := by
  classical
  obtain ⟨D,σ,_,projects,_,union⟩ := A.lifted_face_sections L
  let a := L.disk (A.parameter ⟨0,Metric.mem_closedBall_self (by norm_num)⟩)
  let C (i : A.mesh.faces) := convexHull ℝ (D i : Set R3)
  let f (i : A.mesh.faces) (x : R3) := if h : x ∈ C i then σ i ⟨x,h⟩ else a
  have reads (i : A.mesh.faces) (x : C i) : f i x.val = σ i x := dite_eq_left x.property
  let P (i : A.mesh.faces) : PolyhedralSheet L.projection := {
    base := C i, compact := (D i).finite_toSet.isCompact_convexHull ℝ, cuts := cuts_convexHull (D i)
    sectionMap := f i
    continuous := continuousOn_iff_continuous_domRestrict.mpr ((σ i).continuous.congr (fun x => (reads i x).symm))
    project := fun x hx => (congrArg L.projection (reads i ⟨x,hx⟩)).trans (projects i ⟨x,hx⟩) }
  refine ⟨P,?_⟩
  rw [union]
  apply iUnion_congr
  intro i
  exact Set.Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,(reads i ⟨x,hx⟩).symm⟩)
    (by rintro _ ⟨x,rfl⟩; exact ⟨x.val,x.property,reads i x⟩)

/-- The open neighborhood test in the terminal tower controls the whole
compact three-manifold, including its frontier. -/
theorem terminal_collared (openO : IsOpen O) :
    ∃ L : LiftedDisk A.baseMap, Relation.ReflTransGen (DiskTowerStep (fun _ _ => True)) (A.start openO) L ∧
      ∀ U : Set L.ambient, IsOpen U → range L.disk ⊆ U →
        ∃ N : CollaredNeighborhood (range L.disk) U, HasHalfSpaceCharts N.carrier ∧ DoubleCoversSplit N.carrier := by
  obtain ⟨L,reach,term⟩ := A.terminal_sections openO (fun _ _ => True)
  refine ⟨L,reach,?_⟩
  intro U op sub
  let := L.hausdorff
  let := A.finiteMesh.to_subtype
  obtain ⟨P,images⟩ := A.polyhedral_sheets L
  have geom := Submission.Lib.LiftedPolyhedra.lifted_polyhedron_neighborhood L.localProjection P op (images ▸ sub)
  rw [images] at geom
  obtain ⟨N,half⟩ := geom
  obtain ⟨e,fwd⟩ := N.interiorEquiv
  have eq : ContinuousMap.inclusion N.contains = e.toFun := by
    ext x
    exact (fwd x).symm
  refine ⟨N,half,N.double_cover_sections (term _ N.contains isOpen_interior trivial e.invFun ?_)⟩
  rw [eq]
  exact e.right_inv

end AffineLevelDisk
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
