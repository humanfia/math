-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/LiftedSurface.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PureSurfaceFaces

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology Geometry LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

open MarkedWeights

/-- A simplex in a lifted complex with empty ambient interior has at most
three vertices. A full tetrahedron would contain an open section of q. -/
theorem LiftedCells.card_le_three_of_thin {Y ι : Type} [TopologicalSpace Y]
    {q : Y → R3} {T : SimplicialComplex ℝ R3} (F : LiftedCells q T ι)
    (hq : IsLocalHomeomorph q) (thin : interior F.space = ∅) (i : ι) : (F.lifts i).card ≤ 3 := by
  classical
  let s := F.simplex i
  have hi := T.indep (F.cell i)
  have le := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have upper : s.card ≤ 4 := by simpa [s,R3] using le
  have equal : (F.lifts i).card = s.card := by
    have inj : InjOn F.pos (F.lifts i : Set F.vertices) := by
      intro u hu v hv eq
      exact congrArg (fun j : F.lifts i => j.val) ((F.independent i).injective
        (a₁ := ⟨u,hu⟩) (a₂ := ⟨v,hv⟩) eq)
    have im : (F.lifts i).image F.pos = s := Finset.coe_injective ((Finset.coe_image ..).trans (F.image_lifts i))
    exact (Finset.card_image_of_injOn inj).symm.trans (congrArg Finset.card im)
  rw [equal]
  by_contra! more
  have full := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by change Fintype.card s = _; simp [R3]; omega)
  rw [Subtype.range_coe] at full
  let O := interior (F.hull i)
  obtain ⟨x,hx⟩ : O.Nonempty := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr full
  let f (z : O) := F.sheet i z.val
  have cf : Continuous f := (F.continuous i).comp_continuous continuous_subtype_val (fun z : O => interior_subset z.property)
  have eq : q ∘ f = Subtype.val := funext fun z => F.section_eq i z.val (interior_subset z.property)
  have op := (hq.isOpenEmbedding_of_comp (f := f) (eq ▸ isOpen_interior.isOpenEmbedding_subtypeVal) cf).isOpen_range
  have sub : range f ⊆ F.space := by
    rintro _ ⟨z,rfl⟩
    exact mem_iUnion.mpr ⟨i,z.val,interior_subset z.property,rfl⟩
  exact thin.subset (op.subset_interior_iff.mpr sub (mem_range_self (⟨x,hx⟩ : O)))

/-- A compact polyhedral sheet surface over three-space admits a finite
geometric triangulation. Overlapping projected polygons may lie on distinct sheets. -/
theorem triangulation_of_polyhedral_sheets [PlaneFacts] {Y ι : Type} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) [Finite ι] (P : ι → PolyhedralSheet q)
    {S : Set Y} (eq : (⋃ i, (P i).image) = S) (thin : interior S = ∅)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] : Nonempty (GeometricTriangulation S) := by
  classical
  obtain ⟨G,hG⟩ := HasCutPlanes.finite_family (fun i => (P i).base) (fun i => (P i).cuts)
  let A := ofForms G
  have fit := hG A (fun _ hx => mem_ofForms hx)
  let F := PolyhedralSheet.triangulate P A fit
  let : Fintype ι := Fintype.ofFinite _
  let familyFinite (i : ι) : Fintype (complex A (P i).base).faces := (faces_finite ..).fintype
  let : Fintype (PolyhedralSheet.SimplexIndex P A) := inferInstanceAs (Fintype (Σ i : ι, (complex A (P i).base).faces))
  let : Fintype F.vertices := F.finite_vertices.fintype
  have fs := (PolyhedralSheet.triangulate_space P A fit).trans eq
  obtain ⟨e,_,_⟩ := F.realization hq.isLocallyInjective
  apply triangulation_of_body F.faces (e.trans (Homeomorph.setCongr fs))
  intro s hs
  obtain ⟨i,rfl⟩ := F.in_faces.mp hs
  exact LiftedCells.card_le_three_of_thin F hq (fs ▸ thin) i

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
