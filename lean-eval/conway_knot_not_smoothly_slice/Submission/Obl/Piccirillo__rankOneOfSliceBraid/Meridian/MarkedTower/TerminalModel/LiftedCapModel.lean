-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/LiftedCapModel.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/LiftedCapModel.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/LiftedCapModel.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.SpatialDisk
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.LiftedSurface

open Set Function Topology Geometry LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas)
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel

open Submission.Lib.LiftedPolyhedra
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.MarkedWeights

/-- The edge of a closed planar disk has no relatively open patch that
could be detected by a single real coordinate. -/
private theorem no_coordinate_on_disk {X : Type*} [TopologicalSpace X] {C : Set Plane}
    (regular : C ⊆ closure (interior C)) (e : C ≃ₜ X) (f : X → ℝ) (cf : Continuous f)
    {U : Set X} (ou : IsOpen U) (non : U.Nonempty) : ¬ InjOn f U := by
  intro inj
  obtain ⟨O,op,eq⟩ := isOpen_induced_iff.mp (ou.preimage e.continuous)
  obtain ⟨z,hz⟩ := non
  let p := e.symm z
  have inO : p.val ∈ O := by
    change p ∈ Subtype.val ⁻¹' O
    rw [eq]
    simpa [p] using hz
  have hn := mem_closure_iff.mp (regular p.property) O op inO
  let I := O ∩ interior C
  let j (x : I) : C := ⟨x.val,interior_subset x.property.2⟩
  have inside (x : I) : e (j x) ∈ U := by
    change j x ∈ e ⁻¹' U
    rw [← eq]
    exact x.property.1
  have ic : Injective (f ∘ (e ∘ j)) := fun x y he =>
    Subtype.ext (congrArg (fun v : C => v.val) (e.injective (inj (inside x) (inside y) he)))
  let iso := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × ℝ) (F := Plane)
    (by simp [Plane,Module.finrank_prod])
  have empty := DiskTriangles.empty_of_dimension_drop iso
    (fun h g c i => Piccirillo__collarTriangulatedRegion.open_range_disk h g c i)
    (op.inter isOpen_interior) _ (cf.comp (e.continuous.comp
      (continuous_subtype_val.subtype_mk (fun x : I => interior_subset x.property.2)))) ic
  exact hn.ne_empty empty

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem standard_independent : AffineIndependent ℝ (point : V → V → ℝ) := by
  have same : (fun i : V => (Pi.basisFun ℝ V) i) = point := by
    funext i j
    simp [Pi.basisFun_apply,Pi.single_apply,point]
  exact same ▸ (Pi.basisFun ℝ V).linearIndependent.affineIndependent

private theorem standard_face_inter (s t : Finset V) : face s ∩ face t = face (s ∩ t) := by
  ext w
  constructor
  · rintro ⟨hs,ht⟩
    refine ⟨hs.1,fun i h => ?_⟩
    by_cases hi : i ∈ s
    · exact ht.2 i (fun it => h (Finset.mem_inter.mpr ⟨hi,it⟩))
    · exact hs.2 i hi
  · exact fun hw => ⟨face_mono Finset.inter_subset_left hw,face_mono Finset.inter_subset_right hw⟩

/-- The common barycentric coordinate space distinguishes lifted triangles
even when their physical projections coincide. -/
theorem model_of_weight_disk (S : Finset (Finset V)) (bound : ∀ s ∈ S, s.card ≤ 3)
    {C : Set Plane} (regular : C ⊆ closure (interior C)) (e : C ≃ₜ body S) :
    Nonempty (PlanarModel (body S)) := by
  let K : IntrinsicTwoComplex := {
    Vertex := V
    faces := S.filter (fun s => s.card = 3)
    faces_card := fun _ hs => (Finset.mem_filter.mp hs).2 }
  let R : AffineRealization K (V → ℝ) := {
    position := point
    injective := standard_independent.injective
    independent := fun s _ => standard_independent.subtype (s : Set V)
    meet := fun s _ t _ => by simpa only [hull_points] using standard_face_inter s t }
  have rs : R.support = body S := by
    have eq := body_eq_triangles_of_no_coordinate S (no_coordinate_on_disk regular e) bound
    rw [eq]
    change (⋃ t ∈ K.faces, convexHull ℝ (point '' (t : Set V))) = _
    simp only [hull_points]
    rfl
  let q := (R.homeomorph.trans (Homeomorph.setCongr rs)).trans e.symm
  exact rs ▸ exists_planar_model R (continuous_subtype_val.comp q.continuous)
    (Subtype.val_injective.comp q.injective)

/-- Marked PL charts for planar disks realized in a barycentric coordinate
space, including disks that do not embed affinely in physical three-space. -/
theorem marked_weight_chart (S : Finset (Finset V)) (bound : ∀ s ∈ S, s.card ≤ 3)
    (J : PolygonalCircle) (e : J.closedRegion ≃ₜ body S) (F : Finset (Plane →ᵃ[ℝ] (V → ℝ)))
    (form : ∀ x : J.closedRegion, x.val ∈ J.carrier → ∃ A ∈ F, (e x).val = A x.val) :
    ∃ d : J.closedRegion ≃ₜ body S, (∀ x : J.closedRegion, x.val ∈ J.carrier → d x = e x) ∧
      ChartFormulas d ∧ ChartFormulas d.symm := by
  have reg : closure (interior J.closedRegion) = J.closedRegion := by rw [J.interior_closedRegion]; rfl
  obtain ⟨M⟩ := model_of_weight_disk S bound reg.symm.subset e
  obtain ⟨d,fix,pl,inv⟩ := mark_spatial_chart J M.complex.isCompact_support e M.equiv
    (formulas_of_pieces M.equiv M.piecewise M.param_eq)
    (formulas_of_pieces M.equiv.symm M.inverse_piecewise (fun w => M.inverse_eq w.2)) F form
  exact ⟨d,fun x hx => Subtype.ext (fix x hx),pl,inv⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
