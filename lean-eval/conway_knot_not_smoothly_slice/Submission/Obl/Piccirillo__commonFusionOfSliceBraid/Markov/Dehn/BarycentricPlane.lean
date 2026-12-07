import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.MarkedIntrinsic
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PlanarDisk.Flattening

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Geometry Topology
open Lib.LiftedPolyhedra.MarkedWeights
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise (IntrinsicTwoComplex)
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn
open Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas)

private noncomputable def weight_realization (K : IntrinsicTwoComplex) :
    DiskModel.AffineRealization K (K.Vertex → ℝ) := by
  have eq : (point : K.Vertex → K.Vertex → ℝ) = (Pi.basisFun ℝ K.Vertex) := by
    funext i j
    by_cases h : j = i <;> simp [point,h]
  have lin : LinearIndependent ℝ (point : K.Vertex → K.Vertex → ℝ) := eq.symm ▸ (Pi.basisFun ℝ K.Vertex).linearIndependent
  refine ⟨point,lin.injective,fun s _ => lin.affineIndependent.comp_embedding ⟨Subtype.val,Subtype.val_injective⟩,?_⟩
  intro s _ t _
  rw [hull_points,hull_points,hull_points]
  exact GeometricFace.inter s t

private theorem weight_support (K : IntrinsicTwoComplex) :
    (weight_realization K).support = GeometricRealization K.Vertex K.faces := by
  change (⋃ s ∈ K.faces, convexHull ℝ (point '' (s : Set K.Vertex))) = _
  simp_rw [hull_points]
  exact GeometricRealization.eq_biUnion_geometricFace.symm

private theorem chart_formulas_of_pieces {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {T : Set F} (e : S ≃ₜ T) {g : E → F}
    (pieces : DiskModel.PiecewiseAffineOn 3 S g) (val : ∀ x : S, g x.val = (e x).val) : ChartFormulas e := by
  classical
  obtain ⟨s,_,cover,form⟩ := pieces
  choose L left using fun i : s => form i.val i.property
  refine ⟨Finset.univ.image L,fun x => ?_⟩
  obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (cover.symm.subset x.property)
  exact ⟨L ⟨i,hi⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),(val x).symm.trans (left ⟨i,hi⟩ xi)⟩

/-- Give the canonical barycentric disk its own plane PL model before
reading its potentially overlapping physical sheets. -/
theorem barycentric_planar_models : PlanarModels := by
  intro K u cu iu
  obtain ⟨M⟩ := DiskModel.exists_planar_model (weight_realization K) cu iu
  let e := M.equiv.trans (Homeomorph.setCongr (weight_support K))
  refine ⟨M.complex.support,e,M.complex.isCompact_support,chart_formulas_of_pieces e M.piecewise M.param_eq,?_⟩
  have inv := chart_formulas_of_pieces M.equiv.symm M.inverse_piecewise (fun x => by simp [DiskModel.PlanarModel.inverse,x.property])
  obtain ⟨G,eq⟩ := inv
  exact ⟨G,fun x => eq ((Homeomorph.setCongr (weight_support K).symm) x)⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
