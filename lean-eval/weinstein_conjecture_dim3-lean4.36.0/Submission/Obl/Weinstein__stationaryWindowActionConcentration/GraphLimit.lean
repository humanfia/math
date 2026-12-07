import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GlobalGraphRegularity
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GraphRellich
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GalerkinCompactness
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual

/-! # Compactness for a bounded sequence with vanishing full stationary residual -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual
open MeasureTheory Filter Set
open scoped ContDiff Manifold Topology NNReal ENNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    change ((4:ℝ≥0):ℝ≥0∞)⁻¹ + ((4:ℝ≥0):ℝ≥0∞)⁻¹ = ((2:ℝ≥0):ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (4:ℝ≥0) ≠ 0), ← ENNReal.coe_inv (by norm_num : (2:ℝ≥0) ≠ 0),
      ← ENNReal.coe_add]
    norm_num

set_option maxHeartbeats 600000 in
theorem bounded_residual_subsequence [IsFiniteMeasure g.vol] {h : OneForm I (M := M)}
    {u : Configuration I M} {s r : ℝ} (hu : Solves g h s u) (hs : 0 ≤ s) (hr : 0 < r)
    (z : ℕ → GraphHilbert.Space (operator g hu.1 s 1)) {R : ℝ} (hR : ∀ n, ‖z n‖ ≤ R)
    (near : Tendsto (fun n => monopoleResidual g hu.1 s (z n,r-s)) atTop (𝓝 0)) :
    ∃ (v : Domain g) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (z ∘ φ) atTop (𝓝 (GraphHilbert.testGraph _ v)) ∧
      Solves g h r (sliceConfiguration g s u r (field_smooth g v)) := by
  let T := graphAction g hu.1 s 1
  let J := graphValue g hu.1 s 1
  let L := graphL4 g hu.1 s 1
  let B := quadraticFiber.holderL g.vol 4 4 2
  let q (p : Lp Variation 4 g.vol) := B p p
  let f := -(couplingColumn g (r-s))
  have graph (x) : ‖x‖^2 = ‖J x‖^2 + ‖T x‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using physical_graph_inner g hu.1 s 1 x x
  have eqn (x) : monopoleResidual g hu.1 s (x,r-s) = T x + q (L x) - f := by
    change T x + couplingColumn g (r-s) + q (L x) = _
    rw [sub_neg_eq_add]
    exact add_right_comm ..
  obtain ⟨x,φ,hφ,lim,eq⟩ := Galerkin.subsequence J T L graph (physical_graph_compact g hu.1 s 1)
    (VariationHilbert.graphL4_compact g hu.1 s 1) q (B.continuous.clm_apply continuous_id)
    (fun _ => ContinuousLinearMap.id ℝ _) (fun _ _ => le_rfl) (fun _ => tendsto_const_nhds)
    z hR (fun _ => f) tendsto_const_nhds (fun _ => rfl) (by simpa only [eqn,ContinuousLinearMap.id_apply] using near)
  have eq' : monopoleResidual g hu.1 s (x,r-s) = 0 := by rw [eqn,eq,sub_self]
  obtain ⟨v,hv⟩ := GlobalGraphRegularity.monopole_graph_smooth g hu.1 s x (r-s) 0
    (eq'.trans (map_zero (smoothAsLp g)).symm)
  subst x
  exact ⟨v,φ,hφ,lim,solves_of_smooth_graph_zero g hs hr hu _ v
    ((graphValue_test g hu.1 s 1 v).trans (physicalEquiv_coe g v)) eq'⟩

end Submission.Obl.Weinstein__stationaryWindowActionConcentration
