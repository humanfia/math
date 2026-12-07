-- Adapted from this LOT tree, o058/x0145 at 045cb13, MonopoleCompact.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, MonopoleCompact.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CompactInterpolation
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CriticalSobolev
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.MonopoleResidual

/-! # Compactness of the nonlinear part of the physical monopole equation -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleCompact

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev (lpNorm_pow)
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Metric MeasureTheory Filter UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff Topology ENNReal NNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat]
    using congrArg (fun n : ℝ≥0 => (n : ℝ≥0∞)) h

local instance : IsFiniteMeasure g.vol := framed_volume_finite g

/-- Interpolation of the fourth moment between the physical L² norm and the
Hessian graph norm, including sections of the completed graph. -/
theorem graph_interpolation : ∃ C ≥ (0:ℝ), ∀ v : GraphHilbert.Space (operator g hu r t),
    ‖graphL4 g hu r t v‖^4 ≤ C * ‖graphValue g hu r t v‖ * ‖v‖^3 := by
  let A := operator g hu r t
  obtain ⟨K,hK,hsob⟩ := CriticalSobolev.graph_sixth_power g hu r t
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _,?_⟩
  intro v
  refine (GraphHilbert.dense_testGraph A).induction_on v ?_ ?_
  · exact isClosed_le ((graphL4 g hu r t).continuous.norm.pow 4)
      ((continuous_const.mul (graphValue g hu r t).continuous.norm).mul (continuous_norm.pow 3))
  intro w
  let f := fun x => ‖field g w x‖
  have hf : Continuous f := (field_smooth g w).continuous.norm
  have hI := CompactInterpolation.fourth_moment (μ := g.vol)
    (f := f) (.of_forall fun x => norm_nonneg _)
    (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
    ((hf.pow 3).memLp_of_hasCompactSupport (.of_compactSpace _))
  have h₂ : (∫ x, f x^2 ∂g.vol) ≤ ‖w‖^2 := by
    rw [norm_sq_eq]
    apply integral_mono ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((BandSampling.mass_continuous (field_smooth g w).continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    exact fun x => norm_sq_le_metric _
  have hnorm : ‖GraphHilbert.testGraph A w‖^2 = ‖w‖^2+‖A w‖^2 := by
    rw [GraphHilbert.completed_norm_sq,GraphHilbert.inclusion_testGraph,GraphHilbert.action_testGraph]
    simp
  have h₆ : (∫ x, f x^6 ∂g.vol) ≤ K * (‖GraphHilbert.testGraph A w‖^3)^2 := by
    convert hsob w using 1
    rw [show ∀ z : ℝ, (z^3)^2 = (z^2)^3 by intro z; ring,hnorm]
  have hleft : ‖graphL4 g hu r t (GraphHilbert.testGraph A w)‖^4 = ∫ x, f x^4 ∂g.vol := by
    rw [graphL4_test]
    change lpNorm (fun x => smoothAsL4 g w x) (4:ℝ≥0∞) g.vol ^ 4 = _
    apply (lpNorm_pow (μ := g.vol) (Lp.aestronglyMeasurable (smoothAsL4 g w)) (by decide : 4 ≠ 0)).trans
    exact integral_congr_ae ((smoothAsL4_ae g w).mono fun x hx => congrArg (fun v => ‖v‖^4) hx)
  rw [hleft,graphValue_test,LinearIsometryEquiv.norm_map,Completion.norm_coe]
  calc
    _ ≤ _ := hI
    _ ≤ Real.sqrt (‖w‖^2) * Real.sqrt (K*(‖GraphHilbert.testGraph A w‖^3)^2) :=
      mul_le_mul (Real.sqrt_le_sqrt h₂) (Real.sqrt_le_sqrt h₆) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK, Real.sqrt_sq (by positivity)]
      ring

/-- The subcritical graph embedding is compact even for sequences of
configurations which do not solve the monopole equations. -/
theorem graphL4_compact : IsCompactOperator (graphL4 g hu r t) := by
  obtain ⟨C,hC,h⟩ := graph_interpolation g hu r t
  exact CompactInterpolation.compact_of_fourth_power _ _ (physical_graph_compact g hu r t) hC h

/-- The physical monopole quadratic term has relatively compact image on
every bounded set in the closed graph domain. -/
theorem quadratic_compact {S : Set (GraphHilbert.Space (operator g hu r t))} (hS : Bornology.IsBounded S) :
    IsCompact (closure ((fun v => graphBilinear g hu r t quadraticFiber v v) '' S)) := by
  let T := graphL4 g hu r t
  let B := quadraticFiber.holderL g.vol 4 4 2
  have hcont : Continuous (fun v => B v v) := CompactInterpolation.continuous_diagonal B
  exact CompactInterpolation.compact_diagonal T (graphL4_compact g hu r t) (fun v => B v v) hcont hS

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleCompact
