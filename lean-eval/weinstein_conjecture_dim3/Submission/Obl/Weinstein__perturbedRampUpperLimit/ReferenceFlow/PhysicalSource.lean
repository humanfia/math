-- Adapted from this LOT tree, o058/x0145 at 571d1b9, PhysicalSource.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleCompact
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The physical nonlinear source on a bounded-spinor slab -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalSource

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open MeasureTheory Filter UniformSpace SpectralBands HessianGradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Manifold ContDiff Topology ENNReal NNReal

/-- Only the spinor row of the first argument enters the quadratic source. -/
theorem quadratic_fiber_bound (v w : Variation) :
    ‖quadraticFiber v w‖ ≤ ‖quadraticFiber‖*‖v.2.1‖*‖fiberEquiv w‖ := by
  let s : Variation := (0,v.2.1,0)
  have he : quadraticFiber v w = quadraticFiber s w := by rw [quadraticFiber_apply,quadraticFiber_apply]
  have hn : ‖s‖ = ‖v.2.1‖ := by simp [s,Prod.norm_def]
  have hw : ‖w‖ ≤ ‖fiberEquiv w‖ := le_of_sq_le_sq
    ((norm_sq_le_metric w).trans_eq (physical_norm_sq w).symm) (norm_nonneg _)
  rw [he,← hn]
  exact ((quadraticFiber s).le_opNorm w).trans (mul_le_mul
    (quadraticFiber.le_opNorm s) hw (norm_nonneg w) (by positivity))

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

/-- The measured L² and L⁴ realizations of a graph element represent
the same almost-everywhere section in the two fiber norms. -/
theorem graph_field_ae (v : GraphHilbert.Space (operator g hu r t)) :
    (fun x => graphValue g hu r t v x) =ᵐ[g.vol] fun x => fiberEquiv (graphL4 g hu r t v x) := by
  let A := operator g hu r t
  let J := graphValue g hu r t
  let L := graphL4 g hu r t
  obtain ⟨w₀,hw₀,lim⟩ := mem_closure_iff_seq_limit.mp (GraphHilbert.dense_testGraph A v)
  choose w hw using hw₀
  have hw : Tendsto (fun n => GraphHilbert.testGraph A (w n)) atTop (𝓝 v) := lim.congr fun n => (hw n).symm
  let z (n : ℕ) := GraphHilbert.testGraph A (w n)
  have jlim : Tendsto (fun n => J (z n)) atTop (𝓝 (J v)) := J.continuous.continuousAt.tendsto.comp hw
  obtain ⟨φ,hφ,hj⟩ := (tendstoInMeasure_of_tendsto_Lp jlim).exists_seq_tendsto_ae
  have llim : Tendsto (fun n => L (z (φ n))) atTop (𝓝 (L v)) :=
    L.continuous.continuousAt.tendsto.comp (hw.comp hφ.tendsto_atTop)
  obtain ⟨ψ,hψ,hl⟩ := (tendstoInMeasure_of_tendsto_Lp llim).exists_seq_tendsto_ae
  have core (n : ℕ) : (fun x => J (z n) x) =ᵐ[g.vol] fun x => fiberEquiv (L (z n) x) := by
    dsimp only [J,L,z]
    rw [graphValue_test,physicalEquiv_coe,graphL4_test]
    filter_upwards [smoothAsLp_ae g (w n),smoothAsL4_ae g (w n)] with x hx hy
    rw [hx,hy]
  filter_upwards [hj,hl,ae_all_iff.mpr core] with x j l eq
  apply tendsto_nhds_unique (j.comp hψ.tendsto_atTop)
  exact (fiberEquiv.continuous.continuousAt.tendsto.comp l).congr fun n => (eq (φ (ψ n))).symm

/-- A pointwise spinor bound makes the L² nonlinear forcing linear in the
physical L² field norm, uniformly on the entire Hessian graph domain. -/
theorem quadratic_bound (v : GraphHilbert.Space (operator g hu r t)) {S : ℝ}
    (spin : ∀ᵐ x ∂g.vol, ‖(graphL4 g hu r t v x).2.1‖ ≤ S) :
    ‖graphBilinear g hu r t quadraticFiber v v‖ ≤ ‖quadraticFiber‖*S*‖graphValue g hu r t v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let w := graphL4 g hu r t v
  have prod : (fun x => graphBilinear g hu r t quadraticFiber v v x) =ᵐ[g.vol]
      fun x => quadraticFiber (w x) (w x) :=
    quadraticFiber.coeFn_holder (r := 2) w w
  filter_upwards [prod,graph_field_ae g hu r t v,spin] with x hp hj hs
  rw [hp,hj]
  exact (quadratic_fiber_bound _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (norm_nonneg quadraticFiber)) (norm_nonneg _))

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalSource
