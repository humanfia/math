-- Adapted from this LOT tree, o070/x0171 at deb4397, CoulombResidualTail.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CoulombResidualTail.lean.
-- Adapted from this LOT tree, o060/x0156 at 93d78b3, CoulombResidualTail.lean.
-- Adapted from this LOT tree, o058/x0145 at e444467, CoulombResidualTail.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombWindows
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.MonopoleResidual
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Uniform truncation error of the spatial monopole residual -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Filter MeasureTheory UniformSpace HessianGradient
open scoped Manifold ContDiff Topology ENNReal NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)

local notation "A" => operator g hu r 1
local notation "G" => GraphHilbert.testGraph A
local notation "T" => graphAction g hu r 1
local notation "L" => graphL4 g hu r 1
local notation "Q" => graphBilinear g hu r 1 quadraticFiber
local notation "F" => physicalEquiv g

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun z : ℝ≥0 => (z:ℝ≥0∞)) h

/-- The cutoffs capture the entire measured residual uniformly on a graph ball,
including the linearly growing Hessian term, which is preserved exactly. -/
theorem residual_projection (b : DiscreteSpectral.Resolution A)
    (W : ℕ → Submodule ℝ (Domain g)) [∀ n, FiniteDimensional ℝ (W n)]
    (mono : Monotone W) (cover : ∀ i, ∃ n, b.vector i ∈ W n)
    (preserve : ∀ n d, d ∈ W n → A d ∈ W n) (compact : IsCompactOperator L)
    (R : ℝ) {P : Set ℝ} (hp : IsCompact P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ W n, ‖G d‖ ≤ R → ∀ s ∈ P,
      let y := monopoleResidual g hu r (G d,s)
      ‖y-includeWindow F (W n) ((includeWindow F (W n)).adjoint y)‖ < ε := by
  obtain ⟨U,hU,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (L).toLinearMap) compact R
  let B := quadraticFiber.holderL g.vol 4 4 2
  let f (p : ℝ × Lp Variation 4 g.vol) := couplingColumn g p.1 + B p.2 p.2
  have cf : Continuous f := ((couplingColumn g).continuous.comp continuous_fst).add
    ((B.continuous.comp continuous_snd).clm_apply continuous_snd)
  have hK := (hp.prod hU).image cf
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (compact_window b F W mono cover hK) ε he] with n hn d hd bound s hs
  let z := G d
  have hz : L z ∈ U := hsub ⟨z,by simpa only [Metric.mem_closedBall,dist_zero_right] using bound,rfl⟩
  have hk := hn (f (s,L z)) ⟨(s,L z),⟨hs,hz⟩,rfl⟩
  change ‖monopoleResidual g hu r (z,s)-_‖ < ε
  let pr := (windowRange F (W n)).starProjection
  have fixed : pr (T z) = T z := Submodule.starProjection_eq_self_iff.mpr
    ⟨⟨A d,preserve n d hd⟩,(graphAction_test g hu r 1 d).symm⟩
  have eqn : monopoleResidual g hu r (z,s) = T z+f (s,L z) := by
    change (T z+couplingColumn g s)+Q z z = T z+(couplingColumn g s+Q z z)
    abel
  rw [← projection_window,eqn]
  change ‖T z+f (s,L z)-pr (T z+f (s,L z))‖ < ε
  rw [map_add,fixed,add_sub_add_left_eq_sub]
  simpa only [id_eq,dist_eq_norm,pr] using hk

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
