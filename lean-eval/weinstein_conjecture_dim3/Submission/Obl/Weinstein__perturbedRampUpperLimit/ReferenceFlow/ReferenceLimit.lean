-- Adapted from this LOT tree, o058/x0145 at aa993edc, ReferenceLimit.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalGraphDerivative
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ReferenceGain
import Submission.Lib.FramedWeitzenbock.SpinReaction

/-! # Realization of locally controlled bounded-spinor reference flows -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedFloerTransport Submission.Lib.FloerContinuationData
open Set Filter Function MeasureTheory UniformSpace HessianGradient CylinderEstimate
open scoped Topology ContDiff Manifold NNReal ENNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "h₀" => (contMDiff_const (c := (0 : Spinor)) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (Configuration.spinor (Picard.referenceConfig a)))
local notation "A" => operator g (u := Picard.referenceConfig a) h₀ 0 0
local notation "J" => graphValue g h₀ 0 0
local notation "T" => graphAction g h₀ 0 0
local notation "Q" => graphBilinear g h₀ 0 0 quadraticFiber

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have e : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun k : ℝ≥0 => (k:ℝ≥0∞)) e

/-- The smooth magnetic ramp source as a physical L² curve. -/
def rampSource (ρ : ℝ → ℝ) (cρ : Continuous ρ) : C(ℝ,SectionL2 g) :=
  ⟨fun t => couplingColumn g (ρ t)-smoothAsLp g (magneticSource g h),
    ((couplingColumn g).continuous.comp cρ).sub continuous_const⟩

omit [T2Space M] [I.Boundaryless] in
theorem rampSource_jets {ρ : ℝ → ℝ} {a₀ a₁ : ℝ} (hρ : UnitRamp a₀ a₁ ρ) :
    SourceJets (fun n => iteratedDeriv n (rampSource g h ρ hρ.1.continuous)) :=
  sourceJets_of_constant_ends (a := couplingColumn g a₀-smoothAsLp g (magneticSource g h))
    (b := couplingColumn g a₁-smoothAsLp g (magneticSource g h))
    (((couplingColumn g).contDiff.comp hρ.1).sub contDiff_const)
    (fun t ht => by change couplingColumn g (ρ t)-_ = _; rw [hρ.2.1 t ht.le])
    (fun t ht => by change couplingColumn g (ρ t)-_ = _; rw [hρ.2.2.1 t ht.le])

omit [T2Space M] [I.Boundaryless] in
theorem rampSource_lipschitz {ρ : ℝ → ℝ} {a₀ a₁ : ℝ} (hρ : UnitRamp a₀ a₁ ρ) :
    ∃ D : ℝ≥0, LipschitzWith D (rampSource g h ρ hρ.1.continuous) := by
  let p := rampSource g h ρ hρ.1.continuous
  have jet := rampSource_jets g h hρ
  obtain ⟨C,b⟩ := jet.bound 1
  have diff (t : ℝ) : HasDerivAt p (iteratedDeriv 1 p t) t := by simpa only [iteratedDeriv_zero] using jet.hasDeriv 0 t
  exact ⟨C.toNNReal,lipschitzWith_of_nnNorm_deriv_le (fun t => (diff t).differentiableAt) fun t =>
    (show ‖deriv p t‖ ≤ (C.toNNReal:ℝ) by rw [(diff t).deriv]; exact (b t).trans (Real.le_coe_toNNReal _))⟩

/-- A graph-continuous solution in one gauge with an essential spinor bound
has an exact ramp gain. The graph norm may grow on the autonomous ends. -/
theorem reference_limit {ρ : ℝ → ℝ} {a₀ a₁ : ℝ} (hρ : UnitRamp a₀ a₁ ρ)
    (x : ℝ → GraphHilbert.Space A) (cx : Continuous x) (S : ℝ≥0)
    (cap : ∀ t, ∀ᵐ y ∂g.vol, ‖(fiberEquiv.symm ((J (x t)) y)).2.1‖ ≤ S)
    (flow : ∀ s, HasDerivAt (fun q => J (x q))
      (-(T (x s)+(Q (x s) (x s)+rampSource g h ρ hρ.1.continuous s))) s) :
    ∃ d : ℝ → Domain g, (∀ s, GraphHilbert.testGraph A (d s) = x s) ∧
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Variation) ∞ (fun q : ℝ × M => field g (d q.1) q.2) ∧
      TemporalGauge.gain g ρ (fun q => (field g (d q.1) q.2).1)
        (fun q => (field g (d q.1) q.2).2.2) ∈ rampGains g h a₀ a₁ := by
  let p := rampSource g h ρ hρ.1.continuous
  have jet := rampSource_jets g h hρ
  obtain ⟨b⟩ : Nonempty (DiscreteSpectral.Resolution A) := Picard.referenceHessian_resolution g
  obtain ⟨C,hC,est⟩ := MonopoleCompact.graph_interpolation g (u := Picard.referenceConfig a) h₀ 0 0
  have sm : ContDiff ℝ ∞ x := (local_spectral b (physicalEquiv g) (Picard.referenceHessian_symmetric g)).smooth_time
    (graphL4 g h₀ 0 0) (quadraticFiber.holderL g.vol 4 4 2) hC est cx jet (fun s => by
      rw [iteratedDeriv_zero]
      exact flow s)
  obtain ⟨d,hd,cs,mem⟩ := reference_gain g h hρ x sm fun s => (flow s).congr_deriv (by
    change -(T (x s)+(Q (x s) (x s)+(couplingColumn g (ρ s)-smoothAsLp g (magneticSource g h)))) = _
    abel)
  refine ⟨d,hd,cs,mem ⟨2*(S:ℝ)^2,fun q => ?_⟩⟩
  let Φ := fun y => (field g (d q.1) y).2.1
  have bnd : ∀ᵐ y ∂g.vol, ‖Φ y‖ ≤ S := by
    have cap' := cap q.1
    have e : J (x q.1) = smoothAsLp g (d q.1) := by
      rw [← hd]
      exact (graphValue_test g (u := Picard.referenceConfig a) h₀ 0 0 (d q.1)).trans (physicalEquiv_coe g _)
    rw [e] at cap'
    filter_upwards [cap',smoothAsLp_ae g (d q.1)] with y h1 h2
    simpa only [h2,ContinuousLinearEquiv.symm_apply_apply] using h1
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  have cp : Continuous (fun y => ‖Φ y‖) := (spinPart.continuous.comp (field_smooth g (d q.1)).continuous).norm
  have point := Measure.eq_of_ae_eq (bnd.mono (fun y h => min_eq_left h :
    ∀ y, ‖Φ y‖ ≤ S → min ‖Φ y‖ (S:ℝ) = ‖Φ y‖)) (cp.min continuous_const) cp
  have atPoint : ‖Φ q.2‖ ≤ S := min_eq_left_iff.mp (congrFun point q.2)
  change realPair (Φ q.2) (Φ q.2) ≤ _
  rw [← spinPair_value,spinPair_self]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le (Φ q.2)).trans atPoint) 2,
    pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le (Φ q.2)).trans atPoint) 2]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers
