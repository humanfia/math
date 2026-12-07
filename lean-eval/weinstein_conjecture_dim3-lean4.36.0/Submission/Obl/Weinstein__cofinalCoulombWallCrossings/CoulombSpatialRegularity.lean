-- Adapted from this LOT tree, o070/x0183 at fb27250, CoulombSpatialRegularity.lean.
-- Adapted from this LOT tree, o060/98472b2, CoulombSpatialRegularity.lean.
-- Adapted from this LOT tree, o060/x0157 at a2c2283, CoulombSpatialRegularity.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ScalarQuadratic
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ProjectedSpatialPowers
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoupledGraphFlow
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SmoothCylinder

/-! # Spatial and temporal regularity of the corrected continuum Coulomb equation -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers (SmoothLift)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves scalarBlock)
open Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
open Set Function MeasureTheory Filter UniformSpace HessianGradient
open scoped Manifold ContDiff GraphHilbert VariationHilbert Topology ENNReal NNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "X" => GraphHilbert.Space A
local notation "K" => GraphHilbert.testGraph A
local notation "J" => graphValue g h₀ 0 1
local notation "T" => graphAction g h₀ 0 1
local notation "L" => graphL4 g h₀ 0 1
local notation "U" => ShiftedHessian.inverse g h₀ 0 1
local notation "G" => ShiftedHessian.graphInverse g h₀ 0 1
local notation "P" => powerMap g h₀ 0 1 0 spatialRows
local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber
local notation "σ" => GaugePrimitive.phaseMap g h₀ 0 1
local notation "B" => exactProjection g

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have e : (4:ℝ≥0)⁻¹+4⁻¹=2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun z : ℝ≥0 => (z:ℝ≥0∞)) e

/-- Smooth scalar coefficients of finitely many smooth columns give smooth
sources in every shifted graph space. -/
theorem finite_source_lifts {ι : Type*} (F : Finset ι) (v : ι → Domain g) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ F, ContDiff ℝ ∞ (f i)) (k : ℕ) :
    SmoothLift G k (fun s => ∑ i ∈ F, f i s • K (v i)) := by
  let V := ShiftedHessian.forwardCore g h₀ 0 1
  refine ⟨fun s => ∑ i ∈ F, f i s • K ((V^k) (v i)),?_,fun s => ?_⟩
  · exact ContDiff.sum (fun i hi => (hf i hi).smul contDiff_const)
  · simp only [map_sum,map_smul,ShiftedHessian.graphInverse_pow_test,ShiftedHessian.inverse_forward_pow,V]

/-- Insert the negative based primitive as the scalar row of the spatial field. -/
def augmentedField (x : X) (p : SectionL2 g) : X :=
  x-scalarPotential g h (B (Q x x + p))

/-- The physical rows recover the input Coulomb field. -/
theorem augmented_spatial (x : X) (p : SectionL2 g) (sp : P x = x) : P (augmentedField g h x p) = x := by
  rw [augmentedField,map_sub,sp,spatial_potential_zero,sub_zero]

/-- The corrected, generally nonlocal source still gives a graph-smooth
time curve with an arbitrary smooth time-dependent magnetic force. -/
theorem corrected_graph_time (b : DiscreteSpectral.Resolution A) {x : ℝ → X} {p : ℝ → SectionL2 g}
    (cx : Continuous x) (cp : ContDiff ℝ ∞ p)
    (flow : ∀ t, let f := Q (x t) (x t)+p t
      HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) :
    ContDiff ℝ ∞ x := by
  let F := quadraticFiber.holderL g.vol 4 4 2
  let raw (z : Lp Variation 4 g.vol × ℝ) := F z.1 z.1 + p z.2
  have sr : ContDiff ℝ ∞ raw := ((F.contDiff.comp contDiff_fst).clm_apply contDiff_fst).add (cp.comp contDiff_snd)
  let N (z : Lp Variation 4 g.vol × ℝ) := raw z-B (raw z)-σ z.1 (B (raw z))
  have sn : ContDiff ℝ ∞ N := (sr.sub ((B).contDiff.comp sr)).sub
    (((σ).contDiff.comp contDiff_fst).clm_apply ((B).contDiff.comp sr))
  obtain ⟨C,hC,interp⟩ := MonopoleCompact.graph_interpolation g h₀ 0 1
  exact SmoothGraphFlow.smooth_time (local_spectral b (physicalEquiv g) (operator_symmetric g h₀ 0 1))
    L sn hC interp cx flow

variable [ConnectedSpace M]

/-- The scalar-augmented equation also gains every Sobolev order when the
external term preserves each order of the physical field. -/
theorem relative_augmented_lifts {x p : ℝ → X} (cx : ContDiff ℝ ∞ x) (cp : ContDiff ℝ ∞ p)
    (hp : ∀ k, SmoothLift G k x → SmoothLift G k p) (sp : ∀ t, P (x t) = x t)
    (flow : ∀ t, let f := Q (x t) (x t)+J (p t)
      HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) (k : ℕ) :
    SmoothLift G k (fun t => augmentedField g h (x t) (J (p t))) := by
  let z (t : ℝ) := augmentedField g h (x t) (J (p t))
  let raw (t : ℝ) := Q (x t) (x t)+J (p t)
  let H := ShiftedHessian.kernelProjection g h₀ 0 1
  let b (t : ℝ) := U (H (J (z t)))-p t
  have cr : ContDiff ℝ ∞ raw := by
    simpa only [raw,Function.comp_def] using (((Q).contDiff.comp cx).clm_apply cx).add ((J).contDiff.comp cp)
  have cz : ContDiff ℝ ∞ z := cx.sub ((scalarPotential g h).contDiff.comp ((B).contDiff.comp cr))
  have ck : ContDiff ℝ ∞ (fun t => U (H (J (z t)))) := (U).contDiff.comp (H.contDiff.comp ((J).contDiff.comp cz))
  have cb : ContDiff ℝ ∞ b := ck.sub cp
  have val (t : ℝ) : P (z t) = x t := augmented_spatial g h _ _ (sp t)
  have hb (j : ℕ) (hz : SmoothLift G j z) : SmoothLift G j b := by
    have hx : SmoothLift G j x := funext val ▸ projected_lift g h₀ 0 1 spatialRows hz
    obtain ⟨v,cv,hv⟩ := hp j hx
    refine ⟨fun t => U (H (J (z t)))-v t,ck.sub cv,fun t => ?_⟩
    rw [map_sub,ShiftedHessian.kernel_graph_pow,hv]
  have der (t : ℝ) : P (deriv z t) = deriv x t := by
    have d := (P).hasFDerivAt.comp_hasDerivAt t ((contDiff_infty_iff_deriv.mp cz).1 t).hasDerivAt
    rw [show (P) ∘ z = x from funext val] at d
    exact d.deriv.symm
  apply relative_spatial_lifts g h₀ 0 1 spatialRows quadraticVariation Q
    (SpatialTimePowers.quadratic_measured g h₀ 0 1) z b cz cb hb _ k
  intro t
  have v : J (deriv x t) = -(T (x t)+(raw t-B (raw t)-σ (L (x t)) (B (raw t)))) :=
    ((J).hasFDerivAt.comp_hasDerivAt t ((contDiff_infty_iff_deriv.mp cx).1 t).hasDerivAt).unique (flow t)
  have shift : (U).symm (z t) = T (z t)+H (J (z t)) :=
    (U).symm_apply_eq.mpr (ShiftedHessian.inverse_shift g h₀ 0 1 (z t)).symm
  rw [shift,map_sub,der,v]
  have ht : T (z t) = T (x t) - B (raw t) := by
    change T (x t - scalarPotential g h (B (raw t))) = _
    rw [map_sub,scalarPotential_action]
  have hq : Q (z t) (z t) = Q (x t) (x t) - σ (L (x t)) (B (raw t)) :=
    quadratic_scalar_potential g h _ _
  rw [ht,hq,show J (b t) = H (J (z t))-J (p t) by
    change J (U (H (J (z t)))-p t) = _
    rw [map_sub,ShiftedHessian.kernel_graph_value]]
  dsimp only [raw]
  abel

/-- After the scalar row is inserted, the local spatial elliptic equation
bootstrap applies at every time and every Sobolev order. -/
theorem augmented_spatial_lifts {x p : ℝ → X} (cx : ContDiff ℝ ∞ x) (cp : ContDiff ℝ ∞ p)
    (hp : ∀ k, SmoothLift G k p) (sp : ∀ t, P (x t) = x t)
    (flow : ∀ t, let f := Q (x t) (x t)+J (p t)
      HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) (k : ℕ) :
    SmoothLift G k (fun t => augmentedField g h (x t) (J (p t))) :=
  relative_augmented_lifts g h cx cp (fun j _ => hp j) sp flow k

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
