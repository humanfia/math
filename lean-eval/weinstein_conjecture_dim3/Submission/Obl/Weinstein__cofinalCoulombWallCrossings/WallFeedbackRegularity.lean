-- Adapted from this LOT tree, o070/x0183 at fb27250, WallFeedbackRegularity.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TwistedGraphRegularity
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoupledGraphFlow
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicTransition
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicPenalty

/-! # Smooth spatial lifts for the coupled harmonic and scalar wall source -/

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
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers (SmoothLift)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves scalarBlock onSmooth)
open Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
open Set Function Filter MeasureTheory UniformSpace HessianGradient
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
local notation "V" => ShiftedHessian.forwardCore g h₀ 0 1
local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber
local notation "σ" => GaugePrimitive.phaseMap g h₀ 0 1
local notation "B" => exactProjection g

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have e : (4:ℝ≥0)⁻¹+4⁻¹=2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun z : ℝ≥0 => (z:ℝ≥0∞)) e

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The field forcing supplied by the contact column, the harmonic penalty and the scalar wall. -/
def wallFeedback (e : Z →ₗ[ℝ] Domain g) {a₀ R η : ℝ} (p : HarmonicWall.Transition a₀ R η)
    (r μ : ℝ) (q : Z) (z : ℝ) : Domain g :=
  r • couplingTest g + (μ + (z+2)*deriv p.k (HarmonicPenalty.height q)) • e (HarmonicPenalty.force q)

/-- A linear measurement of the source is smooth even when the measurement is a spatial
differential operator on the smooth core. Only its finite-dimensional restriction is needed. -/
theorem wallFeedback_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (obs : Domain g →ₗ[ℝ] W) (e : Z →ₗ[ℝ] Domain g) {a₀ R η : ℝ}
    (p : HarmonicWall.Transition a₀ R η) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r μ z : Y → ℝ} {q : Y → Z} (sr : ContDiff ℝ ∞ r) (sm : ContDiff ℝ ∞ μ)
    (sq : ContDiff ℝ ∞ q) (sz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun t => obs (wallFeedback g e p (r t) (μ t) (q t) (z t))) := by
  have sf : ContDiff ℝ ∞ (HarmonicPenalty.force : Z → Z) :=
    (HarmonicPenalty.smooth_height.inv (fun x => (HarmonicPenalty.height_pos x).ne')).smul contDiff_id
  have sk : ContDiff ℝ ∞ (deriv p.k) := (contDiff_infty_iff_deriv.mp p.smooth).2
  have sc := sm.add ((sz.add (contDiff_const (c := (2 : ℝ)))).mul
    (sk.comp (HarmonicPenalty.smooth_height.comp sq)))
  simpa [wallFeedback,Pi.smul_apply,Function.comp_apply] using
    (sr.smul (contDiff_const (c := obs (couplingTest g)))).add
      (sc.smul ((obs.comp e).toContinuousLinearMap.contDiff.comp (sf.comp sq)))

theorem wallFeedback_lifts (e : Z →ₗ[ℝ] Domain g) {a₀ R η : ℝ} (p : HarmonicWall.Transition a₀ R η)
    {r μ z : ℝ → ℝ} {q : ℝ → Z} (sr : ContDiff ℝ ∞ r) (sm : ContDiff ℝ ∞ μ)
    (sq : ContDiff ℝ ∞ q) (sz : ContDiff ℝ ∞ z) (k : ℕ) :
    SmoothLift G k (fun t => K (wallFeedback g e p (r t) (μ t) (q t) (z t))) := by
  refine ⟨_,wallFeedback_smooth g ((K).comp (V^k)) e p sr sm sq sz,fun t => ?_⟩
  exact (ShiftedHessian.graphInverse_pow_test g h₀ 0 1 k _).trans
    (congrArg K (ShiftedHessian.inverse_forward_pow g h₀ 0 1 k _))

/-- The physical graph equation and the wall ODE together regularize the feedback
coefficient along arbitrary smooth horizontal or vertical clocks. -/
theorem coupled_wall_lifts (res : DiscreteSpectral.Resolution A) (d : Domain g)
    (read : SectionL2 g →L[ℝ] Z) (e : Z →ₗ[ℝ] Domain g) {a₀ R η : ℝ}
    (p : HarmonicWall.Transition a₀ R η) {α r μ : ℝ → ℝ}
    (sa : ContDiff ℝ ∞ α) (sr : ContDiff ℝ ∞ r) (sm : ContDiff ℝ ∞ μ)
    {x : ℝ → X} {z : ℝ → ℝ} (cx : Continuous x)
    (wall : ∀ t, HasDerivAt z (HarmonicWall.velocity a₀
      (p.k (HarmonicPenalty.height (read (J (x t))))) (z t)) t)
    (flow : ∀ t, let f := Q (x t) (x t) + (α t • Q (x t) (K d) +
      smoothAsLp g (wallFeedback g e p (r t) (μ t) (read (J (x t))) (z t)))
      HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) :
    ContDiff ℝ ∞ (fun t => (x t,z t)) ∧ ∀ k, SmoothLift G k (fun t =>
      K (wallFeedback g e p (r t) (μ t) (read (J (x t))) (z t))) := by
  let W := ((Lp Variation 4 g.vol × Z) × ℝ) × ℝ
  let q (w : W) := w.1.1.2
  let v (w : W) := w.1.2
  let l (w : W) := w.1.1.1
  let t (w : W) := w.2
  have sq : ContDiff ℝ ∞ q := contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have sv : ContDiff ℝ ∞ v := contDiff_snd.comp contDiff_fst
  have sl : ContDiff ℝ ∞ l := contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have st : ContDiff ℝ ∞ t := contDiff_snd
  let F := quadraticFiber.holderL g.vol 4 4 2
  let raw (w : W) := F (l w) (l w) + (α (t w) • F (l w) (L (K d)) +
    smoothAsLp g (wallFeedback g e p (r (t w)) (μ (t w)) (q w) (v w)))
  have sraw : ContDiff ℝ ∞ raw := ((F.contDiff.comp sl).clm_apply sl).add
    (((sa.comp st).smul ((F.contDiff.comp sl).clm_apply contDiff_const)).add
      (wallFeedback_smooth g (smoothAsLp g) e p (sr.comp st) (sm.comp st) sq sv))
  let N (w : W) := (raw w-B (raw w)-σ (l w) (B (raw w)),
    -HarmonicWall.velocity a₀ (p.k (HarmonicPenalty.height (q w))) (v w))
  have nfield := (sraw.sub ((B).contDiff.comp sraw)).sub
    (((σ).contDiff.comp sl).clm_apply ((B).contDiff.comp sraw))
  have nwall : ContDiff ℝ ∞ (fun w => -HarmonicWall.velocity a₀ (p.k (HarmonicPenalty.height (q w))) (v w)) := by
    unfold HarmonicWall.velocity
    exact (((contDiff_const.mul ((sv.pow 2).sub contDiff_const)).add
      (p.smooth.comp (HarmonicPenalty.smooth_height.comp sq))).neg).neg
  have sN : ContDiff ℝ ∞ N := nfield.prodMk nwall
  obtain ⟨C,hC,interp⟩ := MonopoleCompact.graph_interpolation g h₀ 0 1
  have smooth := SmoothGraphFlow.coupled_smooth_time
    (local_spectral res (physicalEquiv g) (operator_symmetric g h₀ 0 1)) L read hC interp sN
    cx (continuous_iff_continuousAt.mpr fun s => (wall s).continuousAt) (fun s => by
      apply ((flow s).prodMk (wall s)).congr_deriv
      apply Prod.ext
      · rfl
      · change HarmonicWall.velocity _ _ _ = -(0 + -HarmonicWall.velocity _ _ _)
        rw [zero_add,neg_neg]
        rfl)
  exact ⟨smooth,fun k => wallFeedback_lifts g h e p sr sm
    (read.contDiff.comp ((J).contDiff.comp (contDiff_fst.comp smooth))) (contDiff_snd.comp smooth) k⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
