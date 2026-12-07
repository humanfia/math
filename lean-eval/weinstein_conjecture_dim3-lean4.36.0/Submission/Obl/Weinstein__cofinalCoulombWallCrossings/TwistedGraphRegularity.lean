-- Adapted from this LOT tree, o070/x0183 at 3141dfd, TwistedGraphRegularity.lean.
-- Adapted from this LOT tree, o060/98472b2 at 98472b2, TwistedGraphRegularity.lean.
-- Adapted from this LOT tree, o060/x0157 at 1311db1, TwistedGraphRegularity.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombSmoothRealization

/-! # A time-dependent smooth connection in the corrected graph equation -/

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

/-- The physical linear coupling to a fixed smooth variation, acting on the
first spatial graph itself. A pure connection column gives the Dirac twist. -/
def graphTwist (d : Domain g) : X →L[ℝ] X :=
  (MixedMultiplication.mixed g h₀ 0 1 quadraticVariation).flip (K (V d))

theorem graphTwist_value (d : Domain g) (w : X) : J (graphTwist g h d w) = Q w (K d) := by
  have inv : G (K (V d)) = K d := (ShiftedHessian.graphInverse_test g h₀ 0 1 _).trans
    (congrArg K (ShiftedHessian.inverse_forward g h₀ 0 1 d))
  exact (MixedMultiplication.mixed_value g h₀ 0 1 quadraticVariation Q
    (SpatialTimePowers.quadratic_measured g h₀ 0 1) w (K (V d))).trans (congrArg (Q w) inv)

/-- Multiplication by a fixed smooth Dirac column preserves all previously
attained spatial orders, also after differentiating the trajectory in time. -/
theorem graphTwist_lift (d : Domain g) {x : ℝ → X} {k : ℕ} (hx : SmoothLift G k x) :
    SmoothLift G k (fun t => graphTwist g h d (x t)) := by
  cases k with
  | zero => exact ⟨_,(graphTwist g h d).contDiff.comp hx.smooth,fun _ => rfl⟩
  | succ m =>
    obtain ⟨v,cv,hv⟩ := hx
    let M := GraphPowerProduct.product g h₀ 0 1 m quadraticVariation
    let b := K ((V^(m+1)) d)
    have hb : (G^(m+1)) b = K d := (ShiftedHessian.graphInverse_pow_test g h₀ 0 1 (m+1) _).trans
      (congrArg K (ShiftedHessian.inverse_forward_pow g h₀ 0 1 (m+1) d))
    refine ⟨fun t => M (v t) b,?_,fun t => ?_⟩
    · simpa only [Function.comp_def] using (M.contDiff.comp cv).clm_apply (contDiff_const (c := b))
    · apply ((physicalEquiv g).injective.comp (GraphHilbert.inclusion_injective A (operator_symmetric g h₀ 0 1)))
      have q := GraphPowerProduct.product_value g h₀ 0 1 m quadraticVariation Q
        (SpatialTimePowers.quadratic_measured g h₀ 0 1) (v t) b
      rw [hv,hb] at q
      exact q.trans (graphTwist_value g h d (x t)).symm

/-- The interpolating Dirac coefficient may vary smoothly across both
vertical and horizontal legs of the finite family. -/
theorem twisted_graph_time (res : DiscreteSpectral.Resolution A) (d : Domain g) {x : ℝ → X}
    {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) {p : ℝ → SectionL2 g} (hp : ContDiff ℝ ∞ p)
    (cx : Continuous x)
    (flow : ∀ t, let f := Q (x t) (x t) + (α t • Q (x t) (K d)+p t)
      HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) :
    ContDiff ℝ ∞ x := by
  let F := quadraticFiber.holderL g.vol 4 4 2
  let raw (z : Lp Variation 4 g.vol × ℝ) := F z.1 z.1 + (α z.2 • F z.1 (L (K d))+p z.2)
  have sr : ContDiff ℝ ∞ raw := ((F.contDiff.comp contDiff_fst).clm_apply contDiff_fst).add
    (((hα.comp contDiff_snd).smul ((F.contDiff.comp contDiff_fst).clm_apply contDiff_const)).add (hp.comp contDiff_snd))
  let N (z : Lp Variation 4 g.vol × ℝ) := raw z-B (raw z)-σ z.1 (B (raw z))
  have sn : ContDiff ℝ ∞ N := (sr.sub ((B).contDiff.comp sr)).sub
    (((σ).contDiff.comp contDiff_fst).clm_apply ((B).contDiff.comp sr))
  obtain ⟨C,hC,interp⟩ := MonopoleCompact.graph_interpolation g h₀ 0 1
  exact SmoothGraphFlow.smooth_time (local_spectral res (physicalEquiv g) (operator_symmetric g h₀ 0 1))
    L sn hC interp cx flow

set_option maxHeartbeats 1600000

variable [ConnectedSpace M]

/-- The graph-valued effective source, including the variable Dirac coefficient
times the unknown spinor, has smooth lifts of all orders along a solution. -/
theorem twisted_source_lifts (res : DiscreteSpectral.Resolution A) (d : Domain g) {x p : ℝ → X}
    (hp : ∀ k, SmoothLift G k p) {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (cx : Continuous x)
    (sp : ∀ t, P (x t) = x t)
    (flow : ∀ t, let f := Q (x t) (x t) + (α t • Q (x t) (K d)+J (p t))
      HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) :
    ∀ k, SmoothLift G k (fun t => α t • graphTwist g h d (x t)+p t) := by
  let b (s : ℝ) := α s • graphTwist g h d (x s)+p s
  have sx := twisted_graph_time g h res d hα ((J).contDiff.comp (hp 0).smooth) cx flow
  have cb : ContDiff ℝ ∞ b := (hα.smul ((graphTwist g h d).contDiff.comp sx)).add (hp 0).smooth
  have rel (k : ℕ) (hx : SmoothLift G k x) : SmoothLift G k b := by
    obtain ⟨w,cw,hw⟩ := graphTwist_lift g h d hx
    obtain ⟨v,cv,hv⟩ := hp k
    exact ⟨fun t => α t • w t+v t,(hα.smul cw).add cv,fun t => by simp only [b,map_add,map_smul,hw,hv]⟩
  have bj (s : ℝ) : J (b s) = α s • Q (x s) (K d)+J (p s) := by
    change J (α s • graphTwist g h d (x s) + p s) = _
    rw [map_add,map_smul,graphTwist_value]
  have lifts (k : ℕ) : SmoothLift G k (fun t => augmentedField g h (x t) (J (b t))) :=
    relative_augmented_lifts g h sx cb rel sp (fun t => by dsimp only; rw [bj]; exact flow t) k
  intro k
  apply rel k
  have eq (t : ℝ) := augmented_spatial g h (x t) (J (b t)) (sp t)
  exact funext eq ▸ projected_lift g h₀ 0 1 spatialRows (lifts k)

/-- Joint realization with the signed exact scalar column for the entire twisted source. -/
theorem smooth_twisted_solution_column (res : DiscreteSpectral.Resolution A) (d : Domain g)
    (β : ℝ → Domain g) (src : ∀ k, SmoothLift G k (fun t => K (β t)))
    {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) {x : ℝ → X} (cx : Continuous x) (sp : ∀ t, P (x t) = x t)
    (flow : ∀ t, let f := Q (x t) (x t) + (α t • Q (x t) (K d) + smoothAsLp g (β t))
      HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) :
    ∃ u z : ℝ → Domain g, (∀ t, K (u t) = x t) ∧
      TimePath.Smooth I (fun q : ℝ × M => field g (u q.1) q.2) ∧
      TimePath.Smooth I (fun q : ℝ × M => field g (z q.1) q.2) ∧
      TimePath.Smooth I (fun q : ℝ × M => (field g (GaugePrimitive.basedPart g h₀ 0 1
        (onSmooth g scalarBlock (z q.1))) q.2).2.2) ∧
      (∀ t y, (field g (u t) y).2.2 = 0) ∧
      (∀ t, smoothAsLp g (A (onSmooth g scalarBlock (z t))) =
        -B (Q (x t) (x t) + (α t • Q (x t) (K d) + smoothAsLp g (β t)))) ∧
      ∀ t y, HasDerivAt (fun s => field g (u s) y)
        (basedVelocity g h (u t) (z t) (α t • testProduct g quadraticVariation (u t) d + β t) y) t := by
  let p (t : ℝ) := K (β t)
  let ext (t : ℝ) := α t • graphTwist g h d (x t)+p t
  have inc (t : ℝ) : J (p t) = smoothAsLp g (β t) := (graphValue_test g h₀ 0 1 _).trans (physicalEquiv_coe g _)
  have el (k : ℕ) : SmoothLift G k ext := twisted_source_lifts g h res d src hα cx sp
    (fun t => by dsimp only; rw [inc]; exact flow t) k
  obtain ⟨v,hv,_,_⟩ := SpatialTimePowers.joint_core g h₀ 0 1 el
  have ve (t : ℝ) : K (v 0 t) = ext t := by simpa only [iteratedDeriv_zero] using hv 0 t
  have ev (t : ℝ) : smoothAsLp g (v 0 t) = α t • Q (x t) (K d)+smoothAsLp g (β t) := by
    rw [←physicalEquiv_coe,←graphValue_test g h₀ 0 1,ve]
    change J (α t • graphTwist g h d (x t)+p t) = _
    rw [map_add,map_smul,graphTwist_value,inc]
  have vl (k : ℕ) : SmoothLift G k (fun t => K (v 0 t)) := (funext ve).symm ▸ el k
  obtain ⟨u,z,vu,cu,cz,cb,sz,col,ode⟩ := smooth_based_solution g h res (v 0) vl cx sp
    (fun t => by dsimp only; rw [ev]; exact flow t)
  have column (t : ℝ) := (col t).trans (congrArg (fun b : SectionL2 g => -B (Q (x t) (x t)+b)) (ev t))
  refine ⟨u,z,vu,cu,cz,cb,sz,column,fun t y => ?_⟩
  have source : v 0 t = α t • testProduct g quadraticVariation (u t) d+β t := by
    apply ShiftedHessian.measured_core_injective g
    let w := testProduct g quadraticVariation (u t) d
    have m : smoothAsLp g w = Q (x t) (K d) := by
      exact (SpatialTimePowers.quadratic_measured g h₀ 0 1 (u t) d).trans
        (congrArg (fun y : X => Q y (K d)) (vu t))
    change smoothAsLp g (v 0 t) = smoothAsLp g (α t • w+β t)
    exact (ev t).trans (((smoothAsLp g).map_add (α t • w) (β t)).trans
      (congrArg (fun y : SectionL2 g => y+smoothAsLp g (β t))
        (((smoothAsLp g).map_smul (α t) w).trans (congrArg (α t • ·) m)))).symm
  simpa only [source] using ode t y

/-- Jointly smooth physical realization of the interpolated Dirac flow. The
additional source in the pointwise velocity is the concrete smooth product
of the unknown with the prescribed connection column. -/
theorem smooth_twisted_solution (res : DiscreteSpectral.Resolution A) (d : Domain g)
    (β : ℝ → Domain g) (src : ∀ k, SmoothLift G k (fun t => K (β t)))
    {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) {x : ℝ → X} (cx : Continuous x) (sp : ∀ t, P (x t) = x t)
    (flow : ∀ t, let f := Q (x t) (x t) + (α t • Q (x t) (K d) + smoothAsLp g (β t))
      HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) :
    ∃ u z : ℝ → Domain g, (∀ t, K (u t) = x t) ∧
      TimePath.Smooth I (fun q : ℝ × M => field g (u q.1) q.2) ∧
      TimePath.Smooth I (fun q : ℝ × M => field g (z q.1) q.2) ∧
      TimePath.Smooth I (fun q : ℝ × M => (field g (GaugePrimitive.basedPart g h₀ 0 1
        (onSmooth g scalarBlock (z q.1))) q.2).2.2) ∧
      (∀ t y, (field g (u t) y).2.2 = 0) ∧
      ∀ t y, HasDerivAt (fun s => field g (u s) y)
        (basedVelocity g h (u t) (z t) (α t • testProduct g quadraticVariation (u t) d + β t) y) t := by
  obtain ⟨u,z,core,su,sz,sb,pure,_,ode⟩ := smooth_twisted_solution_column g h res d β src hα cx sp flow
  exact ⟨u,z,core,su,sz,sb,pure,ode⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
