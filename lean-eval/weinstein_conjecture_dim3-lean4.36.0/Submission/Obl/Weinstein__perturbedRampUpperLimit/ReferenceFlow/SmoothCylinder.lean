-- Adapted from this LOT tree, o058/x0145 at 3ac5e5c, SmoothCylinder.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WordEvaluation
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.JointFrameJets

/-! # Smooth physical representatives of strong monopole trajectories -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Set Filter Function MeasureTheory UniformSpace ShiftedHessian
open scoped Topology ContDiff Manifold
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t
local notation "G" => graphInverse g hu r t
local notation "V" => inverseCoreLinear g hu r t
local notation "U" => forwardCore g hu r t
local notation "X" => GraphHilbert.Space A
local notation "D₁" => GraphHilbert.Domain A

/-- All spatial and temporal jets of a curve with smooth lifts have
jointly smooth representatives. Evaluation at a spatial point commutes
with differentiation in time. -/
theorem joint_core {x : ℝ → X} (hx : ∀ k, SmoothLift G k x) :
    ∃ d : ℕ → ℝ → Domain g,
      (∀ j s, GraphHilbert.testGraph A (d j s) = iteratedDeriv j x s) ∧
      (∀ j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Variation) ∞
        (fun q : ℝ × M => field g (d j q.1) q.2)) ∧
      ∀ j s y, HasDerivAt (fun b => field g (d j b) y) (field g (d (j+1) s) y) s := by
  obtain ⟨d,hd⟩ := time_core g hu r t hx
  have path := word_time_derivative g hu r t hx d hd
  have cont (j w) : Continuous (fun q : ℝ × M => frameJet g.frame w (field g (d j q.1)) q.2) := by
    have cc : Continuous (fun b => wordCore g w (d j b)) :=
      continuous_iff_continuousAt.mpr (fun b => (path j w b).continuousAt)
    exact continuous_eval.comp ((cc.comp continuous_fst).prodMk continuous_snd)
  have der (j w s y) : HasDerivAt (fun b => frameJet g.frame w (field g (d j b)) y)
      (frameJet g.frame w (field g (d (j+1) s)) y) s :=
    (ContinuousMap.evalCLM ℝ (M := Variation) y).hasFDerivAt.comp_hasDerivAt s (path j w s)
  refine ⟨d,hd,fun j => ?_,fun j s y => der j [] s y⟩
  have h := joint_of_frame_jets c g.frame (fun k s => field g (d (j+k) s))
    (fun k s => field_smooth g _) (fun k w => cont (j+k) w)
    (fun k w s y => der (j+k) w s y)
  simpa only [Nat.add_zero] using h

/-- The algebraic graph residual at a test vector admits its pointwise
smooth spatial representative. -/
theorem core_residual (v : Domain g) (η : ℝ) :
    monopoleResidual g hu r (GraphHilbert.testGraph (operator g hu r 1) v,η) =
      smoothAsLp g (operator g hu r 1 v + η • couplingTest g + testProduct g quadraticVariation v v) := by
  let A₁ := operator g hu r 1
  let z := GraphHilbert.testGraph A₁ v
  change graphAction g hu r 1 z + η • smoothAsLp g (couplingTest g) +
    graphBilinear g hu r 1 quadraticFiber z z = _
  rw [← quadraticProduct_measured,show graphAction g hu r 1 z = smoothAsLp g (A₁ v) from
    (graphAction_test g hu r 1 v).trans (physicalEquiv_coe g _)]
  simp only [map_add,map_smul,A₁]

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
theorem core_rows (v : Domain g) (η : ℝ) (y : M) :
    field g (operator g hu r 1 v + η • couplingTest g + testProduct g quadraticVariation v v) y =
      sliceResidual g (u := u) r (field g v) η y := by
  apply fiberEquiv.injective
  rw [sliceResidual_eq g hu r (field_smooth g v)]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply]
  rfl

/-- A uniformly graph-bounded strong solution with smooth spatial source
is a jointly smooth pointwise solution on the full cylinder. -/
theorem smooth_solution (b : DiscreteSpectral.Resolution (operator g hu r 1))
    (p : Domain g) {ρ : ℝ → ℝ} {a₀ a₁ : ℝ} (hρ : Submission.Lib.FloerContinuationData.UnitRamp a₀ a₁ ρ)
    (x : ℝ → GraphHilbert.Space (operator g hu r 1)) {R : ℝ} (cx : Continuous x) (xr : ∀ s, ‖x s‖ ≤ R)
    (flow : ∀ s, HasDerivAt (fun q => graphValue g hu r 1 (x q)) (-(monopoleResidual g hu r (x s,ρ s)-smoothAsLp g p)) s) :
    ∃ d : ℝ → Domain g, (∀ s, GraphHilbert.testGraph (operator g hu r 1) (d s) = x s) ∧
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Variation) ∞ (fun q : ℝ × M => field g (d q.1) q.2) ∧
      ∀ s y, HasDerivAt (fun q => field g (d q) y)
        (field g p y - sliceResidual g (u := u) r (field g (d s)) (ρ s) y) s := by
  let A₁ := operator g hu r 1
  let J := graphValue g hu r 1
  have lift := monopole_spatial_lifts g hu r b p hρ x cx xr flow
  obtain ⟨d,hd,cs,dt⟩ := joint_core g hu r 1 lift
  have val (s : ℝ) : GraphHilbert.testGraph A₁ (d 0 s) = x s := by simpa only [iteratedDeriv_zero] using hd 0 s
  have dx (s : ℝ) : GraphHilbert.testGraph A₁ (d 1 s) = deriv x s := by simpa only [iteratedDeriv_one] using hd 1 s
  refine ⟨d 0,val,cs 0,fun s y => ?_⟩
  have diff := (J.hasFDerivAt.comp_hasDerivAt s ((contDiff_infty_iff_deriv.mp (lift 0).smooth).1 s).hasDerivAt).unique (flow s)
  rw [← dx,← val s,core_residual] at diff
  have ic := (graphValue_test g hu r 1 (d 1 s)).trans (physicalEquiv_coe g _)
  change J (GraphHilbert.testGraph A₁ (d 1 s)) = _ at ic
  rw [ic,neg_sub,← map_sub] at diff
  have eq := congrArg (fun w => field g w y) (measured_core_injective g diff)
  simp only [map_sub,Pi.sub_apply,core_rows] at eq
  exact eq ▸ dt 0 s y

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers
