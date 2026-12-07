-- Adapted from this LOT tree, o070/x0183 at fb27250, ReferenceGraphChange.lean.
-- Adapted from this LOT tree, o060/x0157 at 9d2f22b, ReferenceGraphChange.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ReferenceConnectionTwist
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PeriodAction

/-! # Measuring the same trial trajectory in both reference graphs -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.SpinorFrame Submission.Lib.FramedWeitzenbock
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open ActionConfinement Set Filter Function SpectralBands HessianGradient
open scoped NNReal Topology
open scoped Manifold ContDiff GraphHilbert VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "S" => onSmooth g scalarBlock
local notation "Q" => testProduct g quadraticVariation

local notation "g₀" => And.left (reference_solves g (0 : OneForm I (M := M)))
local notation "A₀" => operator g g₀ 0 1
local notation "K" => GraphHilbert.testGraph A
local notation "K₀" => GraphHilbert.testGraph A₀

local notation "J" => graphValue g h₀ 0 1
local notation "J₀" => graphValue g g₀ 0 1
local notation "T" => graphAction g h₀ 0 1
local notation "T₀" => graphAction g g₀ 0 1
local notation "B" => graphBilinear g g₀ 0 1 quadraticFiber
local notation "P" => ShiftedHessian.kernelProjection g h₀ 0 1

/-- Identity on smooth sections, extended from the unperturbed graph to
the perturbed graph through the shifted physical inverse. -/
def referenceGraphChange : GraphHilbert.Space A₀ →L[ℝ] GraphHilbert.Space A :=
  (ShiftedHessian.inverse g h₀ 0 1).toContinuousLinearMap.comp
    (T₀ + (B).flip (K₀ (connectionColumn g h)) + (P).comp J₀)

theorem referenceGraphChange_test (v : Domain g) : referenceGraphChange g h (K₀ v) = K v := by
  let d := connectionColumn g h
  have col : T₀ (K₀ v)+B (K₀ v) (K₀ d) = T (K v) := by
    have left := (graphAction_test g g₀ 0 1 v).trans (physicalEquiv_coe g _)
    have right := (graphAction_test g h₀ 0 1 v).trans (physicalEquiv_coe g _)
    have mixed := SpatialTimePowers.quadratic_measured g g₀ 0 1 v d
    exact (congrArg₂ (fun x y : SectionL2 g => x+y) left mixed.symm).trans
      (((smoothAsLp g).map_add (A₀ v) (Q v d)).symm.trans
        ((congrArg (smoothAsLp g) (reference_connection_twist g h v).symm).trans right.symm))
  have val : J₀ (K₀ v) = J (K v) := (graphValue_test g g₀ 0 1 v).trans (graphValue_test g h₀ 0 1 v).symm
  change ShiftedHessian.inverse g h₀ 0 1 (T₀ (K₀ v)+B (K₀ v) (K₀ d)+P (J₀ (K₀ v))) = K v
  rw [col,val,ShiftedHessian.inverse_shift]

/-- Strong graph convergence on compact time intervals may be transported
to the reference of the marked fiber without choosing a new subsequence. -/
theorem rebase_graph_limit {ι : Type*} {l : Filter ι} (v : ι → ℝ → Domain g) (u : ℝ → Domain g) {s : Set ℝ}
    (conv : TendstoUniformlyOn (fun i t => K₀ (v i t)) (fun t => K₀ (u t)) l s) :
    TendstoUniformlyOn (fun i t => K (v i t)) (fun t => K (u t)) l s := by
  simpa only [Function.comp_def,referenceGraphChange_test] using
    (referenceGraphChange g h).uniformContinuous.comp_tendstoUniformlyOn conv

/-- One action bound works for the whole convex interpolation at every
field with a bounded ordinary graph in a period gauge. -/
theorem mixed_action_bound [ConnectedSpace M] (L R : ℝ≥0) :
    ∃ C ≥ (0:ℝ), ∀ (s θ : ℝ) (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q),
      (∀ x, q x * star (q x) = 1) → (∀ j x, g.frame.deriv j q x = Complex.I*(p.val x j:ℂ)*q x) →
      ∀ v : Domain g, (∀ x, (field g v x).2.2 = 0) → |s| ≤ L → 0 ≤ θ → θ ≤ 1 →
      ‖K₀ (periodShift g p hq v)‖ ≤ R →
      |(1-θ)*CoulombAction.action g g₀ 0 s (K₀ v)+θ*CoulombAction.action g h₀ 0 s (K v)| ≤ C := by
  obtain ⟨C₀,hC₀,base⟩ := ActionConfinement.action_bound g 0 L R
  obtain ⟨C₁,_,pert⟩ := ActionConfinement.action_bound g h L (‖referenceGraphChange g h‖₊*R)
  refine ⟨max C₀ C₁,hC₀.trans (le_max_left ..),?_⟩
  intro s θ p q hq unit dq v sp hs pos le hv
  have p₀ := (base s p hq unit dq v sp hs hv).trans (le_max_left C₀ C₁)
  have h₁ : ‖K (periodShift g p hq v)‖ ≤ ‖referenceGraphChange g h‖*(R:ℝ) := by
    rw [←referenceGraphChange_test]
    exact ((referenceGraphChange g h).le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have p₁ := (pert s p hq unit dq v sp hs h₁).trans (le_max_right C₀ C₁)
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr le),abs_of_nonneg pos]
  have bound := add_le_add (mul_le_mul_of_nonneg_left p₀ (sub_nonneg.mpr le)) (mul_le_mul_of_nonneg_left p₁ pos)
  apply bound.trans_eq
  ring

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
