-- Adapted from this LOT tree, o070/x0183 at fb27250, TrialMagnetic.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, TrialMagnetic.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, TrialMagnetic.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialObservations
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialPerturbations

/-! # Lossless magnetic kinetic cost in the actual temporal cylinder -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock formTest connectionForm connection_components)
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Submission.Lib.ReebFlow (contMDiff_oneForm_apply)
open Set MeasureTheory MorseIndex SpectralBands HessianGradient Module
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)


local notation "X" => exactSpace D S


local notation "incl" => spatialInclusion D S (physicalEquiv g)
local notation "exactIncl" => exactInclusion D S (physicalEquiv g)

private theorem connectionPair_self (n : ℕ) (w : C n) :
    ⟪(connectionPart g n w).val,w⟫ = ‖(connectionPart g n w).val‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪spinRotation g 0 w.val,w.val⟫ = ⟪spinRotation g 0 w.val,spinRotation g 0 w.val⟫
  rw [inner_eq,inner_eq]
  apply integral_congr_ae (.of_forall fun p => ?_)
  rw [spinRotation_field]
  simp [fiberPair_apply,variationPair,realPair]

/-- Orthogonal projection onto the spatial trials preserves a purely spinorial phase. -/
theorem phaseOperator_connection (n : ℕ) (d : C n) (z : X n) (p : M) :
    (field g ((trialPhaseOperator g n d z).val) p).1 = 0 := by
  let w := trialPhaseOperator g n d z
  let k := connectionPart g n w
  have pair : ⟪k.val,w⟫ = 0 := by
    change ⟪k.val,(incl n).adjoint (trialPhase g n d.val z)⟫ = 0
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact connection_phase g n d.val k.val k.property z
  have eqn : k.val = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp ((connectionPair_self g n w).symm.trans pair)
  exact congrArg (fun u : C n => (field g u.val p).1) eqn

private theorem velocity_connection (n : ℕ) (d v : C n) (p : M) :
    let z := scalar (trialPhaseOperator g n d) v
    (field g (velocityDomain g n d v) p).1 = (field g (v.val+z.val) p).1 := by
  intro z
  let L := trialPhaseOperator g n d
  change (field g ((tangent L v).val+z.val+CoulombAction.phaseTest g (potentialLift g n z) d.val) p).1 = _
  rw [map_add,map_add,Pi.add_apply,Pi.add_apply,CoulombAction.phaseTest_field,map_add,Pi.add_apply]
  change (field g (v.val-(L z).val) p).1 + (field g z.val p).1 + 0 = _
  rw [map_sub,Pi.sub_apply]
  change (field g v.val p).1 - (field g (L z).val p).1 + (field g z.val p).1 + 0 =
    (field g v.val p).1 + (field g z.val p).1
  rw [phaseOperator_connection g n d z,sub_zero,add_zero]

theorem magnetic_dissipation (n : ℕ) (d : ℝ → C n) (z : ℝ → X n) (v : C n) (t : ℝ)
    (hz : z t = scalar (trialPhaseOperator g n (d t)) v)
    (dx : HasDerivAt d (-tangent (trialPhaseOperator g n (d t)) v) t)
    (Q : Lorenz.Angle I M) (u : Cylinder I M) (eqn : Extended.gauged g Q u = trajectoryField g h n d z) :
    (∫ p, ∑ k, (u.velocity (t,p) k)^2 ∂g.vol) ≤ ‖v‖^2 + ‖z t‖^2 := by
  let w := v.val+(z t).val
  have rows (p : M) : u.velocity (t,p) = -(field g w p).1 := by
    funext k
    rw [← Extended.electric_gauged g Q u t p k,eqn]
    have e := congrArg (fun a : Variation => a.1 k) (trajectory_velocity g h n d z v t hz dx p)
    change _ = -(field g (velocityDomain g n (d t) v) p).1 k at e
    rw [velocity_connection g n (d t) v p,← hz] at e
    exact e
  have kin : ‖w‖^2 = ‖v‖^2+‖z t‖^2 := by
    rw [← norm_smoothAsLp g w]
    change ‖smoothAsLp g (v.val+(z t).val)‖^2 = _
    rw [map_add,← physicalEquiv_coe,← physicalEquiv_coe,hz]
    exact (kinetic (incl n) (exactIncl n) (trialPhase g n (d t).val) (window_inner _ _)
      (window_norm _ _) (reference_perp D S (physicalEquiv g) (CoulombAction.scalar_symm g) n) v).trans
      (dissipation (trialPhaseOperator g n (d t)) v)
  rw [← kin,norm_sq_eq]
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  apply integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    (((fiberPair.continuous.comp (field_smooth g w).continuous).clm_apply (field_smooth g w).continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
  filter_upwards with p
  change ∑ k, (u.velocity (t,p) k)^2 ≤ fiberPair (field g w p) (field g w p)
  rw [rows,fiberPair_self]
  simp only [Pi.neg_apply,neg_sq]
  linarith only [sq_nonneg ‖(field g w p).2.1.1‖,sq_nonneg ‖(field g w p).2.1.2‖,sq_nonneg (field g w p).2.2]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
