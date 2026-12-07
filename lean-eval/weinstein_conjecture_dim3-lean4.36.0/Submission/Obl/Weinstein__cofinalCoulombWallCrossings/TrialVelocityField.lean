-- Adapted from this LOT tree, o070/x0183 at fb27250, TrialVelocityField.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, TrialVelocityField.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, TrialVelocityField.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialGaugeLift
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhysicalTrialDynamics
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.FiniteFieldEvaluation

/-! # The smooth gauge-corrected velocity on a finite Coulomb path -/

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
open Set MeasureTheory MorseIndex SpectralBands HessianGradient Module
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S

local notation "X" => exactSpace D S
local notation "B" => scalarSpace D S
local notation "g₀" => And.left (reference_solves g 0)
local notation "A" => operator g g₀ 0 1


local notation "j" => spatialInclusion D S (physicalEquiv g)
local notation "e" => exactInclusion D S (physicalEquiv g)

/-- The actual smooth section whose physical L² representative is the temporal velocity. -/
def velocityDomain (n : ℕ) (d v : C n) : Domain g :=
  let L := trialPhaseOperator g n d
  let z := scalar L v
  (tangent L v).val + z.val + CoulombAction.phaseTest g (potentialLift g n z) d.val

theorem velocityDomain_measured (n : ℕ) (d v : C n) :
    smoothAsLp g (velocityDomain g n d v) = velocity (j n) (e n) (trialPhase g n d.val) v := by
  let L := trialPhaseOperator g n d
  let z := scalar L v
  change smoothAsLp g ((tangent L v).val+z.val+CoulombAction.phaseTest g (potentialLift g n z) d.val) =
    j n (tangent L v)+(e n z+trialPhase g n d.val z)
  rw [map_add,map_add,← potentialLift_phase,← physicalEquiv_coe,← physicalEquiv_coe]
  exact add_assoc ..

theorem velocityDomain_rows (n : ℕ) (d v : C n) (x : M) :
    let L := trialPhaseOperator g n d
    let z := scalar L v
    let w := tangent L v
    let β := fun y => (field g (potentialLift g n z) y).2.2
    field g (velocityDomain g n d v) x =
      (fun k => (field g w.val x).1 k - g.frame.deriv k β x,
       (field g w.val x).2.1 + β x • (Complex.I • (field g d.val x).2.1),0) := by
  intro L z w β
  have spatial := no_scalar g ((mem_spatialSpace D S n w.val).mp w.property).2.1 x
  change field g (w.val + z.val + CoulombAction.phaseTest g (potentialLift g n z) d.val) x = _
  rw [map_add,map_add,Pi.add_apply,Pi.add_apply,potentialLift_field,CoulombAction.phaseTest_field]
  apply Prod.ext
  · funext k
    change (field g w.val x).1 k + -g.frame.deriv k β x + 0 = (field g w.val x).1 k - g.frame.deriv k β x
    rw [add_zero,sub_eq_add_neg]
  · change ((field g w.val x).2.1+0+_,(field g w.val x).2.2+0+0) = _
    rw [spatial,add_zero,add_zero,add_zero]

/-- The time component is the based scalar for the negative exact coordinate.
Its spatial derivative supplies the connection term in temporal gauge. -/
def trialTimeComponent (n : ℕ) (z : X n) (x : M) : ℝ :=
  (field g (potentialLift g n (-z)) x).2.2

theorem trialTimeComponent_eq (n : ℕ) (z : X n) (x : M) :
    trialTimeComponent g n z x = -(field g (potentialLift g n z) x).2.2 := by
  unfold trialTimeComponent
  rw [map_neg,map_neg]
  rfl

theorem trialTimeComponent_gradient (n : ℕ) (z : X n) (x : M) (k : Fin 3) :
    g.frame.deriv k (trialTimeComponent g n z) x = (field g z.val x).1 k := by
  have eqn := congrArg (fun w : Variation => w.1 k) (potentialLift_field g n (-z) x)
  change -(field g z.val x).1 k = -g.frame.deriv k (trialTimeComponent g n z) x at eqn
  exact neg_inj.mp eqn.symm

theorem smooth_trial_path (n : ℕ) {x : ℝ → C n} (hx : ContDiff ℝ ∞ x) :
    ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,Variation) ∞ (fun p : ℝ × M => field g (x p.1).val p.2) :=
  FiniteFields.smooth ((field g).comp (C n).subtype) (fun w => field_smooth g w.val) hx

theorem smooth_trial_time (n : ℕ) {z : ℝ → X n} (hz : ContDiff ℝ ∞ z) :
    ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun p : ℝ × M => trialTimeComponent g n (z p.1) p.2) := by
  have modes := FiniteFields.smooth ((field g).comp (potentialLift g n))
    (fun w => field_smooth g (potentialLift g n w)) hz.neg
  exact gaugePart.contDiff.contMDiff.comp modes

theorem trial_path_derivative (n : ℕ) {x : ℝ → C n} {t : ℝ} {w : C n} (dx : HasDerivAt x w t) (p : M) :
    HasDerivAt (fun u => field g (x u).val p) (field g w.val p) t :=
  FiniteFields.hasDerivAt ((field g).comp (C n).subtype) p dx

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
