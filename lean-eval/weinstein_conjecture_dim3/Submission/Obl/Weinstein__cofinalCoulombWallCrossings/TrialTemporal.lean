-- Adapted from this LOT tree, o070/x0183 at fb27250, TrialTemporal.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, TrialTemporal.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, TrialTemporal.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialVelocityField
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SpatialMeasurement
import Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticGauge

/-! # Realizing the finite Coulomb velocity in a temporal cylinder -/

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

def trajectoryField (n : ℕ) (c : ℝ → C n) (z : ℝ → X n) (p : ℝ × M) : Variation :=
  (g.frame.components h p.2 + (field g (c p.1).val p.2).1,(field g (c p.1).val p.2).2.1,
    trialTimeComponent g n (z p.1) p.2)

theorem smooth_trajectoryField (n : ℕ) {d : ℝ → C n} {z : ℝ → X n}
    (hd : ContDiff ℝ ∞ d) (hz : ContDiff ℝ ∞ z) : TimePath.Smooth I (trajectoryField g h n d z) := by
  have dh : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (g.frame.components h) :=
    contMDiff_pi_module_iff.mpr fun k => contMDiff_oneForm_apply h (g.frame.vec k)
  have ds := smooth_trial_path g n hd
  exact ((dh.comp contMDiff_snd).add (formPart.contDiff.contMDiff.comp ds)).prodMk_space
    ((spinPart.contDiff.contMDiff.comp ds).prodMk_space (smooth_trial_time g n hz))

private theorem phase_sign (b : ℝ) (w : Spinor) :
    (Complex.I*((-b:ℝ):ℂ)) • w = -(b • (Complex.I • w)) := by
  rw [Complex.ofReal_neg,mul_neg,neg_smul,mul_comm,mul_smul]
  rfl

/-- The extended covariant velocity is exactly the negative measured corrected
gradient, recovered from the finite path and its single based time component. -/
theorem trajectory_velocity (n : ℕ) (d : ℝ → C n) (z : ℝ → X n) (v : C n) (t : ℝ)
    (hz : z t = scalar (trialPhaseOperator g n (d t)) v)
    (dx : HasDerivAt d (-tangent (trialPhaseOperator g n (d t)) v) t) (p : M) :
    KineticTests.velocity g (trajectoryField g h n d z) (t,p) = -field g (velocityDomain g n (d t) v) p := by
  let w := tangent (trialPhaseOperator g n (d t)) v
  let b := fun y => (field g (potentialLift g n (z t)) y).2.2
  let F := trajectoryField g h n d z
  have dv := trial_path_derivative g n dx p
  have db (k : Fin 3) : HasDerivAt (fun u => (F (u,p)).1 k) (-(field g w.val p).1 k) t :=
    ((((ContinuousLinearMap.proj k).comp formPart).hasFDerivAt.comp_hasDerivAt t dv).const_add (g.frame.components h p k))
  have ds : HasDerivAt (fun u => (F (u,p)).2.1) (-(field g w.val p).2.1) t :=
    spinPart.hasFDerivAt.comp_hasDerivAt t dv
  have ez (k : Fin 3) : (field g (z t).val p).1 k = -g.frame.deriv k b p :=
    congrArg (fun u : Variation => u.1 k) (potentialLift_field g n (z t) p)
  rw [velocityDomain_rows]
  dsimp only
  rw [← hz]
  apply Prod.ext
  · funext k
    change deriv (fun u => (F (u,p)).1 k) t - g.frame.deriv k (trialTimeComponent g n (z t)) p =
      -((field g w.val p).1 k-g.frame.deriv k b p)
    rw [(db k).deriv,trialTimeComponent_gradient,ez]
    ring
  · apply Prod.ext
    · change deriv (fun u => (F (u,p)).2.1) t +
        (Complex.I*((trialTimeComponent g n (z t) p:ℝ):ℂ)) • (field g (d t).val p).2.1 =
          -((field g w.val p).2.1+b p • (Complex.I • (field g (d t).val p).2.1))
      rw [ds.deriv,trialTimeComponent_eq,phase_sign]
      abel
    · exact (neg_zero).symm

/-- There is a genuine temporal cylinder with exactly these covariant speeds.
The fields are smooth on all spacetime, and curvature and spinor mass are preserved. -/
theorem trajectory_kinetic (n : ℕ) (d v : ℝ → C n) (z : ℝ → X n) (hd : ContDiff ℝ ∞ d)
    (hz : ContDiff ℝ ∞ z) (scalar_eq : ∀ t, z t = scalar (trialPhaseOperator g n (d t)) (v t))
    (dx : ∀ t, HasDerivAt d (-tangent (trialPhaseOperator g n (d t)) (v t)) t) :
    ∃ (Q : Lorenz.Angle I M) (u : Cylinder I M), Extended.gauged g Q u = trajectoryField g h n d z ∧
      ∀ t, (∫ p, u.kinetic (t,p) ∂g.vol) = ‖velocityDomain g n (d t) (v t)‖^2 := by
  let F := trajectoryField g h n d z
  have smoothF := smooth_trajectoryField g h n hd hz
  obtain ⟨Q,u,eqn⟩ := KineticTests.temporal_representation g smoothF
  refine ⟨Q,u,eqn,fun t => ?_⟩
  have kinetic := KineticTests.gauged_kinetic g Q u t
  rw [KineticTests.path,ReferenceFlow.CylinderCore.norm_measured_sq] at kinetic
  rw [← kinetic,norm_sq_eq]
  apply integral_congr_ae (.of_forall fun p => ?_)
  rw [eqn,trajectory_velocity g h n d z (v t) t (scalar_eq t) (dx t) p,map_neg,norm_neg,physical_norm_sq]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
