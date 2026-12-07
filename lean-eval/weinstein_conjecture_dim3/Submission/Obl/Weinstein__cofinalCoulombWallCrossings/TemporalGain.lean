-- Adapted from this LOT tree, o070/x0183 at fb27250, TemporalGain.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, TemporalGain.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, TemporalGain.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialMagnetic
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.RampAction

/-! # Comparing the physical action cost with the temporal gain -/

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


open scoped Interval
local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

private def magneticEnergy (u : Cylinder I M) (t : ℝ) := ∫ p, ∑ k, (u.velocity (t,p) k)^2 ∂g.vol
private def curlPair (u : Cylinder I M) (t : ℝ) := ∫ p, ∑ k, g.frame.components a p k * u.curl g (t,p) k ∂g.vol

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
private theorem magnetic_cont (u : Cylinder I M) :
    Continuous (fun z : ℝ × M => ∑ k, (u.velocity z k)^2) :=
  continuous_finsetSum _ fun k _ => ((contMDiff_pi_module_iff.mp u.smooth_velocity k).continuous).pow _

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
private theorem curlPair_cont (u : Cylinder I M) :
    Continuous (fun z : ℝ × M => ∑ k, g.frame.components a z.2 k * u.curl g z k) :=
  continuous_finsetSum _ fun k _ =>
    ((contMDiff_oneForm_apply a (g.frame.vec k)).continuous.comp continuous_snd).mul
      ((contMDiff_pi_module_iff.mp (TimePath.smooth_curl g.frame u.smoothB) k).continuous)

omit [T2Space M] [I.Boundaryless] in
private theorem gain_integral (u : Cylinder I M) (ρ : ℝ → ℝ) :
    u.gain g ρ = ∫ t in (0:ℝ)..1, deriv ρ t/2*curlPair g u t - magneticEnergy g u t := by
  unfold Cylinder.gain curlPair magneticEnergy
  apply intervalIntegral.integral_congr
  intro t _
  have m : Integrable (fun p => ∑ k, (u.velocity (t,p) k)^2) g.vol := ((magnetic_cont u).comp (continuous_const.prodMk continuous_id) :
    Continuous (fun p => ∑ k, (u.velocity (t,p) k)^2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have c : Integrable (fun p => ∑ k, g.frame.components a p k * u.curl g (t,p) k) g.vol := ((curlPair_cont g u).comp (continuous_const.prodMk continuous_id) :
    Continuous (fun p => ∑ k, g.frame.components a p k * u.curl g (t,p) k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let m₀ := fun p : M => ∑ k, (u.velocity (t,p) k)^2
  let c₀ := fun p : M => ∑ k, g.frame.components a p k * u.curl g (t,p) k
  let b := deriv ρ t / 2
  change (∫ p, -m₀ p + b * c₀ p ∂g.vol) = b * (∫ p, c₀ p ∂g.vol) - ∫ p, m₀ p ∂g.vol
  have mn : Integrable (fun p => -m₀ p) g.vol := m.neg
  have cn : Integrable (fun p => b * c₀ p) g.vol := c.const_mul b
  rw [integral_add mn cn, integral_neg, integral_const_mul]
  ring

theorem trajectory_pairing (n : ℕ) (d : ℝ → C n) (z : ℝ → X n) (Q : Lorenz.Angle I M) (u : Cylinder I M)
    (eqn : Extended.gauged g Q u = trajectoryField g h n d z) (t : ℝ) :
    pairing g a (frameExterior g.frame (h+connectionForm g (d t).val)) = curlPair g u t := by
  unfold pairing curlPair
  apply integral_congr_ae (.of_forall fun p => ?_)
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (g.frame.components a p k * ·)
  rw [frame_magnetic_curl g.frame (frameExterior_derivative g.frame (h+connectionForm g (d t).val))]
  have b : g.frame.components (h+connectionForm g (d t).val) =
      fun y => (Extended.gauged g Q u (t,y)).1 := by
    rw [eqn]
    funext y i
    change g.frame.components h y i + g.frame.components (connectionForm g (d t).val) y i = _
    rw [connection_components]
    rfl
  rw [b]
  exact Q.curl_translate g.frame u.smoothB t p k

/-- An action with the corrected Coulomb dissipation cannot gain more on the
unit interval than the actual magnetic gain of its temporal representative. -/
theorem temporal_gain_bound (n : ℕ) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (d v : ℝ → C n) (z : ℝ → X n) (cv : Continuous v) (cz : Continuous z)
    (scalar_eq : ∀ t, z t = scalar (trialPhaseOperator g n (d t)) (v t))
    (dx : ∀ t, HasDerivAt d (-tangent (trialPhaseOperator g n (d t)) (v t)) t)
    (Q : Lorenz.Angle I M) (u : Cylinder I M) (eqn : Extended.gauged g Q u = trajectoryField g h n d z)
    (A : ℝ → ℝ) (der : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt A
      (deriv ρ t / 2 * pairing g a (frameExterior g.frame (h+connectionForm g (d t).val)) -
        (‖v t‖^2 + ‖z t‖^2)) t) :
    A 1 ≤ A 0 + u.gain g ρ := by
  let work := fun t => deriv ρ t / 2 * curlPair g u t
  let loss := fun t => ‖v t‖^2 + ‖z t‖^2
  have cw : Continuous work := ((hρ.continuous_deriv (by simp)).div_const 2).mul
    (SlabApproximation.density_cont g (curlPair_cont g u))
  have cl : Continuous loss := (cv.norm.pow _).add (cz.norm.pow _)
  have cm : Continuous (magneticEnergy g u) := SlabApproximation.density_cont g (magnetic_cont u)
  have der' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt A (work t-loss t) t := by
    have da := der t ht
    rwa [trajectory_pairing g h n d z Q u eqn] at da
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (f := A) (f' := fun t => work t-loss t)
    (fun t ht => der' t (uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ ht)) ((cw.sub cl).intervalIntegrable ..)
  have mono := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) zero_le_one
    ((cw.sub cl).intervalIntegrable ..) ((cw.sub cm).intervalIntegrable ..)
    (fun t _ => sub_le_sub_left (magnetic_dissipation g h n d z (v t) t (scalar_eq t) (dx t) Q u eqn) (work t))
  rw [gain_integral]
  change A 1 ≤ A 0 + ∫ t in (0:ℝ)..1, work t - magneticEnergy g u t
  have bound : A 1 - A 0 ≤ ∫ t in (0:ℝ)..1, work t - magneticEnergy g u t := hfund.symm.trans_le mono
  exact (sub_le_iff_le_add'.mp bound)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
