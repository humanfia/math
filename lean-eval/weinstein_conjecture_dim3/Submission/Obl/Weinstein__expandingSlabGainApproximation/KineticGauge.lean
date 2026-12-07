-- Adapted from this LOT tree, o060/x0158 at 8979324e, KineticGauge.lean.
import Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticField
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TimePrimitive

/-! # Returning a smooth extended trajectory to temporal gauge with its kinetic bound -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FloerContinuationData Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open VariationHilbert HessianGradient ReferenceFlow MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

theorem gauged_kinetic (Q : Lorenz.Angle I M) (u : Cylinder I M) (t : ℝ) :
    ‖path g (smooth_velocity g (Extended.smooth_gauged g Q u)) t‖^2 = ∫ x, u.kinetic (t,x) ∂g.vol := by
  rw [path,CylinderCore.norm_measured_sq]
  apply integral_congr_ae
  filter_upwards with x
  rw [RawRampCompact.norm_sq_rows]
  change (∑ j, (Extended.electric g.frame (Extended.gauged g Q u) (t,x) j)^2) +
    realPair (TimePath.dt (Q.rotate u.Φ) (t,x) + (Complex.I * (Q.z (t,x):ℂ)) • Q.rotate u.Φ (t,x))
      (TimePath.dt (Q.rotate u.Φ) (t,x) + (Complex.I * (Q.z (t,x):ℂ)) • Q.rotate u.Φ (t,x)) + (0:ℝ)^2 = _
  simp only [Extended.electric_gauged,Q.spin_velocity u.smoothΦ,realPair_unit_phase (Q.unit_phase (t,x)),
    zero_pow (by decide : 2 ≠ 0),add_zero]
  rfl

/-- The primitive of the time component recovers a temporal cylinder. The
unitary rotation acts on both the field and its covariant time derivative. -/
theorem temporal_representation {W : ℝ × M → Variation} (hW : TimePath.Smooth I W) :
    ∃ (Q : Lorenz.Angle I M) (u : Cylinder I M), Extended.gauged g Q u = W := by
  let z (p : ℝ × M) := (W p).2.2
  have hz : TimePath.Smooth I z := gaugePart.contDiff.contMDiff.comp hW
  let Q : Lorenz.Angle I M := ⟨TimePrimitive.primitive z,z,TimePrimitive.smooth hz,hz,TimePrimitive.hasDerivAt hz.continuous⟩
  let b (p : ℝ × M) (j : Fin 3) := (W p).1 j - g.frame.deriv j (fun y => Q.θ (p.1,y)) p.2
  let s (p : ℝ × M) := star (Q.phase p) • (W p).2.1
  have hb : TimePath.Smooth I b := contMDiff_pi_module_iff.mpr fun j =>
    ((contMDiff_pi_module_iff.mp (formPart.contDiff.contMDiff.comp hW)) j).sub
      (TimePath.smooth_space_deriv g.frame Q.hθ j)
  have hc : TimePath.Smooth I (fun p => star (Q.phase p)) := Complex.conjCLE.contDiff.contMDiff.comp Q.smooth_phase
  have hs : TimePath.Smooth I s := ((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).contDiff.contMDiff.comp hc).clm_apply
    (spinPart.contDiff.contMDiff.comp hW)
  refine ⟨Q,⟨b,s,hb,hs⟩,funext fun p => Prod.ext (funext fun j => sub_add_cancel _ _) (Prod.ext ?_ rfl)⟩
  change Q.phase p • star (Q.phase p) • (W p).2.1 = (W p).2.1
  rw [smul_smul,Q.unit_phase,one_smul]

/-- An exact extended solution with cap and kinetic bound K gives a member of
the prescribed approximate gain set for every nonnegative tolerance. -/
theorem temporal_gain {W : ℝ × M → Variation} (hW : TimePath.Smooth I W)
    (h : OneForm I (M := M)) (ρ : ℝ → ℝ) {K γ : ℝ} (hγ : 0 ≤ γ)
    (spin : ∀ z, realPair (W z).2.1 (W z).2.1 ≤ K)
    (energy : ∀ T ≥ (0:ℝ), (∫ t in -T..T, ‖path g (smooth_velocity g hW) t‖^2) ≤ K)
    (eqs : ∀ p, Extended.residual g h ρ W p = 0) : Extended.gain g ρ W ∈ approximateGains g h ρ K γ := by
  obtain ⟨Q,u,eq⟩ := temporal_representation g hW
  subst W
  refine (Cylinder.mem_approximateGains_iff g).mpr ⟨u,⟨?_,?_,?_,?_⟩,Extended.gain_gauged g ρ Q u⟩
  · intro z
    exact (Q.rotate_length u.Φ z).ge.trans (spin z)
  · intro T hT
    simpa only [gauged_kinetic] using energy T hT
  · intro t x j
    have e := (Extended.residual_gauged g Q u h ρ t x).1 j
    rw [eqs] at e
    rw [← e]
    exact (abs_zero).le.trans hγ
  · intro t x
    have e := (Extended.residual_gauged g Q u h ρ t x).2.1
    rw [eqs] at e
    rw [← e]
    exact (norm_zero : ‖(0:Spinor)‖ = 0).le.trans hγ

end Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests
