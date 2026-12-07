import Submission.Lib.FramedRampEstimate.CylinderMaximum
import Submission.Lib.MonopoleActionArcs.Coupling
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy

namespace Submission.Obl.Weinstein__unitCouplingGradingWindowBound

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedExterior Submission.Lib.FramedRampEstimate
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open Submission.Lib.MonopoleActionArcs (dirac_const_smul)
open Submission.Obl.Weinstein__framedPrimitivePairing (spinor_length_identities)
open Set
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- A stationary monopole, with its spinor in the physical normalization, is a
constant solution on the cylinder. The cylinder maximum estimate therefore
bounds its spinor square uniformly over all monopoles. -/
theorem stationary_spinor_mass (h : OneForm I (M := M)) :
    ∃ C ≥ (0 : ℝ), ∀ {r : ℝ} {u : Configuration I M}, 0 ≤ r → Solves g h r u →
      ∀ x, (2 * r) * realPair (u.spinor x) (u.spinor x) ≤ 2 * r + C := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let dh := frameExteriorDerivative g.frame h
  have hh : IsExteriorDerivative I h dh := isExteriorDerivative_frame g.frame h
  obtain ⟨C, hC, hbound⟩ := entire_trajectory_spinor_bound g h
  refine ⟨C, hC, ?_⟩
  intro r u hr hu
  let Φ := Real.sqrt (2 * r) • u.spinor
  have hΦ : ContMDiff I 𝓘(ℝ, Spinor) ∞ Φ :=
    ((Real.sqrt (2 * r) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu.1)
  let v : Configuration I M := {u with spinor := Φ}
  let V : ContinuationTrajectory g dh (fun _ => r) :=
    { field := fun _ => v
      velocity := fun _ _ => 0
      continuous := hΦ.continuous.comp continuous_snd
      smooth := fun _ => hΦ
      curvature := fun _ => hu.2.1
      time_derivative := fun t x => hasDerivAt_const t (Φ x)
      mixed_derivative := fun t x j => by
        change HasDerivAt (fun _ : ℝ => g.frame.deriv j Φ x)
          (g.frame.deriv j (fun _ => (0 : Spinor)) x) t
        rw [show g.frame.deriv j (fun _ => (0 : Spinor)) x = 0 by
          simp only [Frame.deriv, mfderiv_const]
          rfl]
        exact hasDerivAt_const ..
      spinor_eq := fun _ x => by
        change 0 = -(g.frame.dirac (g.frame.components u.potential) Φ x)
        rw [show Φ = Real.sqrt (2 * r) • u.spinor from rfl, dirac_const_smul _ _ hu.1,
          hu.2.2.1, smul_zero, neg_zero]
      connection_eq := fun t x j => by
        change HasDerivAt (fun _ : ℝ => g.frame.components u.potential x j)
          (-magneticResidual g dh r u Φ x j) t
        rw [show magneticResidual g dh r u Φ x j = 0 from magneticResidual_eq_zero g hh hr hu x j,
          neg_zero]
        exact hasDerivAt_const .. }
  have hlen : Continuous (fun x => spinPair (Φ x) (Φ x)) :=
    (spinPair.continuous.comp hΦ.continuous).clm_apply hΦ.continuous
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hlen.continuousOn
  have hM := hbound hh V r (fun _ => (abs_of_nonneg hr).le) ⟨B, fun _ x => by
    change realPair (Φ x) (Φ x) ≤ B
    rw [← spinPair_value]
    exact (le_abs_self _).trans (hB x (mem_univ x))⟩ (0 : ℝ)
  intro x
  simpa only [V, v, Φ, Pi.smul_apply, realPair_smul_self, Real.sq_sqrt (by positivity : 0 ≤ 2*r)]
    using hM x

/-- At coupling one a bound on the total square controls both contact projections
with a single constant in the frozen pointwise estimate. -/
theorem unit_pointwise (h : OneForm I (M := M)) :
    ∃ L ≥ (1 : ℝ), ∀ u : Configuration I M, Solves g h 1 u → Pointwise g L 1 u := by
  obtain ⟨C, hC, hmass⟩ := stationary_spinor_mass g h
  refine ⟨2 + C, by linarith, ?_⟩
  intro u hu x
  have hz := hmass zero_le_one hu x
  rw [← (spinor_length_identities g u x).1] at hz
  simp only [div_one, one_pow]
  constructor
  · nlinarith [sq_nonneg (alpha g u x - 1), sq_nonneg (beta g u x)]
  · have hpos : 0 ≤ (2 + C) * max 0 (1 - alpha g u x ^ 2) :=
      mul_nonneg (by linarith) (le_max_left ..)
    nlinarith [sq_nonneg (alpha g u x)]

end Submission.Obl.Weinstein__unitCouplingGradingWindowBound
