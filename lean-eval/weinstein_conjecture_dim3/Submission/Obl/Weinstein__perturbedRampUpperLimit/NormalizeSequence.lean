import Submission.Obl.Weinstein__perturbedRampUpperLimit.Conclusion
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.RampNormalize

/-! # The static spatial normalization of the original gain witnesses -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FloerContinuationData
open ReferenceFlow MeasureTheory Set
open scoped Manifold ContDiff Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [I.Boundaryless] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

theorem normalize_sequence {ρ : ℝ → ℝ} (hρ : Continuous ρ) {K : ℝ} (hK : 0 ≤ K) :
    Normalization g h ρ K := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  intro v hv
  obtain ⟨C,hC,normalize⟩ := ApproximateRamp.normalized g h hρ hK
  choose P hP using fun n => ApproximateRamp.witnesses g (hv n)
  choose Z hZ _ hb using fun n => normalize (Exhaustion.tolerance_le n) (P n)
  let U (n : ℕ) : Cylinder I M := ⟨(Z n).B,(Z n).Φ,(Z n).smoothB,(Z n).smoothΦ⟩
  refine ⟨U,fun n => ⟨(Z n).spin,(Z n).energy,(Z n).connection,(Z n).dirac⟩,?_,?_⟩
  · intro n
    apply Eq.trans _ ((hZ n).trans (hP n))
    have zero (j : Fin 3) (x : M) : g.frame.deriv j (fun _ => (0:ℝ)) x = 0 := by
      rw [Frame.deriv,mfderiv_const]; rfl
    simp only [TemporalGauge.gain,Pi.zero_apply,zero,sub_zero]
    rfl
  · intro T hT
    let D := C + Real.sqrt ((T+1)*K)
    refine ⟨(2*T)*D^2,fun n => ?_⟩
    let B := PhysicalGain.row g (Z n).smoothB.continuous
    have he (t : ℝ) : Lorenz.mass g (U n).B t = ‖B t‖^2 :=
      (PhysicalGain.norm_row_sq g (Z n).smoothB.continuous t).symm
    simp_rw [he]
    calc
      (∫ t in -T..T, ‖B t‖^2) ≤ ∫ _ : ℝ in -T..T, D^2 := by
        apply intervalIntegral.integral_mono_on (by linarith) ((B.continuous.norm.pow 2).intervalIntegrable _ _)
          intervalIntegrable_const
        intro t ht
        have hat : |t| ≤ T := abs_le.mpr ht
        have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (add_le_add_left hat 1) hK)
        exact pow_le_pow_left₀ (norm_nonneg _) ((hb n t).trans (add_le_add le_rfl hroot)) 2
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

end Submission.Obl.Weinstein__perturbedRampUpperLimit
