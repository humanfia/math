import Submission.Obl.Weinstein__chargeBoundInFixedGrading.BoundedPotential
import Submission.Obl.Weinstein__chargeBoundInFixedGrading.GaugeTransport
import Submission.Obl.Weinstein__boundedCurvatureGaussianCount
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.PhysicalModes
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.ModeTrace
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.WindowModes
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.SpinHeatRows

namespace Submission.Obl.Weinstein__unitCouplingGradingWindowBound

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHeatTrace
open Submission.Obl.Weinstein__chargeBoundInFixedGrading
open Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_volume_finite)
open Submission.Obl.Weinstein__hessianSpectralWindows (framed_volume_open_pos)
open MeasureTheory Set
open scoped Manifold ContDiff RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) [BorelSpace M] [CompactSpace M]

/-- At width one the absolute insertion is bounded by the multiplication
operator norm times the unsigned Gaussian mass, with the trace normalization. -/
theorem inserted_trace_unit_le [IsFiniteMeasure g.vol]
    {r s : ℝ} {u : Configuration I M} (m : Modes g r u s) (P : OneForm I (M := M))
    (hsum : Summable fun i => gaussianWeight (m.ev i)) :
    |m.insertedTrace P 1| ≤ ((Real.sqrt Real.pi)⁻¹ * ‖spinMultiplication g P‖) *
      ∑' i, gaussianWeight (m.ev i) := by
  have hcoef := inv_nonneg.mpr (Real.sqrt_nonneg Real.pi)
  rw [Modes.insertedTrace, ← Real.norm_eq_abs]
  apply tsum_of_norm_bounded (hsum.hasSum.mul_left _)
  intro i
  have hmode := spinMode_norm g m i
  have hdiag : |potentialElement g P i.val i.val| ≤ ‖spinMultiplication g P‖ := by
    rw [← spinMode_diagonal g m P i]
    exact (abs_real_inner_le_norm ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hmode).trans
        (((spinMultiplication g P).le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hmode)))
  have hweight : Real.exp (-(m.ev i ^ 2)) ≤ gaussianWeight (m.ev i) :=
    Real.exp_le_exp.mpr (by linarith only [sq_nonneg (m.ev i)])
  simp only [Real.norm_eq_abs, div_one, inv_one, one_mul, abs_mul,
    abs_of_nonneg hcoef, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ ((Real.sqrt Real.pi)⁻¹ * gaussianWeight (m.ev i)) * ‖spinMultiplication g P‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hweight hcoef) hdiag (abs_nonneg _)
        (mul_nonneg hcoef (Real.exp_pos _).le)
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [T2Space M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless]

/-- For curvatures in a fixed pointwise ball, choose bounded gauge
representatives. Their Gaussian mass and their potential insertions have
uniform bounds along the entire straight path. -/
theorem abelian_grading_bound (B : ℝ) (hB : 0 ≤ B) :
    ∃ D : ℝ, ∀ (Q : OneForm I (M := M)) (F : TwoForm I (M := M)) (k : ℤ),
      IsExteriorDerivative I Q F → (∀ x j, |g.frame.magnetic F x j| ≤ B) →
      HasGrading g 1 ⟨Q,F,0⟩ k → |(k : ℝ)| ≤ D := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  obtain ⟨U, hU, hgauge⟩ := bounded_potential_of_magnetic c g.frame hB
  obtain ⟨K, hK, hmult⟩ := spinMultiplication_norm g
  obtain ⟨A, hA, hcount⟩ := Weinstein.boundedCurvatureGaussianCount E H I M a c g B hB
  let D := (Real.sqrt Real.pi)⁻¹ * (K * U) * A
  refine ⟨D + endpointConstant * A, ?_⟩
  intro Q F k hQF hF hk
  have hmag : ∀ x j, |g.frame.magnetic F x j| ≤ B * 1 := by simpa using hF
  obtain ⟨P, z, hz, hPF, hP⟩ := hgauge 1 Q F le_rfl hQF hmag
  have hkP := zero_spinor_grading_of_gauge g 1 hz hk
  have hKPU := hmult P U hU (by simpa using hP)
  choose m hm using exists_physical_modes g 1 (⟨P,F,0⟩ : Configuration I M) contMDiff_const
  have hmass (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      Summable (fun i => gaussianWeight ((m s).ev i / 1)) ∧
        (∑' i, gaussianWeight ((m s).ev i / 1)) ≤ A := by
    simpa only [gaussianWeight, Real.one_rpow, div_one, mul_one] using
      hcount 1 P F s (m s) hs le_rfl hPF hmag
  have hins (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |(m s).insertedTrace P 1| ≤ D := by
    obtain ⟨hsum, hmass_le⟩ := hmass s hs
    simp only [div_one] at hsum hmass_le
    apply (inserted_trace_unit_le g (m s) P hsum).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hKPU (by positivity)) hmass_le
      (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
  have h := grading_trace_bound m hm 1 A D 0 zero_lt_one hmass
    (fun s hs w _ => windowRank_eq_count g (m s) (hm s) zero_lt_one (hmass s hs).1 w)
    (fun s hs => by simpa using hins s hs) k hkP
  simpa using h

end Submission.Obl.Weinstein__unitCouplingGradingWindowBound
