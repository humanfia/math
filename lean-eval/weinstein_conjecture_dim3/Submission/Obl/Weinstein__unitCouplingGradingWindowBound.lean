import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__spinorCouplingGradingDifference
import Submission.Obl.Weinstein__unitCouplingGradingWindowBound.Spinor
import Submission.Obl.Weinstein__unitCouplingGradingWindowBound.Abelian

/-!
# The grading and the endpoint spectral window at unit coupling
-/

open Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__unitCouplingGradingWindowBound
open Submission.Obl.Weinstein__spinorCouplingGradingDifference
open Submission.Obl.Weinstein__chargeBoundInFixedGrading (exists_zero_spinor_grading)
open Set

theorem Submission.Weinstein.unitCouplingGradingWindowBound : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∃ A : ℕ, ∀ u : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.FramedMonopole.Solves g 0 1 u → ∀ j : ℤ, Submission.Lib.FramedMonopole.HasGrading g 1 u j → |j| + (Submission.Lib.FramedMonopole.windowRank g 1 u 1 1 : ℤ) ≤ (A : ℤ) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g ha
  let := background_data g
  obtain ⟨L, hL, hpoint⟩ := unit_pointwise g 0
  obtain ⟨J, hJ, hmag⟩ := Estimates.HessianGradient.magnetic_bound g 0 L hL
  obtain ⟨D, hab⟩ := abelian_grading_bound g (2 * J) (by linarith)
  obtain ⟨S, _, hdiff⟩ := Submission.Weinstein.spinorCouplingGradingDifference E H I M a c g 0 L hL
  obtain ⟨C, _, hband⟩ := Estimates.BandCounting.low_band_dimension g 0 L 1 hL
  obtain ⟨A, hA⟩ := exists_nat_ge (D + S + C)
  refine ⟨A, ?_⟩
  intro u hu j hj
  have hp := hpoint u hu
  obtain ⟨k, hk⟩ := exists_zero_spinor_grading g 1 u.potential u.curvature
  have hk_le := hab u.potential u.curvature k hu.2.1 (by simpa using hmag 1 u le_rfl hu hp) hk
  have hdist : |(j : ℝ) - k| ≤ S := by
    rw [abs_sub_comm]
    simpa only [Real.one_rpow, mul_one] using hdiff 1 u j k le_rfl hu hp hj hk
  have hgrade : |(j : ℝ)| ≤ D + S := calc
    _ = |((j : ℝ) - k) + k| := by rw [sub_add_cancel]
    _ ≤ |(j : ℝ) - k| + |(k : ℝ)| := abs_add_le ..
    _ ≤ D + S := by linarith
  have hwindow : (windowRank g 1 u 1 1 : ℝ) ≤ C := by
    have h := hband 1 u 1 le_rfl (right_mem_Icc.mpr zero_le_one) hu hp (Ico 0 1)
      (fun e he => by simpa only [Real.sqrt_one, one_mul, abs_of_nonneg he.1] using he.2.le)
    simpa only [Real.sqrt_one, mul_one] using! h.2
  exact_mod_cast (add_le_add hgrade hwindow).trans hA
