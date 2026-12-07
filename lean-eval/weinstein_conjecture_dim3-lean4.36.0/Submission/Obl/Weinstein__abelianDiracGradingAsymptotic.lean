import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__boundedCurvatureGaussianCount
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.PhysicalModes
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.ModeTrace
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.WindowModes
set_option linter.unusedVariables false

/-! # The abelian grading from the signed Gaussian trace -/

open Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
open Submission.Lib.FramedMonopole MeasureTheory

theorem Submission.Weinstein.abelianDiracGradingAsymptotic : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (U B J : ℝ), 0 ≤ U → 0 ≤ B → 0 ≤ J → ∃ T b C q : ℝ, b ≠ 0 ∧ 0 ≤ C ∧ q < 2 ∧ ∀ (r : ℝ) (P : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (F : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (k : ℤ), T ≤ r → 1 ≤ r → LeanEval.Geometry.WeinsteinConjecture3DProblem.IsExteriorDerivative I P F → Submission.Lib.ContactMonopole.PrimitiveBound I c P (U * r) → (∀ (x : M) (j : Fin 3), |g.frame.magnetic F x j| ≤ B * r) → (∀ (i : Fin c.size) (j : Fin 3) (x : Submission.Lib.MonopoleVortices.BoxSpace), x ∈ Submission.Lib.MonopoleVortices.box → ‖fderiv ℝ (fun y => g.frame.magnetic F (c.chart i y) j) x‖ ≤ J * r * Real.sqrt r) → Submission.Lib.FramedMonopole.HasGrading g r ⟨P, F, 0⟩ k → |Submission.Lib.FramedMonopole.pairing g P F - b * (k : ℝ)| ≤ C * r ^ q := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g U B J hU hB hJ
  obtain ⟨A, hA, hcount⟩ :=
    Submission.Weinstein.boundedCurvatureGaussianCount E H I M a c g B hB
  obtain ⟨T, d, C, hd, hC, hcoefficient⟩ :=
    Submission.Weinstein.abelianInsertedHeatCoefficient E H I M a c g U B J A hU hB hJ hA
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let := Submission.Obl.Weinstein__hessianSpectralWindows.framed_volume_open_pos g
  have hEA := mul_nonneg endpointConstant_nonneg hA
  refine ⟨T, 2 / d, |2 / d| * (C + endpointConstant * A), 19 / 10,
    div_ne_zero (by norm_num) hd, mul_nonneg (abs_nonneg _) (add_nonneg hC hEA), by norm_num, ?_⟩
  intro r P F k hrT hr hdP hP hF hdF hk
  choose m hweak using exists_physical_modes g r (⟨P, F, 0⟩ : Configuration I M) contMDiff_const
  have hmass (s : ℝ) (hs : s ∈ Set.Icc 0 1) := hcount r P F s (m s) hs hr hdP hF
  let W := r ^ (3 / 5 : ℝ)
  have hW : 0 < W := Real.rpow_pos_of_pos (by linarith) _
  have hflow := grading_trace_bound m hweak W (A * r ^ (9 / 5 : ℝ)) (C * r ^ (19 / 10 : ℝ))
    (d * pairing g P F) hW hmass
    (fun s hs w _ => windowRank_eq_count g (m s) (hweak s) hW (hmass s hs).1 w)
    (fun s hs => by
      simpa only [mul_right_comm d s] using
        hcoefficient r P F s (m s) hrT hr hs hdP hP hF hdF (hmass s hs)) k hk
  have hpowers : r ^ (9 / 5 : ℝ) ≤ r ^ (19 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have htotal : |(k : ℝ) - d * pairing g P F / 2| ≤ (C + endpointConstant * A) * r ^ (19 / 10 : ℝ) := by
    calc
      _ ≤ _ := hflow
      _ = C * r ^ (19 / 10 : ℝ) + (endpointConstant * A) * r ^ (9 / 5 : ℝ) := by ring
      _ ≤ C * r ^ (19 / 10 : ℝ) + (endpointConstant * A) * r ^ (19 / 10 : ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hpowers hEA) _
      _ = _ := by ring
  have heq : pairing g P F - 2 / d * (k : ℝ) =
      -(2 / d * ((k : ℝ) - d * pairing g P F / 2)) := by
    field_simp
    ring
  rw [heq, abs_neg, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left htotal (abs_nonneg _)
