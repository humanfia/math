-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Trace/FrozenTrial.lean.
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace.TrialPairing
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.Localization

/-! # Uniform error of the normalized magnetic trial trace -/

noncomputable section

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedHeatColumns
open Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
open Set Real MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- At width r^(3/5), the first spatial moment of the squared Gaussian gives
an error of size r^(7/5) in the magnetic pairing of the normalized trial trace. -/
theorem magnetic_trial_bound (L : Localization g.frame c) (U B : ℝ) (hU : 0 ≤ U) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (s : ℝ),
      1 ≤ r → s ∈ Icc (0:ℝ) 1 → PrimitiveBound I c P (U*r) →
      (∀ x j, |g.frame.magnetic F x j| ≤ B*r) →
      |trialTrace g L ⟨fun x => s • P x,P.contMDiff.const_smul_section⟩
        ⟨fun x => s • F x,F.contMDiff.const_smul_section⟩ P (r^(3/5:ℝ)) -
        (2*π^2)⁻¹*s*pairing g P F| ≤ C*r^(7/5:ℝ) := by
  let l := chartCutoffsOfLocalization L
  obtain ⟨C,hC,htrial⟩ := chartTrialTrace_error g l
  obtain ⟨K,hK,hcomp⟩ := primitive_frame_bound c g.frame
  let D := 3*K*U*B
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  intro r P F s hr hs hP hF
  have hrp := zero_lt_one.trans_le hr
  let Q : OneForm I (M := M) := ⟨fun x => s • P x,P.contMDiff.const_smul_section⟩
  let G : TwoForm I (M := M) := ⟨fun x => s • F x,F.contMDiff.const_smul_section⟩
  have hmag (x : M) (j : Fin 3) : g.frame.magnetic G x j = s*g.frame.magnetic F x j := rfl
  have hpk := hcomp P _ (mul_nonneg hU hrp.le) hP
  have hflux x : |∑ j, g.frame.components P x j * g.frame.magnetic G x j| ≤ D*r^2 := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _j : Fin 3, K*(U*r)*(B*r) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,hmag,abs_mul,abs_of_nonneg hs.1]
        apply mul_le_mul (hpk x j) _ (mul_nonneg hs.1 (abs_nonneg _)) (by positivity)
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hF x j)
      _ = _ := by simp [D]; ring
  have hpair : pairing g P G = s * pairing g P F := by
    simp only [pairing,hmag,mul_left_comm (g.frame.components P _ _) s,← Finset.mul_sum,
      integral_const_mul]
  have h := htrial Q G P (Real.rpow_pos_of_pos hrp (3/5)) (mul_nonneg hD (sq_nonneg r)) hflux
  change |trialTrace g L Q G P (r^(3/5:ℝ)) - (2*π^2)⁻¹ * pairing g P G| ≤ _ at h
  rw [hpair, ← mul_assoc] at h
  apply h.trans
  rw [← Real.rpow_neg hrp.le, ← Real.rpow_natCast r 2]
  calc
    _ = (C*D) * (r ^ (-(3/5):ℝ) * r^(2:ℝ)) := by norm_num; ring
    _ ≤ (C*D)*r^(7/5:ℝ) := by
      rw [← Real.rpow_add hrp, show -(3/5:ℝ) + 2 = 7/5 by norm_num]

end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace
