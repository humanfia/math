import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordChart
import Submission.Lib.CliffordProfile
import Submission.Obl.Clifford__coneMoment.Gaussian
import Submission.Obl.Clifford__coneMoment.Transfer
import Submission.Obl.Clifford__coneTangentField
import Submission.Obl.Clifford__coneTangentInverse
import Submission.Obl.Clifford__immersionDensityDeriv
import Submission.Obl.Clifford__tangentDivergencePullback

/-! # Second moment on the link of a parametrized minimal cone -/

set_option autoImplicit false
open MeasureTheory CliffordGaussianReturn Submission.Lib.CliffordProfile
  Submission.Lib.CliffordReturn Submission.Lib.CliffordLift
  Submission.Obl.Clifford__areaFormulas
open scoped ENNReal

namespace Submission.Obl.Clifford__coneMoment
open Submission.Clifford

variable {k : ℕ}

/-- Fraction of the squared radius in the first five target coordinates. -/
noncomputable def angularFraction (y : Target k) : ℝ :=
  dot (partX y.ofLp) (partX y.ofLp) / dot y.ofLp y.ofLp

theorem angularFraction_continuousAt {y : Target k} (hy : y ≠ 0) :
    ContinuousAt angularFraction y := by
  have hn : Continuous (fun u : Target k => dot (partX u.ofLp) (partX u.ofLp)) := by
    simp only [dot_def, partX]
    fun_prop
  have hd : Continuous (fun u : Target k => dot u.ofLp u.ofLp) := by
    simp only [dot_def]
    fun_prop
  have hne : y.ofLp ≠ 0 := (map_ne_zero_iff (forgetT k) (forgetT k).injective).mpr hy
  exact hn.continuousAt.div hd.continuousAt ((dot_eq_zero _).not.mpr hne)

/-- Integrate the projected trace inequality after pulling the tangent field
back through a radius-preserving parametrization. -/
theorem source_comparison {B : W k → ℝ} {F : Rn (k + 4) → Target k} (hB : cone k B)
    (hn : ∀ u, ‖F u‖ = ‖u‖)
    (hF : ∀ u, u ≠ 0 → ContDiffAt ℝ 2 F u ∧ Function.Injective (fderiv ℝ F u) ∧
      F u ≠ 0 ∧ B (F u).ofLp = 0) :
    (∫⁻ x, ENNReal.ofReal ((fderiv ℝ F (WithLp.toLp 2 x)).toLinearMap.normDet *
      angularFraction (F (WithLp.toLp 2 x))) ∂standard (k + 4)) ≤
      ENNReal.ofReal (5 / ((k : ℝ) + 4)) *
        ∫⁻ x, ENNReal.ofReal (fderiv ℝ F (WithLp.toLp 2 x)).toLinearMap.normDet
          ∂standard (k + 4) := by
  let D := fun u => (fderiv ℝ F u).toLinearMap.normDet
  obtain ⟨Y, hY⟩ := coneTangentField k B hB
  obtain ⟨R, hR⟩ := coneTangentInverse k B F hB hF
  have hD (u) (hu : u ≠ 0) := immersionDensityDeriv k F u (R u)
    (hF u hu).1 (hF u hu).2.1 (hR u hu).2.2.1
  have hfield (u) (hu : u ≠ 0) := hY (F u) (hF u hu).2.2.1 (hF u hu).2.2.2
  -- The left inverse from the normal equations gives exactly the
  -- projection used in the curvature calculation.
  have hproj (u) (hu : u ≠ 0) := (hfield u hu).2.2 _ rfl
    ((fderiv ℝ F u).comp (R u)) ((hR u hu).2.2.2 _ rfl)
  obtain ⟨Z, hZ⟩ := tangentDivergencePullback k F R D Y hn fun u hu =>
    ⟨(hF u hu).1, (hR u hu).1, (hR u hu).2.1, (hD u hu).1, (hD u hu).2,
      (hfield u hu).1, (hfield u hu).2.1, (hproj u hu).1⟩
  refine radialGaussianComparison (k + 4) Z (fun u => D u * angularFraction (F u)) D
    ((k : ℝ) + 4) 5 (by omega) (by positivity) (by norm_num) ?_
  intro u hu
  obtain ⟨hz, hr, hdiv⟩ := hZ u hu
  have hd : 0 ≤ D u := (fderiv ℝ F u).toLinearMap.normDet_nonneg
  have hc : ContinuousAt D u := (hD u hu).1.continuousAt
  have hb := (angularFraction_continuousAt (hF u hu).2.2.1).comp (hF u hu).1.continuousAt
  refine ⟨hz, hr, hc.mul hb, hc, mul_nonneg hd (div_nonneg (dot_nonneg _) (dot_nonneg _)), hd, ?_⟩
  rw [hdiv]
  refine (mul_le_mul_of_nonneg_left (hproj u hu).2 hd).trans_eq ?_
  unfold angularFraction
  ring

end Submission.Obl.Clifford__coneMoment

open Submission.Obl.Clifford__coneMoment

theorem Submission.Clifford.coneMoment : ∀ (k : ℕ) (H : Submission.Lib.CliffordProfile.Profile) (J : Submission.Lib.CliffordProfile.Param), 2 ≤ k → Submission.Lib.CliffordProfile.Parametrizes H J → CliffordGaussianReturn.cone k (Submission.Lib.CliffordProfile.coneFn k H) → Submission.Lib.CliffordChart.MomentBound k J := by
  intro k H J hk hj hB
  apply moment_of_source hk hj
  refine source_comparison hB (coneMap_norm hk hj) ?_
  intro u hu
  have hi := immersion_smooth hk hj ((map_ne_zero_iff (forget _) (forget _).injective).mpr hu)
  have hs : ContDiffAt ℝ 2 (coneMap k J) u :=
    (forgetT k).symm.contDiff.contDiffAt.comp u
      ((hi.of_le (by simp)).comp u (forget _).contDiff.contDiffAt)
  have hn : coneMap k J u ≠ 0 :=
    norm_ne_zero_iff.mp ((coneMap_norm hk hj u).trans_ne (norm_ne_zero_iff.mpr hu))
  refine ⟨hs, coneMap_rank hk hj hu, hn, ?_⟩
  change coneMap k J u ∈ {y | coneFn k H y.ofLp = 0}
  rw [← coneMap_image hk hj]
  exact Set.mem_range_self _
