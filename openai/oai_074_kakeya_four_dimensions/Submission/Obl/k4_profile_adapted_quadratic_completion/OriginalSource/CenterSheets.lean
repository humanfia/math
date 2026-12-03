import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CoreGraphGeometry
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HighCurvatureResidual

/-!
# The actual affine critical center as a normalized safe sheet

The accepted normalized derivative has hidden partial one. Its discriminant is one
on every complex core, and its unique sheet is the original quadratic's true critical
center. Thus the high-curvature case uses the same graph, jet and window machinery.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial Metric
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Obl.k4_stable_native_signal_oscillation

noncomputable section

/-- The accepted normalized derivative, in the actual original packet coordinates. -/
def nativeCenterTest {W : ℕ} (p : OriginalPath W) (b : Fin p.C) : Poly :=
  criticalCenterTest (unitNativeTest p b 1 (p.test b)) 3 1

theorem nativeCenterTest_degree {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.test b).totalDegree ≤ 2) : (nativeCenterTest p b).totalDegree ≤ 1 :=
  criticalCenterTest_totalDegree _ ((unitNativeTest_degree _ _ _ _).trans hQ) _ _

theorem pderiv_nativeCenterTest {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.test b).totalDegree ≤ 2) (hc : curvature (p.test b) 3 ≠ 0) :
    pderiv (3 : Fin 4) (nativeCenterTest p b) = 1 := by
  have hc' : curvature (unitNativeTest p b 1 (p.test b)) 3 ≠ 0 := by
    simpa only [curvature_unitNativeTest p b 1 (p.test b) hQ, inv_one, one_mul] using hc
  simpa only [nativeCenterTest, map_one] using
    criticalCenterTest_pderiv _ ((unitNativeTest_degree _ _ _ _).trans hQ) 3 1 hc'

/-- A normalized affine graph has no hidden curvature. -/
theorem curvature_eq_zero_of_hidden_partial_one (Q : Poly)
    (hder : pderiv (3 : Fin 4) Q = 1) : curvature Q 3 = 0 := by
  simp [curvature, hder]

/-- The actual center equation is safe on EVERY complex core, with discriminant one. -/
theorem nativeCenterTest_discPosOn {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.test b).totalDegree ≤ 2) (hc : curvature (p.test b) 3 ≠ 0)
    (c : Base) (r : ℝ) : DiscPosOn (nativeCenterTest p b) c r := by
  intro z hz
  rw [eval_complex_disc _ ((nativeCenterTest_degree p b hQ).trans (by norm_num)),
    pderiv_nativeCenterTest p b hQ hc,
    curvature_eq_zero_of_hidden_partial_one _ (pderiv_nativeCenterTest p b hQ hc)]
  norm_num

/-- A normalized affine equation has its unique sheet at every exact real root. -/
theorem simpleSheet_eq_of_hidden_partial_one (Q : Poly) (hQ : Q.totalDegree ≤ 2)
    (hder : pderiv (3 : Fin 4) Q = 1) (σ : ℝ) (x : Base) (w : ℝ)
    (hroot : eval (Fin.snoc (fun i => x i) w) Q = 0) :
    simpleSheet Q σ (emb x) = (w : ℂ) := by
  have hc := curvature_eq_zero_of_hidden_partial_one Q hder
  have hvalue := eval_real_hidden_quadratic Q hQ (fun i => x i) w
  rw [hroot, hder, map_one, hc] at hvalue
  have heq : -eval (Fin.snoc (fun i => x i) 0) Q = w := by
    nlinarith only [hvalue]
  unfold simpleSheet
  rw [show halfCurvature Q = 0 by simp only [halfCurvature, hc, zero_div], ite_eq_left rfl,
    hiddenConstant_ofReal, hiddenLinear_ofReal, hder, map_one]
  simp only [Complex.ofReal_one, div_one, ← Complex.ofReal_neg, heq]

/-- The center sheet is exactly the old quadratic's true affine critical center,
with no root-sign or discriminant selection hypothesis. -/
theorem native_center_eq_simpleSheet {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (hQ : (p.test b).totalDegree ≤ 2) (hc : curvature (p.test b) 3 ≠ 0)
    (σ : ℝ) (z : Incidence) :
    simpleSheet (nativeCenterTest p b) σ (emb (unitBasePoint p b hframe hκ z)) =
      (hiddenCenter (p.test b) (point z.1 z.2) 3 : ℂ) := by
  apply simpleSheet_eq_of_hidden_partial_one _
    ((nativeCenterTest_degree p b hQ).trans (by norm_num))
    (pderiv_nativeCenterTest p b hQ hc)
  change eval (Fin.snoc (originalUnitBaseEncoding p b hframe hκ (basePoint z))
    (hiddenCenter (p.test b) (point z.1 z.2) 3)) (nativeCenterTest p b) = 0
  rw [nativeCenterTest, criticalCenterTest, map_mul, eval_C, pderiv_unitNativeTest,
    eval_unitNativeTest_at_original,
    hiddenCenter_critical (p.test b) hQ (point z.1 z.2) 3 hc, mul_zero, mul_zero]

/-- Every original reference point has the SAME exact center value in any quarter core. -/
theorem realCoreSheet_nativeCenterTest_at_original {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (hQ : (p.test b).totalDegree ≤ 2) (hc : curvature (p.test b) 3 ≠ 0)
    (c : Base) {r : ℝ} (hr : 0 < r) (σ : ℝ) (z : Incidence) :
    realCoreSheet (nativeCenterTest p b) c r σ
      (quarterNativePoint p b hframe hκ c r z) =
        hiddenCenter (p.test b) (point z.1 z.2) 3 := by
  unfold realCoreSheet
  rw [show c + (4 * r) • quarterNativePoint p b hframe hκ c r z =
    unitBasePoint p b hframe hκ z from nativeCoreCoordinates_inverse c hr.ne' _]
  exact congrArg Complex.re (native_center_eq_simpleSheet p b hframe hκ hQ hc σ z)

/-- The actual center-core signal agrees with evaluation at the original critical center. -/
theorem center_core_signal_at_original {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (hQ : (p.test b).totalDegree ≤ 2) (hc : curvature (p.test b) 3 ≠ 0)
    (c : Base) {r : ℝ} (hr : 0 < r) (σ : ℝ) (P : Poly) (z : Incidence) :
    coreSheetSignal (nativeCenterTest p b) (unitNativeTest p b 1 P) c r σ
      (quarterNativePoint p b hframe hκ c r z) =
        eval (Function.update (point z.1 z.2) 3
          (hiddenCenter (p.test b) (point z.1 z.2) 3)) P := by
  rw [coreSheetSignal, realCoreSheet_nativeCenterTest_at_original p b hframe hκ hQ hc c hr]
  rw [show c + (4 * r) • quarterNativePoint p b hframe hκ c r z =
    unitBasePoint p b hframe hκ z from nativeCoreCoordinates_inverse c hr.ne' _]
  change eval (Fin.snoc (originalUnitBaseEncoding p b hframe hκ (basePoint z))
    (hiddenCenter (p.test b) (point z.1 z.2) 3)) (unitNativeTest p b 1 P) = _
  rw [eval_unitNativeTest_at_original, inv_one, one_mul]

/-- The same actual signal is the inherited base quadratic, with the original clocks. -/
theorem center_core_signal_eq_centeredResidual {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (hQ : (p.test b).totalDegree ≤ 2) (hc : curvature (p.test b) 3 ≠ 0)
    (c : Base) {r : ℝ} (hr : 0 < r) (σ : ℝ) (P : Poly) (z : Incidence) :
    coreSheetSignal (nativeCenterTest p b) (unitNativeTest p b 1 P) c r σ
      (quarterNativePoint p b hframe hκ c r z) =
        eval (point z.1 z.2 ∘ Fin.castSucc) (centeredResidual (p.test b) P) := by
  rw [center_core_signal_at_original p b hframe hκ hQ hc c hr,
    eval_centeredResidual _ _ hQ hc]

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
/-- Every original counted reference point is at native thickness from the SAME affine
center sheet. Neither class membership nor a selected root sign is needed. -/
theorem original_reference_near_high_curvature_core (b : Fin p.C) (hB : 0 < B (p.world b))
    {A : ℝ} (hA : 0 < A)
    (hcurv : B (p.world b)^2 / (A * delta Nk (p.r (p.lev b))) ≤ |curvature (p.test b) 3|)
    (c : Base) {r : ℝ} (hr : 0 < r) (σ : ℝ)
    (z : Incidence) (hz : z ∈ p.counted b) :
    |B (p.world b) * point z.1 z.2 3 - B (p.world b) *
      realCoreSheet (nativeCenterTest p b) c r σ
        (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z)| ≤
          p.κ * A * delta Nk (p.r (p.lev b)) := by
  have hδ : 0 < delta Nk (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hc : curvature (p.test b) 3 ≠ 0 := abs_pos.mp
    ((div_pos (sq_pos_of_pos hB) (mul_pos hA hδ)).trans_le hcurv)
  have hs := hp.counted_support b z hz
  have hwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  rw [realCoreSheet_nativeCenterTest_at_original p b (hp.chart b).1 _
    (hp.chart b).2.2.2.2.1 hc c hr]
  exact native_center_distance (p.test b) (point z.1 z.2)
    (zero_lt_one.trans_le hp.one_le_slack).le hB hA hδ hcurv hwhole.2.2.1

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
