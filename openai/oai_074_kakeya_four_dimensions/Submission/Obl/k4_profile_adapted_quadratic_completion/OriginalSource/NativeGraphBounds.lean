import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CenterHiddenBounds

/-! The original low-curvature packet supplies both native graph derivative bounds. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial Metric
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Obl.k4_stable_native_signal_oscillation
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

noncomputable section

/-- The actual nearby simple root keeps the native packet's hidden derivative floor
and ceiling. This uses only the original whole-line bounds and low curvature. -/
theorem native_root_hidden_bounds (Q : Poly) (hQ : Q.totalDegree ≤ 2) (x : Fin 4 → ℝ)
    {B κ δ : ℝ} (hB : 0 < B) (hκ : 1 ≤ κ) (hδ : 0 < δ)
    (hval : |eval x Q| ≤ κ * δ)
    (hfirst : B / κ ≤ |eval x (pderiv 3 Q)|)
    (hceil : |eval x (pderiv 3 Q)| ≤ κ * B)
    (hsmall : |curvature Q 3| ≤ B ^ 2 / (8 * κ ^ 3 * δ)) :
    B / (2 * κ) ≤ |eval (nativeRootPoint Q x) (pderiv 3 Q)| ∧
      |eval (nativeRootPoint Q x) (pderiv 3 Q)| ≤ 2 * κ * B := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hnear := (native_root_correction Q hQ x hB hκ0 hδ hval hfirst hsmall).2.2
  have hnear' : B * |nativeRootPoint Q x 3 - x 3| ≤ 2 * κ ^ 2 * δ := by
    simpa only [← mul_sub, abs_mul, abs_of_pos hB, abs_sub_comm] using hnear
  have hsecond : |eval x (pderiv 3 (pderiv 3 Q))| ≤ κ * B ^ 2 / (8 * κ ^ 4 * δ) := by
    rw [second_pderiv_eq_curvature Q hQ, eval_C]
    convert hsmall using 1 <;> field_simp
  have hgap : 2 * κ ^ 2 * (2 * κ ^ 2 * δ) ≤ 8 * κ ^ 4 * δ := by
    nlinarith [mul_nonneg (pow_nonneg hκ0.le 4) hδ.le]
  have hh := hidden_partial_bounds_of_near Q hQ x (nativeRootPoint Q x 3)
    hB hκ (by positivity : 0 < 8 * κ ^ 4 * δ) hfirst hceil hsecond hnear' hgap
  have hpt : Function.update x 3 (nativeRootPoint Q x 3) = nativeRootPoint Q x := by
    simp [nativeRootPoint]
  simpa only [hpt] using hh

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
/-- The EXACT low-curvature native sheet at an original counted point supplies the
dimensionless derivative bounds required by the actual core-sheet slab estimate. -/
theorem actual_native_core_hidden_bounds (b : Fin p.C) (hB : 0 < B (p.world b))
    (c : Base) {r σ : ℝ} (hr : 0 < r) (z : Incidence) (hz : z ∈ p.counted b)
    (hsign : nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2) = σ)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b)))) :
    let x := quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z
    let Q := unitNativeTest p b (B (p.world b)) (p.test b)
    let y := Fin.snoc (fun j => (c + (4 * r) • x) j) (realCoreSheet Q c r σ x)
    1 / (2 * p.κ) ≤ |eval y (pderiv (3 : Fin 4) Q)| ∧
      |eval y (pderiv (3 : Fin 4) Q)| ≤ 2 * p.κ := by
  let hκ := zero_lt_one.trans_le hp.one_le_slack
  let x := quarterNativePoint p b (hp.chart b).1 hκ c r z
  let Q := unitNativeTest p b (B (p.world b)) (p.test b)
  have hunit : c + (4 * r) • x = unitBasePoint p b (hp.chart b).1 hκ z :=
    nativeCoreCoordinates_inverse c hr.ne' _
  have hsheet := actual_low_curvature_root_sheet hp b hB z hz hsmall
  rw [hsign] at hsheet
  have hψ : realCoreSheet Q c r σ x = nativeRootPoint (p.test b) (point z.1 z.2) 3 := by
    unfold realCoreSheet
    rw [hunit]
    exact congrArg Complex.re hsheet
  have hder : eval (Fin.snoc (fun j => (c + (4 * r) • x) j) (realCoreSheet Q c r σ x))
      (pderiv (3 : Fin 4) Q) =
        (B (p.world b))⁻¹ * eval (nativeRootPoint (p.test b) (point z.1 z.2))
          (pderiv 3 (p.test b)) := by
    rw [hψ, hunit, pderiv_unitNativeTest]
    change eval (Fin.snoc (originalUnitBaseEncoding p b (hp.chart b).1 hκ (basePoint z))
      (nativeRootPoint (p.test b) (point z.1 z.2) 3))
      (unitNativeTest p b (B (p.world b)) (pderiv 3 (p.test b))) = _
    rw [eval_unitNativeTest_at_original]
    congr 1
  have hs := hp.counted_support b z hz
  have hwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have hδ : 0 < delta Nk (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hb := native_root_hidden_bounds (p.test b) (hp.chart b).2.2.2.2.1 (point z.1 z.2)
    hB hp.one_le_slack hδ hwhole.2.1 hs.2.2.2 hwhole.2.2.1 hsmall
  dsimp only
  change 1 / (2 * p.κ) ≤ |eval _ (pderiv 3 Q)| ∧ |eval _ (pderiv 3 Q)| ≤ 2 * p.κ
  rw [hder, abs_mul, abs_inv, abs_of_pos hB]
  constructor
  · calc 1 / (2 * p.κ) = (B (p.world b))⁻¹ * (B (p.world b) / (2 * p.κ)) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hb.1 (inv_nonneg.mpr hB.le)
  · calc _ ≤ (B (p.world b))⁻¹ * (2 * p.κ * B (p.world b)) :=
           mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.mpr hB.le)
         _ = 2 * p.κ := by field_simp

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
