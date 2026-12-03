import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CenterSheets
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HiddenCoreFloor

/-! The original atlas hidden floor survives replacement by the actual affine center. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial Metric
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Obl.k4_stable_native_signal_oscillation

noncomputable section

/-- A small change of the hidden coordinate preserves the actual quadratic derivative
floor and ceiling. This estimate concerns values of the derivative, not base gradients. -/
theorem hidden_partial_bounds_of_near (P : Poly) (hP : P.totalDegree ≤ 2)
    (x : Fin 4 → ℝ) (w : ℝ) {B K δ η : ℝ}
    (hB : 0 < B) (hK : 1 ≤ K) (hδ : 0 < δ)
    (hfirst : B / K ≤ |eval x (pderiv (3 : Fin 4) P)|)
    (hceil : |eval x (pderiv (3 : Fin 4) P)| ≤ K * B)
    (hsecond : |eval x (pderiv 3 (pderiv 3 P))| ≤ K * B ^ 2 / δ)
    (hnear : B * |w - x 3| ≤ η) (hgap : 2 * K ^ 2 * η ≤ δ) :
    B / (2 * K) ≤ |eval (Function.update x 3 w) (pderiv 3 P)| ∧
      |eval (Function.update x 3 w) (pderiv 3 P)| ≤ 2 * K * B := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hη : 0 ≤ η := (mul_nonneg hB.le (abs_nonneg _)).trans hnear
  have hstep : |w - x 3| ≤ η / B := (le_div_iff₀ hB).mpr (by linarith only [hnear])
  have ht := Submission.Lib.K4HiddenQuadratic.eval_update_add_pderiv P hP x 3 (w - x 3)
  rw [add_sub_cancel] at ht
  have hcorr : |(w - x 3) * eval x (pderiv 3 (pderiv 3 P))| ≤ B / (2 * K) := by
    rw [abs_mul]
    calc
      _ ≤ (η / B) * (K * B ^ 2 / δ) :=
        mul_le_mul hstep hsecond (abs_nonneg _) (by positivity)
      _ = K * B * η / δ := by field_simp
      _ ≤ B / (2 * K) := by
        rw [div_le_div_iff₀ hδ (by positivity)]
        have hh := mul_le_mul_of_nonneg_left hgap hB.le
        nlinarith only [hh]
  have hhalf : B / (2 * K) ≤ K * B := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hB hK0]
  rw [ht]
  constructor
  · have hsum := abs_add_le
      (eval x (pderiv 3 P) + (w - x 3) * eval x (pderiv 3 (pderiv 3 P)))
      (-((w - x 3) * eval x (pderiv 3 (pderiv 3 P))))
    rw [add_neg_cancel_right, abs_neg] at hsum
    have heq : B / K = 2 * (B / (2 * K)) := by field_simp
    rw [heq] at hfirst
    linarith
  · have hsum := abs_add_le (eval x (pderiv 3 P))
      ((w - x 3) * eval x (pderiv 3 (pderiv 3 P)))
    linarith

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- The unchanged atlas hidden derivative retains its floor and ceiling at the true
high-curvature packet center, on every actual original pair incidence. -/
theorem actual_class_hidden_center_bounds (hNk : 1 ≤ Nk) (hα : 0 ≤ α)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (z : Incidence) (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b)
    {A : ℝ} (hA : 0 < A)
    (hcurv : B (p.world b)^2/(A * delta Nk (p.r (p.lev b))) ≤ |curvature (p.test b) 3|)
    (hgap : 2 * (Nk ^ α)^2 * (p.κ * A * delta Nk (p.r (p.lev b))) ≤
      delta Nk (p.r a.level)) :
    B (p.world b) / (2 * Nk ^ α) ≤
        |eval (Function.update (point z.1 z.2) 3 (hiddenCenter (p.test b) (point z.1 z.2) 3))
          (pderiv 3 (a.rulingResidual v))| ∧
      |eval (Function.update (point z.1 z.2) 3 (hiddenCenter (p.test b) (point z.1 z.2) 3))
          (pderiv 3 (a.rulingResidual v))| ≤ 2 * Nk ^ α * B (p.world b) := by
  rw [pderiv_rulingResidual]
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  have hcnt := hc.2.2.2.2.2.2.2.2.2.2.1 z hzv
  have hasg := (hc.2.2.2.2.2.2.2.2.2.1 z.1 hcnt.2.1).2.2 z.2 hcnt.2.2.1
  have hfirst := hcnt.2.2.2
  have hceil := hasg.2.2.1
  have hsecond := hasg.2.2.2
  rw [hw] at hfirst hceil hsecond
  have hs := hp.counted_support b z hzb
  have hwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have hδ : 0 < delta Nk (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hnear := native_center_distance (p.test b) (point z.1 z.2)
    (zero_lt_one.trans_le hp.one_le_slack).le hB hA hδ hcurv hwhole.2.2.1
  have hnear' : B (p.world b) *
      |hiddenCenter (p.test b) (point z.1 z.2) 3 - point z.1 z.2 3| ≤
        p.κ * A * delta Nk (p.r (p.lev b)) := by
    simpa only [← mul_sub, abs_mul, abs_of_pos hB, abs_sub_comm] using hnear
  exact hidden_partial_bounds_of_near _ hc.2.2.2.2.1 _ _ hB
    (Real.one_le_rpow hNk hα) (Submission.Lib.K4XInterface.gδ_pos _ _)
    hfirst hceil hsecond hnear' hgap

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
