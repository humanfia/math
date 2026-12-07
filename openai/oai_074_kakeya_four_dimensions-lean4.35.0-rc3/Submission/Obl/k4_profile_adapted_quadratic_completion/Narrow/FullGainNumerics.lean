import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankFamily

/-! The spare original clock separation pays the full frozen determinant gain. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4XInterface
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence originalPlankFrame)

noncomputable section

theorem full_gain_from_mesh {N κ σ gap err nw D : ℝ}
    (hN : 1 ≤ N) (hκ : 0 ≤ κ) (hκN : κ ≤ N ^ σ) (hD : 0 < D)
    (hmesh : N ^ (4 * gap) ≤ D) (hconstant : 128 ≤ N ^ gap)
    (herror : 2 * σ + err ≤ 2 * gap) :
    (128 * κ ^ 2 / D) * N ^ (-(nw - err)) ≤ N ^ (-(nw + gap)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hk2 : κ ^ 2 ≤ N ^ (2 * σ) := by
    calc _ ≤ (N ^ σ) ^ 2 := pow_le_pow_left₀ hκ hκN _
         _ = _ := by rw [mul_comm 2 σ,Real.rpow_mul hN0.le]; norm_num
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hD).mpr
  calc _ ≤ N ^ gap * N ^ (2 * σ) * N ^ (-(nw - err)) := by gcongr
       _ = N ^ (gap + 2 * σ - nw + err) := by
         rw [← Real.rpow_add hN0,← Real.rpow_add hN0]
         congr 1
         ring
       _ ≤ N ^ (3 * gap - nw) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
       _ = N ^ (-(nw + gap)) * N ^ (4 * gap) := by
         rw [← Real.rpow_add hN0]
         congr 1
         ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hmesh (Real.rpow_nonneg hN0.le _)

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)

include hp ha in
theorem actual_plank_full_gain (hN : 1 ≤ N) {Dc : ℝ} (hDc : 0 < Dc)
    (hmesh : N ^ (4 * Ξ * L) ≤ Dc) (hconstant : 128 ≤ N ^ (Ξ * L))
    (herror : 2 * σ + δ₀ * L ≤ 2 * Ξ * L)
    (v : Fin a.n) (Q : Matrix (Fin 2) (Fin 2) ℝ) (hthin : |Q.det| ≤ 8 / Dc) :
    |((originalPlankFrame p (a.original v)).D * Q).det| * (4 : ℝ) ^ p.T a.level ≤
      N ^ (-(p.nw a.level + Ξ * L)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hv := (ha.2.2.2.2.2.2.2.2.1 v).1
  have hh := original_lifted_plank_det hp hN0 (a.original v) Q hDc hthin
  rw [hv] at hh
  apply hh.trans
  exact full_gain_from_mesh hN (by linarith [hp.one_le_slack]) hp.slack_le hDc
    (by simpa only [mul_assoc] using hmesh) hconstant (by nlinarith only [herror])

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
