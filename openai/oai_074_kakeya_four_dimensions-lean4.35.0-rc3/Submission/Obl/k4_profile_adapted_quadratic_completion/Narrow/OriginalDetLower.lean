import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankIncidences
import Submission.Obl.k4_finite_width_critical_contradiction.Narrowness

/-! Keep the exact squared clock in the OLD density comparison. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence originalPlankFrame originalClockLength originalClockLength_pos)
noncomputable section
set_option autoImplicit false

section Actual
variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)
include hp ha in
/-- The full original path supplies its old parent determinant at exactly
the original squared clock, with only the fixed profile error. -/
theorem original_parent_determinant_lower (hN : 1 ≤ N) (v : Fin a.n) :
    a.clockLength ^ 2 * N ^ (-2 * δ₀ * L) ≤
      |(originalPlankFrame p (a.original v)).D.det| := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hlev := (ha.2.2.2.2.2.2.2.2.1 v).1
  have hnw : |p.nw a.level| ≤ δ₀ * L := by
    simpa only [zero_mul,sub_zero] using (hp.level_bounds a.level ha.1).2.2.2.2.1
  have hn := (hp.narrowness (a.original v)).1
  rw [hlev] at hn
  have hbase : N ^ (-2 * δ₀ * L) ≤
      |(p.frame (a.original v)).det| * (4 : ℝ) ^ p.T a.level :=
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith [le_abs_self (p.nw a.level),hnw])).trans hn
  have hclock : (4 : ℝ) ^ p.T a.level * a.clockLength ^ 2 = 1 := by
    change (4 : ℝ) ^ p.T a.level * (((2 : ℝ) ^ p.T a.level)⁻¹) ^ 2 = 1
    rw [show (4 : ℝ) = 2 * 2 by norm_num,mul_pow]
    field_simp
  have hdet : |(p.frame (a.original v)).det| ≤
      |(originalPlankFrame p (a.original v)).D.det| := by
    change _ ≤ |(((4 * p.κ) • p.frame (a.original v)).det)|
    rw [Matrix.det_smul,abs_mul]
    simp only [Fintype.card_fin]
    have hmul : 1 ≤ |(4 * p.κ) ^ 2| := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hp.one_le_slack]
    exact (le_mul_of_one_le_left (abs_nonneg _) hmul)
  calc _ ≤ (|(p.frame (a.original v)).det| * (4 : ℝ) ^ p.T a.level) * a.clockLength ^ 2 := by
         simpa only [mul_comm] using mul_le_mul_of_nonneg_right hbase (sq_nonneg a.clockLength)
       _ = |(p.frame (a.original v)).det| := by rw [mul_assoc,hclock,mul_one]
       _ ≤ _ := hdet

include hp ha in
/-- A fixed inverse-frame format also gives a fixed polynomial lower
bound, independently of every later source and observation tolerance. -/
theorem original_parent_determinant_format_lower (hN : 0 < N) (v : Fin a.n) :
    (N ^ Mp)⁻¹ ^ 2 ≤ |(originalPlankFrame p (a.original v)).D.det| := by
  have hc := hp.chart (a.original v)
  have hbase := Submission.Obl.k4_finite_width_critical_contradiction.inverse_frame_det_lower hN hc.1 hc.2.2.1
  change _ ≤ |(((4 * p.κ) • p.frame (a.original v)).det)|
  rw [Matrix.det_smul,abs_mul]
  simp only [Fintype.card_fin]
  have hm : 1 ≤ |(4 * p.κ) ^ 2| := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hp.one_le_slack]
  exact hbase.trans (le_mul_of_one_le_left (abs_nonneg _) hm)
end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
