import Submission.Port.RealIrreducible
import Submission.Seed.Mandelbar.Basic
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function
open LeanEval.ComplexAnalysis

noncomputable section

namespace Submission.Obl.exterior_parametrization_saturation_bound

/-- The nonnegative logarithmic size, with no singularity at zero. -/
def logSize (w : ℂ) : ℝ := Real.log (max 1 ‖w‖)

lemma logSize_nonneg (w : ℂ) : 0 ≤ logSize w :=
  Real.log_nonneg (le_max_left _ _)

lemma logSize_step (c w : ℂ) :
    |logSize (Tantibar c w) - 2 * logSize w| ≤ Real.log (1 + ‖c‖) := by
  let a : ℝ := max 1 ‖w‖
  let b : ℝ := max 1 ‖Tantibar c w‖
  have ha : 1 ≤ a := le_max_left _ _
  have hb : 1 ≤ b := le_max_left _ _
  have haw : ‖w‖ ≤ a := le_max_right _ _
  have hbw : ‖Tantibar c w‖ ≤ b := le_max_right _ _
  have hc : 0 < 1 + ‖c‖ := by positivity
  have hab : b ≤ (1 + ‖c‖) * a ^ 2 := by
    apply max_le
    · nlinarith [norm_nonneg c, sq_nonneg (a - 1)]
    · have h := Submission.Seed.Mandelbar.norm_tantibar_le c w
      have hs : ‖w‖ ^ 2 ≤ a ^ 2 := sq_le_sq₀ (norm_nonneg w) (by linarith) |>.mpr haw
      nlinarith [mul_nonneg (norm_nonneg c) (show 0 ≤ a ^ 2 - 1 by nlinarith)]
  have hba : a ^ 2 ≤ (1 + ‖c‖) * b := by
    by_cases hw : ‖w‖ ≤ 1
    · have ha1 : a = 1 := max_eq_left hw
      rw [ha1]
      nlinarith [norm_nonneg c]
    · have ha1 : a = ‖w‖ := max_eq_right (le_of_not_ge hw)
      rw [ha1]
      have h := Submission.Seed.Mandelbar.norm_sq_sub_norm_le_norm_tantibar c w
      nlinarith [norm_nonneg c]
  have h₁ := Real.log_le_log (show 0 < b by linarith) hab
  have h₂ := Real.log_le_log (show 0 < a ^ 2 by positivity) hba
  rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (show 0 < a ^ 2 by positivity)),
    Real.log_pow] at h₁
  rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (show 0 < b by linarith)),
    Real.log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  change |Real.log b - 2 * Real.log a| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Quadratically normalized logarithmic sizes of iterates. -/
def escapeApprox (c w : ℂ) (n : ℕ) : ℝ :=
  logSize ((Tantibar c)^[n] w) / (2 : ℝ) ^ n

lemma escapeApprox_step (c w : ℂ) (n : ℕ) :
    dist (escapeApprox c w n) (escapeApprox c w (n + 1)) ≤
      (Real.log (1 + ‖c‖) / 2) / (2 : ℝ) ^ n := by
  have h := logSize_step c ((Tantibar c)^[n] w)
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  rw [Real.dist_eq]
  have heq : escapeApprox c w n - escapeApprox c w (n + 1) =
      -(logSize (Tantibar c ((Tantibar c)^[n] w)) -
        2 * logSize ((Tantibar c)^[n] w)) / (2 * (2 : ℝ) ^ n) := by
    simp only [escapeApprox, iterate_succ_apply', pow_succ]
    field_simp
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (2 : ℝ) ^ n)]
  calc
    _ ≤ Real.log (1 + ‖c‖) / (2 * (2 : ℝ) ^ n) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring

lemma cauchySeq_escapeApprox (c w : ℂ) : CauchySeq (escapeApprox c w) :=
  cauchySeq_of_le_geometric_two (escapeApprox_step c w)

/-- The escape rate of the antiquadratic map, normalized by its degree two. -/
noncomputable def escapeRate (c w : ℂ) : ℝ := limUnder atTop (escapeApprox c w)

lemma tendsto_escapeApprox (c w : ℂ) :
    Tendsto (escapeApprox c w) atTop (𝓝 (escapeRate c w)) :=
  (cauchySeq_escapeApprox c w).tendsto_limUnder

lemma escapeRate_error (c w : ℂ) :
    |logSize w - escapeRate c w| ≤ Real.log (1 + ‖c‖) := by
  have h := dist_le_of_le_geometric_two_of_tendsto₀
    (escapeApprox_step c w) (tendsto_escapeApprox c w)
  simpa [escapeApprox, Real.dist_eq] using h

lemma escapeRate_nonneg (c w : ℂ) : 0 ≤ escapeRate c w := by
  apply ge_of_tendsto (tendsto_escapeApprox c w)
  exact Eventually.of_forall fun n => div_nonneg (logSize_nonneg _) (by positivity)

lemma escapeApprox_error (c w : ℂ) (n : ℕ) :
    dist (escapeApprox c w n) (escapeRate c w) ≤ Real.log (1 + ‖c‖) / (2 : ℝ) ^ n :=
  dist_le_of_le_geometric_two_of_tendsto (escapeApprox_step c w)
    (tendsto_escapeApprox c w) n

lemma tendstoUniformly_escapeApprox (c : ℂ) :
    TendstoUniformly (fun n w => escapeApprox c w n) (escapeRate c) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hz : Tendsto (fun n : ℕ => Real.log (1 + ‖c‖) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn w
  rw [dist_comm]
  exact (escapeApprox_error c w n).trans_lt hn

lemma continuous_escapeRate (c : ℂ) : Continuous (escapeRate c) := by
  apply (tendstoUniformly_escapeApprox c).continuous
  apply Eventually.frequently
  apply Eventually.of_forall
  intro n
  have hiter : Continuous (fun w => (Tantibar c)^[n] w) :=
    (Submission.Seed.Mandelbar.continuous_iterate_tantibar n).comp
      (continuous_const.prodMk continuous_id)
  have hmax : Continuous (fun w => max (1 : ℝ) ‖(Tantibar c)^[n] w‖) :=
    continuous_const.max hiter.norm
  exact (hmax.log (fun w => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).div_const _

lemma escapeRate_step (c w : ℂ) :
    escapeRate c (Tantibar c w) = 2 * escapeRate c w := by
  have h := ((tendsto_escapeApprox c w).comp (tendsto_add_atTop_nat 1)).const_mul 2
  apply tendsto_nhds_unique (tendsto_escapeApprox c (Tantibar c w))
  convert h using 1
  ext n
  simp only [Function.comp_apply, escapeApprox, iterate_succ_apply, pow_succ]
  field_simp

lemma escapeRate_iterate (c w : ℂ) (n : ℕ) :
    escapeRate c ((Tantibar c)^[n] w) = (2 : ℝ) ^ n * escapeRate c w := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', escapeRate_step, ih, pow_succ]; ring

lemma norm_le_exp_escapeRate (c w : ℂ) :
    ‖w‖ ≤ Real.exp (escapeRate c w + Real.log (1 + ‖c‖)) := by
  have h := (abs_le.mp (escapeRate_error c w)).2
  apply (le_max_right 1 ‖w‖).trans
  apply Real.le_exp_of_log_le
  dsimp [logSize] at h
  linarith

lemma escapeRate_le_logSize (c w : ℂ) :
    escapeRate c w ≤ logSize w + Real.log (1 + ‖c‖) := by
  have h := (abs_le.mp (escapeRate_error c w)).1
  linarith

end Submission.Obl.exterior_parametrization_saturation_bound
