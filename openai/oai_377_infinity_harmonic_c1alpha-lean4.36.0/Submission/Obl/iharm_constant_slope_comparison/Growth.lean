import Mathlib

open Filter
open scoped Topology

namespace Submission.Obl.iharm_constant_slope_comparison

variable {E : Type*} [NormedAddCommGroup E]

def HasLogGrowth (v : E × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ),
    ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ C * K * (1 + Real.log K) ^ 2

/-- A convenient consequence of the logarithmic growth estimate, expressed using
integer powers so that optimizer estimates only require polynomial algebra. -/
def HasQuarticGrowth (v : E × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ (x : E) (t : ℝ),
    ‖x‖ ≤ R ^ 4 → |t| ≤ R ^ 4 → |v (x, t)| ≤ C * R ^ 5

lemma log_square_bound {R : ℝ} (hR : 1 ≤ R) :
    (1 + Real.log R) ^ 2 ≤ 9 * R := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hs : 1 ≤ Real.sqrt R := by
    simpa using Real.sqrt_le_sqrt hR
  have hl : Real.log R ≤ 2 * Real.sqrt R := by
    have h := Real.log_le_rpow_div hR0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hR
  nlinarith [Real.sq_sqrt hR0]

lemma log_growth_quartic {D R : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R) :
    (D * R ^ 4) * (1 + Real.log (D * R ^ 4)) ^ 2 ≤
      (144 * D * (1 + Real.log D) ^ 2) * R ^ 5 := by
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hlD := Real.log_nonneg hD
  have hlR := Real.log_nonneg hR
  have heq : Real.log (D * R ^ 4) = Real.log D + 4 * Real.log R := by
    rw [Real.log_mul hD0.ne' (pow_ne_zero 4 hR0.ne'), Real.log_pow]
    norm_num
  have hlog : (1 + Real.log (D * R ^ 4)) ^ 2 ≤
      16 * (1 + Real.log D) ^ 2 * (1 + Real.log R) ^ 2 := by
    rw [heq]
    have hlin : 1 + Real.log D + 4 * Real.log R ≤
        4 * (1 + Real.log D) * (1 + Real.log R) := by
      nlinarith only [hlD, hlR, mul_nonneg hlD hlR]
    calc
      (1 + (Real.log D + 4 * Real.log R)) ^ 2 =
          (1 + Real.log D + 4 * Real.log R) ^ 2 := by ring
      _ ≤ (4 * (1 + Real.log D) * (1 + Real.log R)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin 2
      _ = _ := by ring
  have hb := log_square_bound hR
  calc
    (D * R ^ 4) * (1 + Real.log (D * R ^ 4)) ^ 2 ≤
        (D * R ^ 4) * (16 * (1 + Real.log D) ^ 2 * (1 + Real.log R) ^ 2) := by
      gcongr
    _ ≤ (D * R ^ 4) * (16 * (1 + Real.log D) ^ 2 * (9 * R)) := by
      gcongr
    _ = _ := by ring

lemma quartic_root (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ Real.sqrt (Real.sqrt a) ∧ Real.sqrt (Real.sqrt a) ^ 4 = a := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  calc
    Real.sqrt (Real.sqrt a) ^ 4 = (Real.sqrt (Real.sqrt a) ^ 2) ^ 2 := by ring
    _ = a := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ha]

lemma HasLogGrowth.quartic {v : E × ℝ → ℝ} (hv : HasLogGrowth v) :
    HasQuarticGrowth v := by
  obtain ⟨C, hC, hg⟩ := hv
  let A : ℝ := 144 * 2 * (1 + Real.log 2) ^ 2
  refine ⟨1 + C * A, ?_, ?_⟩
  · have : 0 ≤ C * A := by dsimp [A]; positivity
    linarith
  intro R hR x t hx ht
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hR40 : 0 ≤ R ^ 4 := by positivity
  have hh := hg (2 * R ^ 4) (by linarith) x t (by linarith) (by linarith)
  calc
    |v (x, t)| ≤ C * ((2 * R ^ 4) * (1 + Real.log (2 * R ^ 4)) ^ 2) := by
      simpa only [mul_assoc] using hh
    _ ≤ C * (A * R ^ 5) :=
      mul_le_mul_of_nonneg_left (log_growth_quartic (by norm_num) hR) hC.le
    _ ≤ (1 + C * A) * R ^ 5 := by nlinarith only [show 0 ≤ R ^ 5 by positivity]

lemma HasQuarticGrowth.subquadratic {v : E × ℝ → ℝ} (hv : HasQuarticGrowth v)
    (T ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (x : E) (t : ℝ), R ≤ ‖x‖ → |t| ≤ T →
      |v (x, t)| ≤ ε * ‖x‖ ^ 2 := by
  obtain ⟨C, hC, hg⟩ := hv
  let q₀ : ℝ := max 1 (max T (C / ε))
  have hq₀ : 1 ≤ q₀ := le_max_left _ _
  refine ⟨q₀ ^ 4, by positivity, ?_⟩
  intro x t hx ht
  let q := Real.sqrt (Real.sqrt ‖x‖)
  obtain ⟨hq0, hq4⟩ := quartic_root ‖x‖ (norm_nonneg x)
  change 0 ≤ q at hq0
  change q ^ 4 = ‖x‖ at hq4
  have hq : q₀ ≤ q := by
    by_contra! hh
    have := pow_lt_pow_left₀ hh hq0 (by norm_num : 4 ≠ 0)
    rw [hq4] at this
    linarith
  have hq1 : 1 ≤ q := hq₀.trans hq
  have hT : T ≤ q := (le_max_left T (C / ε)).trans ((le_max_right _ _).trans hq)
  have hCe : C / ε ≤ q :=
    (le_max_right T (C / ε)).trans ((le_max_right _ _).trans hq)
  have hCq : C ≤ ε * q := by
    have := (div_le_iff₀ hε).mp hCe
    nlinarith
  have hqpow : q ≤ q ^ 4 := by
    simpa using (pow_le_pow_right₀ hq1 (by norm_num : 1 ≤ 4))
  have hvt := hg q hq1 x t hq4.ge (ht.trans (hT.trans hqpow))
  calc
    |v (x, t)| ≤ C * q ^ 5 := hvt
    _ ≤ (ε * q) * q ^ 5 := mul_le_mul_of_nonneg_right hCq (by positivity)
    _ = ε * q ^ 6 := by ring
    _ ≤ ε * q ^ 8 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hq1 (by norm_num : 6 ≤ 8)) hε.le
    _ = ε * ‖x‖ ^ 2 := by rw [← hq4]; ring

lemma HasQuarticGrowth.quadratic_tendsto_atBot [ProperSpace E]
    {v : E × ℝ → ℝ} (hv : HasQuarticGrowth v) (x : E) (t r : ℝ) (hr : 0 < r) :
    Tendsto (fun y : E => v (y, t) - ‖y - x‖ ^ 2 / (2 * r))
      (cocompact E) atBot := by
  rw [tendsto_atBot]
  intro a
  obtain ⟨R, hR, hg⟩ := hv.subquadratic |t| (1 / (16 * r)) (by positivity)
  have hn := (tendsto_norm_cocompact_atTop :
    Tendsto (fun y : E => ‖y‖) (cocompact E) atTop).eventually_ge_atTop
      (max R (max (2 * ‖x‖) (max 1 (16 * r * (|a| + 1)))))
  filter_upwards [hn] with y hy
  have hyR : R ≤ ‖y‖ := (le_max_left _ _).trans hy
  have hyx : 2 * ‖x‖ ≤ ‖y‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hy)
  have hy1 : 1 ≤ ‖y‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hy))
  have hya : 16 * r * (|a| + 1) ≤ ‖y‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hy))
  have hnorm : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := norm_le_norm_sub_add y x
  have hcost : ‖y‖ ^ 2 ≤ 4 * ‖y - x‖ ^ 2 := by
    nlinarith [norm_nonneg (y - x)]
  have hval : 16 * r * v (y, t) ≤ ‖y‖ ^ 2 := by
    have hh := (le_abs_self (v (y, t))).trans (hg y t hyR le_rfl)
    have hh' : v (y, t) ≤ ‖y‖ ^ 2 / (16 * r) := by
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hh
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 16 * r)).mp hh'
  have hlarge : 16 * r * (-a) ≤ ‖y‖ ^ 2 := by
    have hneg := neg_le_abs a
    have hh : 16 * r * (-a) ≤ 16 * r * (|a| + 1) := by gcongr; linarith
    nlinarith
  have hh : v (y, t) - a ≤ ‖y - x‖ ^ 2 / (2 * r) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * r)).mpr
    nlinarith
  linarith

lemma HasQuarticGrowth.exists_quadratic_max [ProperSpace E]
    {v : E × ℝ → ℝ} (hv : HasQuarticGrowth v) (hc : Continuous v)
    (x : E) (t r : ℝ) (hr : 0 < r) :
    ∃ y : E, ∀ z : E,
      v (z, t) - ‖z - x‖ ^ 2 / (2 * r) ≤ v (y, t) - ‖y - x‖ ^ 2 / (2 * r) := by
  apply Continuous.exists_forall_ge
  · exact (hc.comp (continuous_id.prodMk continuous_const)).sub
      (((continuous_id.sub continuous_const).norm.pow 2).div_const _)
  · exact hv.quadratic_tendsto_atBot x t r hr

lemma HasQuarticGrowth.neg {v : E × ℝ → ℝ} (hv : HasQuarticGrowth v) :
    HasQuarticGrowth (fun z => -v z) := by
  obtain ⟨C, hC, hg⟩ := hv
  exact ⟨C, hC, fun R hR x t hx ht => by simpa only [abs_neg] using hg R hR x t hx ht⟩

lemma HasQuarticGrowth.exists_quadratic_min [ProperSpace E]
    {v : E × ℝ → ℝ} (hv : HasQuarticGrowth v) (hc : Continuous v)
    (x : E) (t r : ℝ) (hr : 0 < r) :
    ∃ y : E, ∀ z : E,
      v (y, t) + ‖y - x‖ ^ 2 / (2 * r) ≤ v (z, t) + ‖z - x‖ ^ 2 / (2 * r) := by
  obtain ⟨y, hy⟩ := hv.neg.exists_quadratic_max hc.neg x t r hr
  exact ⟨y, fun z => by have := hy z; linarith⟩

end Submission.Obl.iharm_constant_slope_comparison
