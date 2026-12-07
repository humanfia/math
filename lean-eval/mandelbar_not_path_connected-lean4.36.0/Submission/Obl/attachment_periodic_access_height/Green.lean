import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.Basic

/-!
# The Green function of the family `f_c(w) = conj(w)^2 + c`, with parameters

`green c w = lim 2^{-n} log (max 1 ‖f_c^n w‖)`. The convergence is uniform on
`{‖c‖ ≤ r} × ℂ` (with an explicit geometric rate), so `green` is jointly continuous on
`ℂ × ℂ`. It satisfies `green c (f_c w) = 2 * green c w`, vanishes exactly on the points with
bounded orbit, and differs from `log ‖w‖` by at most `1` outside the escape radius.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- Escape radius of `f_c`. -/
noncomputable def escR (c : ℂ) : ℝ := 2 * ‖c‖ + 2

lemma two_le_escR (c : ℂ) : 2 ≤ escR c := by
  unfold escR
  have := norm_nonneg c
  linarith

lemma escR_pos (c : ℂ) : 0 < escR c := by linarith [two_le_escR c]

lemma norm_param_le_of_escR_le {c w : ℂ} (hw : escR c ≤ ‖w‖) : ‖c‖ ≤ ‖w‖ ^ 2 / 4 := by
  have h2 : 2 ≤ ‖w‖ := (two_le_escR c).trans hw
  have hc : 2 * ‖c‖ + 2 ≤ ‖w‖ := hw
  nlinarith

lemma norm_tantibar_ge_of_escR_le {c w : ℂ} (hw : escR c ≤ ‖w‖) :
    3 / 4 * ‖w‖ ^ 2 ≤ ‖Tantibar c w‖ := by
  have := norm_sq_sub_norm_le_norm_tantibar c w
  have := norm_param_le_of_escR_le hw
  linarith

lemma norm_tantibar_le_of_escR_le {c w : ℂ} (hw : escR c ≤ ‖w‖) :
    ‖Tantibar c w‖ ≤ 5 / 4 * ‖w‖ ^ 2 := by
  have := norm_tantibar_le c w
  have := norm_param_le_of_escR_le hw
  linarith

/-- The exterior of the escape radius is forward invariant. -/
lemma escR_le_tantibar {c w : ℂ} (hw : escR c ≤ ‖w‖) : escR c ≤ ‖Tantibar c w‖ := by
  have h2 : 2 ≤ ‖w‖ := (two_le_escR c).trans hw
  have := norm_tantibar_ge_of_escR_le hw
  nlinarith

lemma escR_le_iterate {c w : ℂ} (hw : escR c ≤ ‖w‖) (n : ℕ) :
    escR c ≤ ‖(Tantibar c)^[n] w‖ := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [iterate_succ_apply']
    exact escR_le_tantibar ih

lemma escR_le_iterate_of_le {c w : ℂ} {m n : ℕ} (hmn : m ≤ n)
    (hw : escR c ≤ ‖(Tantibar c)^[m] w‖) : escR c ≤ ‖(Tantibar c)^[n] w‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, iterate_add_apply]
  exact escR_le_iterate hw k

/-- One step outside the escape radius doubles `log ‖w‖` up to an additive error `1`. -/
lemma abs_log_tantibar_sub_le {c w : ℂ} (hw : escR c ≤ ‖w‖) :
    |Real.log ‖Tantibar c w‖ - 2 * Real.log ‖w‖| ≤ 1 := by
  have h2 : 2 ≤ ‖w‖ := (two_le_escR c).trans hw
  have hw0 : 0 < ‖w‖ := by linarith
  have hsq : 0 < ‖w‖ ^ 2 := by positivity
  have hge := norm_tantibar_ge_of_escR_le hw
  have hle := norm_tantibar_le_of_escR_le hw
  have hf0 : 0 < ‖Tantibar c w‖ := by nlinarith
  have hlog2 : 2 * Real.log ‖w‖ = Real.log (‖w‖ ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  rw [hlog2, ← Real.log_div hf0.ne' hsq.ne']
  have hq0 : 0 < ‖Tantibar c w‖ / ‖w‖ ^ 2 := div_pos hf0 hsq
  have hq1 : 3 / 4 ≤ ‖Tantibar c w‖ / ‖w‖ ^ 2 := by rw [le_div_iff₀ hsq]; linarith
  have hq2 : ‖Tantibar c w‖ / ‖w‖ ^ 2 ≤ 5 / 4 := by rw [div_le_iff₀ hsq]; linarith
  rw [abs_le]
  constructor
  · -- `log q ≥ 1 - 1/q ≥ -1/3`
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq0)
    rw [Real.log_inv] at h
    have hinv : (‖Tantibar c w‖ / ‖w‖ ^ 2)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ hq0 (by norm_num)]; linarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hq0
    linarith

/-- The `n`-th Green approximant. -/
noncomputable def greenApprox (c w : ℂ) (n : ℕ) : ℝ :=
  Real.log (max 1 ‖(Tantibar c)^[n] w‖) / 2 ^ n

lemma greenApprox_nonneg (c w : ℂ) (n : ℕ) : 0 ≤ greenApprox c w n :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

lemma greenApprox_le_of_lt {c w : ℂ} {n : ℕ} (h : ‖(Tantibar c)^[n] w‖ < escR c) :
    greenApprox c w n ≤ Real.log (escR c) / 2 ^ n := by
  unfold greenApprox
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (by linarith [two_le_escR c]) h.le)

lemma greenApprox_of_escR_le {c w : ℂ} {n : ℕ} (h : escR c ≤ ‖(Tantibar c)^[n] w‖) :
    greenApprox c w n = Real.log ‖(Tantibar c)^[n] w‖ / 2 ^ n := by
  unfold greenApprox
  rw [max_eq_right (by linarith [two_le_escR c])]

lemma abs_greenApprox_succ_sub_le {c w : ℂ} {n : ℕ} (h : escR c ≤ ‖(Tantibar c)^[n] w‖) :
    |greenApprox c w (n + 1) - greenApprox c w n| ≤ 1 / 2 ^ (n + 1) := by
  have h' : escR c ≤ ‖(Tantibar c)^[n + 1] w‖ := escR_le_iterate_of_le (Nat.le_succ n) h
  rw [greenApprox_of_escR_le h, greenApprox_of_escR_le h', iterate_succ_apply']
  have key := abs_log_tantibar_sub_le h
  have hp : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have he : Real.log ‖Tantibar c ((Tantibar c)^[n] w)‖ / 2 ^ (n + 1) -
      Real.log ‖(Tantibar c)^[n] w‖ / 2 ^ n =
      (Real.log ‖Tantibar c ((Tantibar c)^[n] w)‖ - 2 * Real.log ‖(Tantibar c)^[n] w‖) /
        2 ^ (n + 1) := by
    rw [pow_succ]; field_simp
  rw [he, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right key hp.le

/-- Telescoping outside the escape radius. -/
lemma abs_greenApprox_sub_le_of_escaped {c w : ℂ} {n : ℕ}
    (h : escR c ≤ ‖(Tantibar c)^[n] w‖) (k : ℕ) :
    |greenApprox c w (n + k) - greenApprox c w n| ≤ 1 / 2 ^ n - 1 / 2 ^ (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : escR c ≤ ‖(Tantibar c)^[n + k] w‖ := escR_le_iterate_of_le (by omega) h
    have hstep := abs_greenApprox_succ_sub_le hk
    have htri : |greenApprox c w (n + (k + 1)) - greenApprox c w n| ≤
        |greenApprox c w (n + k + 1) - greenApprox c w (n + k)| +
          |greenApprox c w (n + k) - greenApprox c w n| := by
      rw [← add_assoc]
      exact abs_sub_le _ _ _
    have hp : (1 : ℝ) / 2 ^ (n + k + 1) = 1 / 2 ^ (n + k) - 1 / 2 ^ (n + (k + 1)) := by
      rw [← add_assoc, pow_succ]; field_simp; ring
    linarith

/-- The constant of the uniform Cauchy estimate. -/
noncomputable def greenConst (c : ℂ) : ℝ :=
  1 + Real.log (escR c) + Real.log (2 * escR c ^ 2)

lemma log_escR_nonneg (c : ℂ) : 0 ≤ Real.log (escR c) :=
  Real.log_nonneg (by linarith [two_le_escR c])

lemma log_two_escR_sq_nonneg (c : ℂ) : 0 ≤ Real.log (2 * escR c ^ 2) := by
  apply Real.log_nonneg
  have := two_le_escR c
  nlinarith

lemma greenConst_pos (c : ℂ) : 0 < greenConst c := by
  unfold greenConst
  linarith [log_escR_nonneg c, log_two_escR_sq_nonneg c]

lemma greenConst_mono {c d : ℂ} (h : ‖c‖ ≤ ‖d‖) : greenConst c ≤ greenConst d := by
  unfold greenConst
  have hR : escR c ≤ escR d := by unfold escR; linarith
  have hR0 := escR_pos c
  have h1 : Real.log (escR c) ≤ Real.log (escR d) := Real.log_le_log hR0 hR
  have h2 : Real.log (2 * escR c ^ 2) ≤ Real.log (2 * escR d ^ 2) :=
    Real.log_le_log (by positivity) (by gcongr)
  linarith

/-- First step after a non-escaped point. -/
lemma greenApprox_succ_le_of_lt {c w : ℂ} {n : ℕ} (h : ‖(Tantibar c)^[n] w‖ < escR c) :
    greenApprox c w (n + 1) ≤ Real.log (2 * escR c ^ 2) / 2 ^ (n + 1) := by
  unfold greenApprox
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  · apply max_le
    · have := two_le_escR c; nlinarith
    · rw [iterate_succ_apply']
      have hn := norm_tantibar_le c ((Tantibar c)^[n] w)
      have hc : ‖c‖ ≤ escR c := by unfold escR; linarith [norm_nonneg c]
      have hsq : ‖(Tantibar c)^[n] w‖ ^ 2 ≤ escR c ^ 2 := by
        have := norm_nonneg ((Tantibar c)^[n] w)
        nlinarith
      have := two_le_escR c
      nlinarith

/-- The uniform Cauchy estimate. -/
lemma abs_greenApprox_sub_le (c w : ℂ) {n m : ℕ} (hnm : n ≤ m) :
    |greenApprox c w m - greenApprox c w n| ≤ greenConst c / 2 ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hL := log_escR_nonneg c
  have hL2 := log_two_escR_sq_nonneg c
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  by_cases hn : escR c ≤ ‖(Tantibar c)^[n] w‖
  · have h := abs_greenApprox_sub_le_of_escaped hn k
    have h' : 1 / 2 ^ n - 1 / 2 ^ (n + k) ≤ greenConst c / 2 ^ n := by
      have : (0 : ℝ) ≤ 1 / 2 ^ (n + k) := by positivity
      have : 1 / 2 ^ n ≤ greenConst c / 2 ^ n := by
        unfold greenConst
        apply div_le_div_of_nonneg_right _ hp.le
        linarith
      linarith
    linarith
  push Not at hn
  by_cases hm : escR c ≤ ‖(Tantibar c)^[n + k] w‖
  · -- the first escape time lies in `(n, n + k]`
    have hex : ∃ j, escR c ≤ ‖(Tantibar c)^[n + j] w‖ := ⟨k, hm⟩
    classical
    let j := Nat.find hex
    have hj : escR c ≤ ‖(Tantibar c)^[n + j] w‖ := Nat.find_spec hex
    have hjk : j ≤ k := Nat.find_min' hex hm
    have hj0 : j ≠ 0 := by
      intro h0
      have : escR c ≤ ‖(Tantibar c)^[n + 0] w‖ := h0 ▸ hj
      simp only [add_zero] at this
      linarith
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hprev : ‖(Tantibar c)^[n + i] w‖ < escR c := by
      have := Nat.find_min hex (show i < j by omega)
      push Not at this
      exact this
    have hfirst : greenApprox c w (n + j) ≤ Real.log (2 * escR c ^ 2) / 2 ^ n := by
      have h1 := greenApprox_succ_le_of_lt hprev
      have hij : n + j = n + i + 1 := by omega
      rw [hij]
      refine h1.trans ?_
      apply div_le_div_of_nonneg_left hL2 hp
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have htail := abs_greenApprox_sub_le_of_escaped hj (k - j)
    have hnk : n + j + (k - j) = n + k := by omega
    rw [hnk] at htail
    have hstart := greenApprox_le_of_lt hn
    have hnonneg := greenApprox_nonneg c w n
    have hnonneg' := greenApprox_nonneg c w (n + j)
    have hpj : (2 : ℝ) ^ n ≤ 2 ^ (n + j) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv1 : (1 : ℝ) / 2 ^ (n + j) ≤ 1 / 2 ^ n :=
      div_le_div_of_nonneg_left zero_le_one hp hpj
    have hinv2 : (0 : ℝ) ≤ 1 / 2 ^ (n + k) := by positivity
    have htail' : (1 : ℝ) / 2 ^ (n + j) - 1 / 2 ^ (n + k) ≤ 1 / 2 ^ n := by linarith
    have h3 : |greenApprox c w (n + j) - greenApprox c w n| ≤
        greenApprox c w (n + j) + greenApprox c w n := by
      rw [abs_le]; constructor <;> linarith
    have hbound : |greenApprox c w (n + k) - greenApprox c w n| ≤
        |greenApprox c w (n + k) - greenApprox c w (n + j)| +
          (greenApprox c w (n + j) + greenApprox c w n) :=
      (abs_sub_le _ _ _).trans (by linarith)
    have : greenConst c / 2 ^ n =
        1 / 2 ^ n + Real.log (escR c) / 2 ^ n + Real.log (2 * escR c ^ 2) / 2 ^ n := by
      unfold greenConst; ring
    linarith
  · push Not at hm
    have h1 := greenApprox_le_of_lt hm
    have h2 := greenApprox_le_of_lt hn
    have h1' : Real.log (escR c) / 2 ^ (n + k) ≤ Real.log (escR c) / 2 ^ n := by
      apply div_le_div_of_nonneg_left hL hp
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hnn := greenApprox_nonneg c w n
    have hnn' := greenApprox_nonneg c w (n + k)
    have : Real.log (escR c) / 2 ^ n ≤ greenConst c / 2 ^ n := by
      apply div_le_div_of_nonneg_right _ hp.le
      unfold greenConst; linarith
    rw [abs_le]; constructor <;> linarith

lemma cauchySeq_greenApprox (c w : ℂ) : CauchySeq (greenApprox c w) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, greenConst c / ε < 2 ^ N :=
    pow_unbounded_of_one_lt _ (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h := abs_greenApprox_sub_le c w hn
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  have hle : (2 : ℝ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have : greenConst c / 2 ^ N < ε := by
    rw [div_lt_iff₀ hp]; rw [div_lt_iff₀ hε] at hN; linarith
  have : greenConst c / 2 ^ N ≥ greenConst c / 2 ^ n :=
    div_le_div_of_nonneg_left (greenConst_pos c).le hp hle
  linarith

/-- The Green function of `f_c`. -/
noncomputable def green (c w : ℂ) : ℝ := limUnder atTop (greenApprox c w)

lemma tendsto_greenApprox (c w : ℂ) :
    Tendsto (greenApprox c w) atTop (𝓝 (green c w)) :=
  (cauchySeq_greenApprox c w).tendsto_limUnder

lemma abs_green_sub_greenApprox_le (c w : ℂ) (n : ℕ) :
    |green c w - greenApprox c w n| ≤ greenConst c / 2 ^ n := by
  have h : Tendsto (fun m => |greenApprox c w m - greenApprox c w n|) atTop
      (𝓝 |green c w - greenApprox c w n|) :=
    ((tendsto_greenApprox c w).sub_const _).abs
  exact le_of_tendsto h (eventually_atTop.mpr ⟨n, fun m hm => abs_greenApprox_sub_le c w hm⟩)

lemma green_nonneg (c w : ℂ) : 0 ≤ green c w :=
  ge_of_tendsto' (tendsto_greenApprox c w) (greenApprox_nonneg c w)

lemma greenApprox_tantibar (c w : ℂ) (n : ℕ) :
    greenApprox c (Tantibar c w) n = 2 * greenApprox c w (n + 1) := by
  unfold greenApprox
  rw [iterate_succ_apply, pow_succ]
  field_simp

/-- The functional equation of the Green function. -/
theorem green_tantibar (c w : ℂ) : green c (Tantibar c w) = 2 * green c w := by
  have h1 := tendsto_greenApprox c (Tantibar c w)
  have h2 : Tendsto (fun n => 2 * greenApprox c w (n + 1)) atTop (𝓝 (2 * green c w)) :=
    ((tendsto_greenApprox c w).comp (tendsto_add_atTop_nat 1)).const_mul 2
  simp_rw [← greenApprox_tantibar] at h2
  exact tendsto_nhds_unique h1 h2

theorem green_iterate (c w : ℂ) (n : ℕ) :
    green c ((Tantibar c)^[n] w) = 2 ^ n * green c w := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', green_tantibar, ih, pow_succ]; ring

/-- Outside the escape radius the Green function is `log ‖w‖` up to `1`. -/
theorem abs_green_sub_log_le {c w : ℂ} (hw : escR c ≤ ‖w‖) :
    |green c w - Real.log ‖w‖| ≤ 1 := by
  have h0 : greenApprox c w 0 = Real.log ‖w‖ := by
    rw [greenApprox_of_escR_le (by simpa using hw)]; simp
  have h : Tendsto (fun m => |greenApprox c w m - greenApprox c w 0|) atTop
      (𝓝 |green c w - greenApprox c w 0|) :=
    ((tendsto_greenApprox c w).sub_const _).abs
  rw [← h0]
  refine le_of_tendsto' h fun m => ?_
  have := abs_greenApprox_sub_le_of_escaped (n := 0) (by simpa using hw) m
  simp only [zero_add, pow_zero] at this
  have : (0 : ℝ) ≤ 1 / 2 ^ m := by positivity
  linarith

/-- Joint continuity of the Green function. -/
theorem continuous_green : Continuous fun p : ℂ × ℂ => green p.1 p.2 := by
  have hcont : ∀ n, Continuous fun p : ℂ × ℂ => greenApprox p.1 p.2 n := by
    intro n
    unfold greenApprox
    refine Continuous.div_const ?_ _
    exact (continuous_const.max (continuous_iterate_tantibar n).norm).log
      (fun p => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')
  rw [continuous_iff_continuousAt]
  intro p
  let r : ℝ := ‖p.1‖ + 1
  let S : Set (ℂ × ℂ) := {q | ‖q.1‖ < r}
  have hS : IsOpen S := isOpen_lt (continuous_fst.norm) continuous_const
  have hpS : p ∈ S := by show ‖p.1‖ < ‖p.1‖ + 1; linarith
  have hunif : TendstoUniformlyOn (fun n (q : ℂ × ℂ) => greenApprox q.1 q.2 n)
      (fun q => green q.1 q.2) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hr : ‖((r : ℝ) : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    obtain ⟨N, hN⟩ : ∃ N : ℕ, greenConst (r : ℂ) / ε < 2 ^ N :=
      pow_unbounded_of_one_lt _ (by norm_num)
    refine eventually_atTop.mpr ⟨N, fun n hn q hq => ?_⟩
    rw [Real.dist_eq]
    have h1 := abs_green_sub_greenApprox_le q.1 q.2 n
    have h2 : greenConst q.1 ≤ greenConst (r : ℂ) :=
      greenConst_mono (by rw [hr]; exact (le_of_lt hq))
    have hp : (0 : ℝ) < 2 ^ N := by positivity
    have hle : (2 : ℝ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h3 : greenConst (r : ℂ) / 2 ^ n ≤ greenConst (r : ℂ) / 2 ^ N :=
      div_le_div_of_nonneg_left (greenConst_pos _).le hp hle
    have h4 : greenConst q.1 / 2 ^ n ≤ greenConst (r : ℂ) / 2 ^ n :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h5 : greenConst (r : ℂ) / 2 ^ N < ε := by
      rw [div_lt_iff₀ hp]; rw [div_lt_iff₀ hε] at hN; linarith
    linarith
  have hco : ContinuousOn (fun q : ℂ × ℂ => green q.1 q.2) S :=
    hunif.continuousOn (Frequently.of_forall fun n => (hcont n).continuousOn)
  exact hco.continuousAt (hS.mem_nhds hpS)

/-- The Green function vanishes exactly on the points with bounded orbit. -/
theorem green_eq_zero_iff (c w : ℂ) :
    green c w = 0 ↔ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M := by
  constructor
  · intro h0
    by_contra hb
    push Not at hb
    obtain ⟨n, hn⟩ := hb (max (escR c) (Real.exp 2))
    have hesc : escR c ≤ ‖(Tantibar c)^[n] w‖ := (le_max_left _ _).trans hn.le
    have hlog : 2 ≤ Real.log ‖(Tantibar c)^[n] w‖ := by
      rw [Real.le_log_iff_exp_le (by linarith [two_le_escR c])]
      exact (le_max_right _ _).trans hn.le
    have h1 := abs_green_sub_log_le hesc
    rw [green_iterate, h0, mul_zero] at h1
    rw [abs_le] at h1
    linarith [h1.1]
  · rintro ⟨M, hM⟩
    apply le_antisymm _ (green_nonneg c w)
    have hlim : Tendsto (fun n : ℕ => Real.log (max 1 M) / 2 ^ n) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      simpa [div_eq_mul_inv] using this.const_mul (Real.log (max 1 M))
    refine le_of_tendsto_of_tendsto' (tendsto_greenApprox c w) hlim fun n => ?_
    unfold greenApprox
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (hM n))

theorem green_pos_iff (c w : ℂ) :
    0 < green c w ↔ ¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M := by
  rw [← green_eq_zero_iff, lt_iff_le_and_ne, and_iff_right (green_nonneg c w)]
  exact ne_comm

theorem mem_mandelbar_iff_green (c : ℂ) : c ∈ Mandelbar ↔ green c 0 = 0 := by
  rw [green_eq_zero_iff]; rfl

end Submission.Obl.attachment_periodic_access_height
