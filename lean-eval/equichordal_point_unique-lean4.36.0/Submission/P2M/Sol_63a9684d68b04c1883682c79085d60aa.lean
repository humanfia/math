import Submission.P2M.Context_a2aa56b716604f7992a4bbb644ad7f1c
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic
                                    
                                            
                                               
                                     
                     

open Metric Set Filter Topology

theorem _root_.P2M_Sol_63a9684d68b04c1883682c79085d60aa.solution {E : Type*} [NormedAddCommGroup E]
    (F : E → E) (S : Set E) (L μ C r : ℝ)
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hC : 0 ≤ C) (hr : 0 < r)
    (hcontract : L * μ ^ 2 < 1)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (f g : ℕ → ℂ → E)
    (hcontact : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r, ‖f n z - g n z‖ ≤ C * ‖z‖ ^ 2)
    (hpaths : ∀ n i : ℕ, i ≤ n → ∀ z ∈ ball (0 : ℂ) r,
      F^[i] (f n ((μ : ℂ) ^ n * z)) ∈ S ∧
      F^[i] (g n ((μ : ℂ) ^ n * z)) ∈ S) :
    (∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
      ‖F^[n] (f n ((μ : ℂ) ^ n * z)) - F^[n] (g n ((μ : ℂ) ^ n * z))‖ ≤
        C * (L * μ ^ 2) ^ n * ‖z‖ ^ 2) ∧
    TendstoUniformlyOn
      (fun n z => F^[n] (f n ((μ : ℂ) ^ n * z)) - F^[n] (g n ((μ : ℂ) ^ n * z)))
      (fun _ => 0) atTop (ball (0 : ℂ) r) := by
  have hscale : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r, (μ : ℂ) ^ n * z ∈ ball (0 : ℂ) r := by
    intro n z hz
    simp only [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
    exact (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ hμ hμ1)).trans_lt hz
  have hbound : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
      ‖F^[n] (f n ((μ : ℂ) ^ n * z)) - F^[n] (g n ((μ : ℂ) ^ n * z))‖ ≤
        C * (L * μ ^ 2) ^ n * ‖z‖ ^ 2 := by
    intro n z hz
    let x := f n ((μ : ℂ) ^ n * z)
    let y := g n ((μ : ℂ) ^ n * z)
    have hiter : ∀ i ≤ n, ‖F^[i] x - F^[i] y‖ ≤ L ^ i * ‖x - y‖ := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        calc
          ‖F (F^[i] x) - F (F^[i] y)‖ ≤ L * ‖F^[i] x - F^[i] y‖ :=
            hlip _ (hpaths n i (by omega) z hz).1 _ (hpaths n i (by omega) z hz).2
          _ ≤ L * (L ^ i * ‖x - y‖) := mul_le_mul_of_nonneg_left (ih (by omega)) hL
          _ = L ^ (i + 1) * ‖x - y‖ := by rw [pow_succ]; ring
    calc
      ‖F^[n] x - F^[n] y‖ ≤ L ^ n * ‖x - y‖ := hiter n le_rfl
      _ ≤ L ^ n * (C * ‖(μ : ℂ) ^ n * z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hcontact n _ (hscale n z hz)) (pow_nonneg hL n)
      _ = C * (L * μ ^ 2) ^ n * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ,
          mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        ring
  refine ⟨hbound, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hθ : 0 ≤ L * μ ^ 2 := mul_nonneg hL (sq_nonneg μ)
  have ht : Tendsto (fun n : ℕ => C * (L * μ ^ 2) ^ n * r ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ hcontract).const_mul C).mul_const (r ^ 2)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro z hz
  have hzr : ‖z‖ < r := by simpa using hz
  have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg z]
  have hle := (hbound n z hz).trans
    (mul_le_mul_of_nonneg_left hsq (mul_nonneg hC (pow_nonneg hθ n)))
  simpa only [dist_zero_left] using hle.trans_lt hn

