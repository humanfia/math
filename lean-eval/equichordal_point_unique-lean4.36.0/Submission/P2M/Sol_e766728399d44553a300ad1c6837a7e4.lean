import Submission.P2M.Context_acb1146e41894b8f851f91958d5862cb
import Submission.Theorems.Thm_Geometry_Equichordal_fanAxialMultiplier_even_lower_bound
import Submission.Theorems.Thm_Geometry_Equichordal_fanSlopeTransfer_exponential_perturbation_bound
import Submission.Theorems.Thm_Geometry_Equichordal_fan_half_integer_center_bounds
import Mathlib.Tactic
                                                                            
                                                                                        
                                                                       
                     

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_e766728399d44553a300ad1c6837a7e4.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (P Q R : ℝ) (hP : 0 ≤ P) (hQ : 0 < Q) (hR : 0 < R)
    (hfamily : ∀ (w : List Bool) (z : ℂ), ‖z‖ < R →
      ‖(fanWordCurve (b : ℂ) ((1 - 2 * b) / (1 + 2 * b)) φ w z).1 -
        fanHalfCenter (fanWordIndex 0 w)‖ ≤ P * ‖z‖ ^ 2 ∧
      ‖(fanWordCurve (b : ℂ) ((1 - 2 * b) / (1 + 2 * b)) φ w z).2‖ ≤ Q * ‖z‖) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    ∃ r H : ℝ, 0 < r ∧ r < R ∧ 0 ≤ H ∧
      ∀ (w : List Bool) (z : ℂ), ‖z‖ < r →
        ‖(fanWordCurve (b : ℂ) μ φ w z).2‖ ≤
          fanWordCharacteristic b w * Q * ‖z‖ * Real.exp (H * ‖z‖ ^ 2) := by
  let μ := (1 - 2 * b) / (1 + 2 * b)
  let Ψ := fanWordCurve (b : ℂ) μ φ
  let d := 1 / 2 - b
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨hμ, hμ1, _, _, hnorm, _⟩ := fanAxialMultiplier_even_lower_bound b hb hb1
  change 0 < μ at hμ
  change μ < 1 at hμ1
  have hμsq : 0 < 1 - μ ^ 2 := by nlinarith
  let H := 4 * P / (d * (1 - μ ^ 2))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hHeq : 4 * P / d + H * μ ^ 2 = H := by
    dsimp [H]
    field_simp
    <;> ring
  have hc : ContinuousAt (fun z : ℂ => P * ‖z‖ ^ 2) 0 := by fun_prop
  have hn : ∀ᶠ z : ℂ in 𝓝 0, P * ‖z‖ ^ 2 < d / 2 :=
    hc.eventually (gt_mem_nhds (by simpa using half_pos hd))
  obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.1 hn
  let r := min s (R / 2)
  have hr : 0 < r := lt_min hs (half_pos hR)
  have hrR : r < R := (min_le_right s (R / 2)).trans_lt (by linarith)
  have hsmall : ∀ z : ℂ, ‖z‖ < r → P * ‖z‖ ^ 2 ≤ d / 2 := by
    intro z hz
    exact (hsball (by simpa using hz.trans_le (min_le_left s (R / 2)))).le
  have hnormμ : ∀ z : ℂ, ‖(μ : ℂ) * z‖ = μ * ‖z‖ := by
    intro z
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  have hscale : ∀ z : ℂ, ‖(μ : ℂ) * z‖ ≤ ‖z‖ := by
    intro z
    rw [hnormμ]
    exact mul_le_of_le_one_left (norm_nonneg z) hμ1.le
  refine ⟨r, H, hr, hrR, hH, ?_⟩
  intro w
  induction w with
  | nil =>
    intro z hz
    simp only [fanWordCharacteristic, fanWordTrace, List.map_nil, List.prod_nil, one_mul]
    exact (hfamily [] z (hz.trans hrR)).2.trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  | cons s w ih =>
    intro z hz
    have hzs : ‖(μ : ℂ) * z‖ < r := (hscale z).trans_lt hz
    have hx : ‖(Ψ w ((μ : ℂ) * z)).1 - fanHalfCenter (fanWordIndex 0 w)‖ ≤
        P * ‖z‖ ^ 2 := by
      apply (hfamily w _ (hzs.trans hrR)).1.trans
      apply mul_le_mul_of_nonneg_left _ hP
      nlinarith [hscale z, norm_nonneg z, norm_nonneg ((μ : ℂ) * z)]
    obtain ⟨_, _, hcm, hcp, _⟩ := fan_half_integer_center_bounds b hb hb1 (fanWordIndex 0 w)
    obtain ⟨_, htransfer⟩ := fanSlopeTransfer_exponential_perturbation_bound (b : ℂ)
      (fanHalfCenter (fanWordIndex 0 w)) (Ψ w ((μ : ℂ) * z)).1 d P ‖z‖ hd hP
      hcm hcp (hsmall z hz) hx
    have hi := ih _ hzs
    rw [hnormμ] at hi
    have hexp : 4 * P / d * ‖z‖ ^ 2 + H * (μ * ‖z‖) ^ 2 = H * ‖z‖ ^ 2 := by
      calc
        _ = (4 * P / d + H * μ ^ 2) * ‖z‖ ^ 2 := by ring
        _ = _ := by rw [hHeq]
    calc
      ‖(fanWordCurve (b : ℂ) μ φ (s :: w) z).2‖ =
          ‖fanSlopeTransfer (b : ℂ) (Ψ w ((μ : ℂ) * z)).1‖ *
            ‖(Ψ w ((μ : ℂ) * z)).2‖ := by
        simp only [fanWordCurve, fanPredecessor, norm_mul, Ψ]
      _ ≤ (‖fanSlopeTransfer (b : ℂ) (fanHalfCenter (fanWordIndex 0 w))‖ *
            Real.exp (4 * P / d * ‖z‖ ^ 2)) *
          (fanWordCharacteristic b w * Q * (μ * ‖z‖) *
            Real.exp (H * (μ * ‖z‖) ^ 2)) :=
        mul_le_mul htransfer hi (norm_nonneg _) (by positivity)
      _ = (μ * ‖fanSlopeTransfer (b : ℂ) (fanHalfCenter (fanWordIndex 0 w))‖) *
          fanWordCharacteristic b w * Q * ‖z‖ *
          Real.exp (4 * P / d * ‖z‖ ^ 2 + H * (μ * ‖z‖) ^ 2) := by
        rw [Real.exp_add]
        ring
      _ = fanWordCharacteristic b (s :: w) * Q * ‖z‖ * Real.exp (H * ‖z‖ ^ 2) := by
        rw [hexp, hnorm]
        rfl

