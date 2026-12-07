import Submission.P2M.Context_b1198eac4a6748019f715de42be098da
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_majorant_step
import Submission.Theorems.Thm_Geometry_Equichordal_fan_half_integer_center_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_analytic_derivative
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_slope_recurrence
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic
                                                                     
                                                                       
                                                                           
                                                                              
                                              
                     

open Geometry.Equichordal Metric Set

theorem _root_.P2M_Sol_3108ece88907458d840ddc148ed23873.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (P Q A r ρ : ℝ) (k : ℤ) (φ : ℂ → ℂ × ℂ)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hr : 0 < r)
    (hsmall : A * r ^ 2 ≤ 1 / 2) (hsep : 8 * P * r ^ 2 ≤ 1 / 2 - b)
    (hbudget : 4 * Q ^ 2 ≤ P * (1 - ((1 - 2*b) / (1 + 2*b)) ^ 2))
    (habsorb : 16 * P * ((1 - 2*b) / (1 + 2*b)) ^ 2 ≤
      A * (1 / 2 - b) * (1 - ((1 - 2*b) / (1 + 2*b)) ^ 2))
    (hρ : ρ ≤ 1) (hradius : 2 * Q * r < ρ)
    (hquad : ∀ w : ℂ, ‖w‖ < ρ → ‖fanDirectionFunction w - 1‖ ≤ 4 * ‖w‖ ^ 2)
    (hφ : AnalyticOnNhd ℂ φ (ball 0 r)) (hseed : FanMajorantBound P Q A r k φ) :
    let μ := (1 - 2*b) / (1 + 2*b)
    ∀ w : List Bool,
      AnalyticOnNhd ℂ (fanWordCurve (b : ℂ) μ φ w) (ball 0 r) ∧
      FanMajorantBound P Q A r (fanWordIndex k w) (fanWordCurve (b : ℂ) μ φ w) ∧
      ∀ s : Bool, ∀ z : ℂ, ‖z‖ < r →
        fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * z) ∈ fanPredecessorDomain (b : ℂ) ∧
        CartesianAffineRelation (b : ℂ)
          (semiProjectivePoint (b : ℂ) (fanWordCurve (b : ℂ) μ φ (s::w) z).1
            (fanWordCurve (b : ℂ) μ φ (s::w) z).2)
          (semiProjectivePoint (b : ℂ) (fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * z)).1
            (fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * z)).2) ∧
        (1 / 2 - b) / 2 ≤ ‖(fanWordCurve (b : ℂ) μ φ (s::w) z).1 - (b : ℂ)‖ := by
  dsimp only
  let μ := (1 - 2*b) / (1 + 2*b)
  have hμ := (fan_half_integer_center_bounds b hb hb1 k).1
  have hμ1 := (fan_half_integer_center_bounds b hb hb1 k).2.1
  have hd : 0 < 1 / 2 - b := by linarith
  have hnorm (z : ℂ) : ‖(μ : ℂ) * z‖ = μ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  have hscaled (z : ℂ) (hz : ‖z‖ < r) : ‖(μ : ℂ) * z‖ < r := by
    rw [hnorm]
    exact (mul_le_of_le_one_left (norm_nonneg z) hμ1.le).trans_lt hz
  have step (j : ℤ) (ψ : ℂ → ℂ × ℂ) (hψ : FanMajorantBound P Q A r j ψ)
      (s : Bool) (z : ℂ) (hz : ‖z‖ < r) :
      ψ ((μ : ℂ) * z) ∈ fanPredecessorDomain (b : ℂ) ∧
      ‖(fanPredecessor (b : ℂ) s (ψ ((μ : ℂ) * z))).1 -
        fanHalfCenter (fanNextIndex s j)‖ ≤ P * ‖z‖ ^ 2 / (1 - A * ‖z‖ ^ 2) ^ 2 ∧
      ‖(fanPredecessor (b : ℂ) s (ψ ((μ : ℂ) * z))).2‖ ≤
        Q * ‖z‖ / (1 - A * ‖z‖ ^ 2) ∧
      (1 / 2 - b) / 2 ≤ ‖(fanPredecessor (b : ℂ) s (ψ ((μ : ℂ) * z))).1 - (b : ℂ)‖ := by
    obtain ⟨_, _, hcm, hcp, hfactor, hindex⟩ := fan_half_integer_center_bounds b hb hb1 j
    have hnext := (fan_half_integer_center_bounds b hb hb1 (fanNextIndex s j)).2.2.1
    rw [hindex] at hnext
    have hzsq : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz.le 2
    have hsmallz : A * ‖z‖ ^ 2 ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hzsq hA.le).trans hsmall
    have hsepz : 8 * P * ‖z‖ ^ 2 ≤ 1 / 2 - b :=
      (mul_le_mul_of_nonneg_left hzsq (by positivity)).trans hsep
    have hradiusz : 2 * Q * ‖z‖ < ρ := by
      exact (mul_lt_mul_of_pos_left hz (by positivity)).trans hradius
    have hin := hψ ((μ : ℂ) * z) (hscaled z hz)
    rw [hnorm] at hin
    have H := fanPredecessor_majorant_step (b : ℂ) (fanHalfCenter j) μ P Q A
      (1 / 2 - b) ‖z‖ ρ s (ψ ((μ : ℂ) * z)) hμ hμ1 hP hQ hA hd (norm_nonneg z)
      hsmallz hsepz hbudget habsorb hcm hcp hnext hfactor hρ hradiusz hquad hin.1 hin.2
    simpa only [hindex] using H
  have hall : ∀ w : List Bool,
      AnalyticOnNhd ℂ (fanWordCurve (b : ℂ) μ φ w) (ball 0 r) ∧
      FanMajorantBound P Q A r (fanWordIndex k w) (fanWordCurve (b : ℂ) μ φ w) := by
    intro w
    induction w with
    | nil => exact ⟨hφ, hseed⟩
    | cons s w ih =>
      constructor
      · intro z hz
        have hz' : ‖z‖ < r := by simpa only [mem_ball, dist_zero_right] using hz
        have hscaledMem : (μ : ℂ) * z ∈ ball (0 : ℂ) r := by
          simpa only [mem_ball, dist_zero_right] using hscaled z hz'
        have H := step (fanWordIndex k w) (fanWordCurve (b : ℂ) μ φ w) ih.2 s z hz'
        have hscaleA : AnalyticAt ℂ (fun ζ : ℂ ↦ (μ : ℂ) * ζ) z :=
          analyticAt_const.mul analyticAt_id
        have hinner := (ih.1 _ hscaledMem).comp (f := fun ζ : ℂ ↦ (μ : ℂ) * ζ) hscaleA
        exact (((fanPredecessor_analytic_derivative (b : ℂ) s).2.1) _ H.1).comp
          (f := fun ζ : ℂ ↦ fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * ζ)) hinner
      · intro z hz
        have H := step (fanWordIndex k w) (fanWordCurve (b : ℂ) μ φ w) ih.2 s z hz
        exact ⟨H.2.1, H.2.2.1⟩
  intro w
  refine ⟨(hall w).1, (hall w).2, ?_⟩
  intro s z hz
  have H := step (fanWordIndex k w) (fanWordCurve (b : ℂ) μ φ w) (hall w).2 s z hz
  refine ⟨H.1, ?_, H.2.2.2⟩
  let q := fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * z)
  have hx : (fanPredecessor (b : ℂ) s q).1 - (b : ℂ) ≠ 0 :=
    norm_pos_iff.mp ((half_pos hd).trans_le H.2.2.2)
  apply (cartesian_affine_iff_slope_recurrence (b : ℂ)
    (fanPredecessor (b : ℂ) s q).1 (fanPredecessor (b : ℂ) s q).2 q.1 q.2
      hx H.1.1 H.1.2).mpr
  exact ⟨rfl, s, rfl⟩

