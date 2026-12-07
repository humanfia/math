import Submission.P2M.Context_b5ea03e7c22845238682cf3910c835e1
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_curve_quadratic_linear_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_common_disk
import Submission.Theorems.Thm_Geometry_Equichordal_fanDirectionFunction_quadratic_bound
import Mathlib.Tactic
                                                                               
                                                            
                                                                             
                     

open Geometry.Equichordal Filter Topology Metric Set

private theorem small_majorant_radius (A P Q d R ρ : ℝ)
    (hd : 0 < d) (hR : 0 < R) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ A * r ^ 2 ≤ 1 / 2 ∧
      8 * P * r ^ 2 ≤ d ∧ 2 * Q * r < ρ := by
  have h₁ : ∀ᶠ r : ℝ in 𝓝 0, r < R := Iio_mem_nhds hR
  have h₂ : ∀ᶠ r : ℝ in 𝓝 0, A * r ^ 2 < 1 / 2 :=
    (show ContinuousAt (fun r : ℝ ↦ A * r ^ 2) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have h₃ : ∀ᶠ r : ℝ in 𝓝 0, 8 * P * r ^ 2 < d :=
    (show ContinuousAt (fun r : ℝ ↦ 8 * P * r ^ 2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hd)
  have h₄ : ∀ᶠ r : ℝ in 𝓝 0, 2 * Q * r < ρ :=
    (show ContinuousAt (fun r : ℝ ↦ 2 * Q * r) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hρ)
  have H := (h₁.and (h₂.and (h₃.and h₄))).filter_mono
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, H⟩ := (hpos.and H).exists
  exact ⟨r, hr, H.1, H.2.1.le, H.2.2.1.le, H.2.2.2⟩

theorem _root_.P2M_Sol_ebd0569aa3d14e49aafba8f2812d0905.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (k : ℤ) (φ : ℂ → ℂ × ℂ) (R : ℝ) (hR : 0 < R)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = (fanHalfCenter k, 0))
    (hx : (deriv φ 0).1 = 0) :
    let μ := (1 - 2*b) / (1 + 2*b)
    ∃ P Q A r : ℝ, 0 < P ∧ 0 < Q ∧ 0 < A ∧ 0 < r ∧ r < R ∧ A * r ^ 2 ≤ 1 / 2 ∧
      ∀ w : List Bool,
        AnalyticOnNhd ℂ (fanWordCurve (b : ℂ) μ φ w) (ball 0 r) ∧
        FanMajorantBound P Q A r (fanWordIndex k w) (fanWordCurve (b : ℂ) μ φ w) ∧
        fanWordCurve (b : ℂ) μ φ w 0 = (fanHalfCenter (fanWordIndex k w), 0) ∧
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
  have hμ : 0 < μ := div_pos (by linarith) (by linarith)
  have hμ1 : μ < 1 := (div_lt_one (by linarith : 0 < 1 + 2*b)).mpr (by linarith)
  let d := 1 / 2 - b
  let N := 1 - μ ^ 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hN : 0 < N := by dsimp [N]; nlinarith
  obtain ⟨P₀, Q, r₀, hP₀, hQ, hr₀, hlocal, hlocalBounds⟩ :=
    analytic_curve_quadratic_linear_bounds (fanHalfCenter k) φ hφ hφ0 hx
  let P := P₀ + 4 * Q ^ 2 / N + 1
  have hPge : P₀ ≤ P := by
    have hnonneg : 0 ≤ 4 * Q ^ 2 / N := by positivity
    dsimp [P]
    linarith
  have hP : 0 < P := hP₀.trans_le hPge
  have hbudget : 4 * Q ^ 2 ≤ P * N := by
    apply (div_le_iff₀ hN).mp
    dsimp [P]
    linarith
  let A := 1 + 16 * P * μ ^ 2 / (d * N)
  have hA : 0 < A := by dsimp [A]; positivity
  have habsorb : 16 * P * μ ^ 2 ≤ A * d * N := by
    have hle : 16 * P * μ ^ 2 / (d * N) ≤ A := by dsimp [A]; linarith
    simpa only [mul_assoc] using (div_le_iff₀ (mul_pos hd hN)).mp hle
  obtain ⟨ρ, hρpos, hρ, hquad⟩ := fanDirectionFunction_quadratic_bound
  obtain ⟨r, hr, hrr₀R, hsmall, hsep, hradius⟩ :=
    small_majorant_radius A P Q d (min r₀ R) ρ hd (lt_min hr₀ hR) hρpos
  have hrr₀ : r < r₀ := hrr₀R.trans_le (min_le_left _ _)
  have hrR : r < R := hrr₀R.trans_le (min_le_right _ _)
  have hφr : AnalyticOnNhd ℂ φ (ball 0 r) := hlocal.mono (ball_subset_ball hrr₀.le)
  have hseed : FanMajorantBound P Q A r k φ := by
    intro z hz
    have H := hlocalBounds z (hz.trans hrr₀)
    have hzsq : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz.le 2
    have hcap : A * ‖z‖ ^ 2 ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hzsq hA.le).trans hsmall
    let D := 1 - A * ‖z‖ ^ 2
    have hD : 0 < D := by dsimp [D]; linarith
    have hD1 : D ≤ 1 := by dsimp [D]; nlinarith only [mul_nonneg hA.le (sq_nonneg ‖z‖)]
    constructor
    · calc
        ‖(φ z).1 - fanHalfCenter k‖ ≤ P₀ * ‖z‖ ^ 2 := H.1
        _ ≤ P * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hPge (sq_nonneg _)
        _ ≤ P * ‖z‖ ^ 2 / D ^ 2 := by
          apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (pow_le_one₀ hD.le hD1) (show 0 ≤ P * ‖z‖ ^ 2 by positivity)
    · calc
        ‖(φ z).2‖ ≤ Q * ‖z‖ := H.2
        _ ≤ Q * ‖z‖ / D := by
          apply (le_div_iff₀ hD).mpr
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hD1
            (show 0 ≤ Q * ‖z‖ by positivity)
  have H := fanWord_common_disk b hb hb1 P Q A r ρ k φ hP hQ hA hr
    hsmall hsep hbudget habsorb hρ hradius hquad hφr hseed
  refine ⟨P, Q, A, r, hP, hQ, hA, hr, hrR, hsmall, ?_⟩
  intro w
  refine ⟨(H w).1, (H w).2.1, ?_, (H w).2.2⟩
  have hzero := (H w).2.1 0 (by simpa using hr)
  apply Prod.ext
  · simpa [sub_eq_zero] using hzero.1
  · simpa using hzero.2

