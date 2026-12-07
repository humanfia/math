import Submission.P2M.Context_c1e58ae34db948bcac7fc7368670f7bc
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic
                                                    
                                               
                     

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_3afe1470f9b04b889740ad0bd5f33573.solution (P Q A R : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hR : 0 < R) (hsmall : A * R ^ 2 ≤ 1 / 2) :
    (∀ (k : ℤ) (φ : ℂ → ℂ × ℂ), FanMajorantBound P Q A R k φ →
      ∀ z ∈ ball (0 : ℂ) R,
        ‖φ z - (fanHalfCenter k, 0)‖ ≤ max (4 * P * ‖z‖ ^ 2) (2 * Q * ‖z‖) ∧
        ‖φ z - (fanHalfCenter k, 0)‖ ≤ max (4 * P * R ^ 2) (2 * Q * R)) ∧
    (∀ ρ : ℝ, 0 < ρ → ∃ r : ℝ, 0 < r ∧ r < R ∧
      ∀ (k : ℤ) (φ : ℂ → ℂ × ℂ), FanMajorantBound P Q A R k φ →
        ∀ z ∈ ball (0 : ℂ) r, ‖φ z - (fanHalfCenter k, 0)‖ < ρ) := by
  have hbound : ∀ (k : ℤ) (φ : ℂ → ℂ × ℂ), FanMajorantBound P Q A R k φ →
      ∀ z ∈ ball (0 : ℂ) R,
        ‖φ z - (fanHalfCenter k, 0)‖ ≤ max (4 * P * ‖z‖ ^ 2) (2 * Q * ‖z‖) ∧
        ‖φ z - (fanHalfCenter k, 0)‖ ≤ max (4 * P * R ^ 2) (2 * Q * R) := by
    -- The estimate is independent of the lattice center and of the chosen curve.
    intro k φ hφ z hz
    have hzr : ‖z‖ < R := by simpa using hz
    have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
    have hd : 1 / 2 ≤ 1 - A * ‖z‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hA
      linarith
    have hdpos : 0 < 1 - A * ‖z‖ ^ 2 := by linarith
    obtain ⟨hx, hw⟩ := hφ z hzr
    have hx' : ‖(φ z).1 - fanHalfCenter k‖ ≤ 4 * P * ‖z‖ ^ 2 := by
      apply hx.trans
      apply (div_le_iff₀ (sq_pos_of_pos hdpos)).2
      have hdsq : 1 / 4 ≤ (1 - A * ‖z‖ ^ 2) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hdsq (mul_nonneg hP (sq_nonneg ‖z‖))]
    have hw' : ‖(φ z).2‖ ≤ 2 * Q * ‖z‖ := by
      apply hw.trans
      apply (div_le_iff₀ hdpos).2
      nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hQ (norm_nonneg z))]
    have hh : ‖φ z - (fanHalfCenter k, 0)‖ ≤
        max (4 * P * ‖z‖ ^ 2) (2 * Q * ‖z‖) := by
      change max ‖(φ z).1 - fanHalfCenter k‖ ‖(φ z).2 - 0‖ ≤ _
      simpa only [sub_zero] using max_le_max hx' hw'
    refine ⟨hh, hh.trans ?_⟩
    exact max_le_max (mul_le_mul_of_nonneg_left hsq (by positivity))
      (mul_le_mul_of_nonneg_left hzr.le (by positivity))
  refine ⟨hbound, ?_⟩
  intro ρ hρ
  have hc : ContinuousAt (fun z : ℂ => max (4 * P * ‖z‖ ^ 2) (2 * Q * ‖z‖)) 0 := by
    fun_prop
  have hn : ∀ᶠ z : ℂ in 𝓝 0, max (4 * P * ‖z‖ ^ 2) (2 * Q * ‖z‖) < ρ :=
    hc.eventually (gt_mem_nhds (by simpa using hρ))
  obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.1 hn
  refine ⟨min s (R / 2), lt_min hs (by positivity), lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
  intro k φ hφ z hz
  have hzs : z ∈ ball (0 : ℂ) s := ball_subset_ball (min_le_left _ _) hz
  have hzR : z ∈ ball (0 : ℂ) R :=
    ball_subset_ball ((min_le_right _ _).trans (by linarith)) hz
  exact ((hbound k φ hφ z hzR).1).trans_lt (hsball hzs)

