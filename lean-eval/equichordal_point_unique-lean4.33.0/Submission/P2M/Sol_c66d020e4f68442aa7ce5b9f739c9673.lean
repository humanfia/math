import Submission.P2M.Context_6648542ba9494f49b815c6a48034d497
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCurve_composition
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordMap_analytic_lipschitz
import Submission.Theorems.Thm_Geometry_Equichordal_fanMajorant_uniform_local_bounds
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Mathlib.Tactic
                                                                 
                                                                      
                                                                         
                                                           
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

theorem _root_.P2M_Sol_c66d020e4f68442aa7ce5b9f739c9673.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (u : List Bool)
    (R : ℝ) (hR : 0 < R) :
    let ψ := boundaryFanSeed D.B
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
    ∃ r L : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧ 0 < L ∧
      ∀ v : List Bool, fanWordIndex 0 v = 0 →
      ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ z ∈ ball (0 : ℂ) r,
        ‖Ψ (u ++ v) z - Ψ u ((c : ℂ) * z)‖ ≤
          L * ‖Ψ v ((D.B.μ : ℂ) ^ u.length * z) -
            ψ ((c : ℂ) * ((D.B.μ : ℂ) ^ u.length * z))‖ := by
  let ψ := boundaryFanSeed D.B
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
  obtain ⟨_, _, ρ, L, hρ, hL, hlip⟩ :=
    fanWordMap_analytic_lipschitz cfg.b cfg.b_pos cfg.b_lt_half u 0
  obtain ⟨r₀, hr₀, hr₀D, hnear⟩ := (fanMajorant_uniform_local_bounds
    D.P D.Q D.A D.r D.P_pos.le D.Q_pos.le D.A_pos.le D.r_pos D.small).2 ρ hρ
  let r := min R r₀ / 2
  have hmin : 0 < min R r₀ := lt_min hR hr₀
  have hr : 0 < r := half_pos hmin
  have hrsmall : r < min R r₀ := half_lt_self hmin
  have hrr₀ : r < r₀ := hrsmall.trans_le (min_le_right _ _)
  have hscale : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ z ∈ ball (0 : ℂ) r₀,
      (s : ℂ) * z ∈ ball (0 : ℂ) r₀ := by
    intro s hs hs1 z hz
    simp only [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs1).trans_lt hz
  have hψbound : FanMajorantBound D.P D.Q D.A D.r 0 ψ := by
    simpa [ψ, fanWordCurve, fanWordIndex] using (D.all_words []).2.1
  refine ⟨r, L, hr, hrsmall.trans_le (min_le_left _ _), hrr₀.trans hr₀D, hL, ?_⟩
  intro v hv c hc hc1 z hz
  have hzp : (D.B.μ : ℂ) ^ u.length * z ∈ ball (0 : ℂ) r₀ := by
    rw [← Complex.ofReal_pow]
    exact hscale (D.B.μ ^ u.length) (pow_nonneg D.B.μ_mem.1.le _)
      (pow_le_one₀ D.B.μ_mem.1.le D.B.μ_mem.2.le) z (ball_subset_ball hrr₀.le hz)
  have hin : Ψ v ((D.B.μ : ℂ) ^ u.length * z) ∈ ball (fanHalfCenter 0, (0 : ℂ)) ρ := by
    rw [mem_ball, dist_eq_norm]
    apply hnear 0 (Ψ v) _ _ hzp
    simpa [hv, Ψ] using (D.all_words v).2.1
  have hout : ψ ((c : ℂ) * ((D.B.μ : ℂ) ^ u.length * z)) ∈
      ball (fanHalfCenter 0, (0 : ℂ)) ρ := by
    rw [mem_ball, dist_eq_norm]
    exact hnear 0 ψ hψbound _ (hscale c hc hc1 _ hzp)
  have hcomp := fanWordCurve_composition (cfg.b : ℂ) D.B.μ ψ u v
  rw [hcomp.2.2.1, hcomp.2.1, mul_left_comm ((D.B.μ : ℂ) ^ u.length)]
  exact hlip _ hin _ hout

