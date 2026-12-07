import Submission.P2M.Context_8e938a810774453c91b439a67ac792b0
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCurve_composition
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_eq_one_iff_principal
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanSeed_principal_invariance
import Mathlib.Tactic
                                                                 
                                                                                   
                                                                             
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

theorem _root_.P2M_Sol_74bb0bc799074ea3b2f32bb1aae5a1b4.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let ψ := boundaryFanSeed D.B
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ (u v : List Bool), fanWordIndex 0 v = 0 →
        fanWordCharacteristic cfg.b v = 1 →
        ∀ z ∈ ball (0 : ℂ) r, Ψ (u ++ v) z = Ψ u z := by
  let ψ := boundaryFanSeed D.B
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
  obtain ⟨r₀, hr₀, _, hfixed⟩ := boundaryFanSeed_principal_invariance
    (frontier cfg.K) cfg.b cfg.b_pos cfg.b_lt_half D.B
  let r := min R (min D.r r₀) / 2
  have hmin : 0 < min R (min D.r r₀) := lt_min hR (lt_min D.r_pos hr₀)
  have hr : 0 < r := half_pos hmin
  have hrsmall : r < min R (min D.r r₀) := half_lt_self hmin
  have hrr₀ : r < r₀ := hrsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hscale : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ z ∈ ball (0 : ℂ) r₀,
      (s : ℂ) * z ∈ ball (0 : ℂ) r₀ := by
    intro s hs hs1 z hz
    simp only [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs1).trans_lt hz
  have hprincipal : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r₀,
      Ψ (List.replicate n false) z = ψ z := by
    intro n
    induction n with
    | zero => simp [Ψ, fanWordCurve]
    | succ n ih =>
      intro z hz
      change fanWordCurve (cfg.b : ℂ) D.B.μ ψ (List.replicate (n + 1) false) z = ψ z
      simp only [List.replicate_succ, fanWordCurve]
      change fanPredecessor (cfg.b : ℂ) false
        (Ψ (List.replicate n false) ((D.B.μ : ℂ) * z)) = ψ z
      rw [ih _ (hscale D.B.μ D.B.μ_mem.1.le D.B.μ_mem.2.le z hz)]
      exact hfixed z hz
  refine ⟨r, hr, hrsmall.trans_le (min_le_left _ _),
    hrsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
  intro u v hv hc z hz
  have hvrep := (fanWordCharacteristic_eq_one_iff_principal cfg.b cfg.b_pos cfg.b_lt_half v).mp ⟨hv, hc⟩
  have hzscale : (D.B.μ : ℂ) ^ u.length * z ∈ ball (0 : ℂ) r₀ := by
    rw [← Complex.ofReal_pow]
    exact hscale (D.B.μ ^ u.length) (pow_nonneg D.B.μ_mem.1.le _)
      (pow_le_one₀ D.B.μ_mem.1.le D.B.μ_mem.2.le) z (ball_subset_ball hrr₀.le hz)
  have hcomp := fanWordCurve_composition (cfg.b : ℂ) D.B.μ ψ u v
  rw [hcomp.2.2.1, hcomp.2.1]
  congr 1
  rw [hvrep]
  exact hprincipal _ _ hzscale

