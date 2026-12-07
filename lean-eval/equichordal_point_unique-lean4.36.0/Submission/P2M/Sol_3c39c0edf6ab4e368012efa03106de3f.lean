import Submission.P2M.Context_46177da83dfc4793a81ba24ea2ad4eb3
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Theorems.Thm_Geometry_Equichordal_fanMajorant_reflected_shadow_separation
import Mathlib.Tactic
                                                           
                                                                                
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal Filter Topology Metric Set

theorem _root_.P2M_Sol_3c39c0edf6ab4e368012efa03106de3f.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    ∃ δ : ℝ, 0 < δ ∧ δ < D.r ∧
      ∀ u v : List Bool, ∀ z t : ℂ,
        semiProjectivePoint (cfg.b : ℂ)
          (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) u z).1
          (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) u z).2 =
        -semiProjectivePoint (cfg.b : ℂ)
          (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) v t).1
          (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) v t).2 →
        δ ≤ max ‖z‖ ‖t‖ := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝 0, 8 * D.P * δ ^ 2 < 1 :=
    (show ContinuousAt (fun δ : ℝ ↦ 8 * D.P * δ ^ 2) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have hcap : ∀ᶠ δ : ℝ in 𝓝 0, δ < D.r := Iio_mem_nhds D.r_pos
  have H := (hcap.and hsmall).filter_mono
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδr, hsep⟩ := (hpos.and H).exists
  have hA : D.A * δ ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδ.le hδr.le 2) D.A_pos.le).trans D.small
  have hbounds (w : List Bool) : FanMajorantBound D.P D.Q D.A δ (fanWordIndex 0 w)
      (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w) := by
    intro z hz
    exact (D.all_words w).2.1 z (hz.trans hδr)
  refine ⟨δ, hδ, hδr, ?_⟩
  intro u v z t heq
  exact fanMajorant_reflected_shadow_separation D.P D.Q D.A δ D.P_pos.le D.A_pos.le
    hδ hA hsep u v _ _ (hbounds u) (hbounds v) (cfg.b : ℂ) z t heq

