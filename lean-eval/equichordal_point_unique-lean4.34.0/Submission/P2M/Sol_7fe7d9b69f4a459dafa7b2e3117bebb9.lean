import Submission.P2M.Context_e5954d727b104dc0acb794dba4eec6cd
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_uniform_convergence_of_local
import Submission.Theorems.Thm_Geometry_Equichordal_fanMajorant_uniform_local_bounds
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic
                                                                                 
                                                                         
                                                           
                                            
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_7fe7d9b69f4a459dafa7b2e3117bebb9.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (w : ℕ → List Bool) (g : ℂ → ℂ × ℂ) (r s : ℝ)
    (hr : 0 < r) (hrD : r < D.r) (hs : 0 < s)
    (hg : AnalyticOnNhd ℂ g (ball 0 D.r))
    (hlocal : TendstoUniformlyOn
      (fun n => fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) (w n))
      g atTop (ball 0 s)) :
    TendstoUniformlyOn
      (fun n => fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) (w n))
      g atTop (closedBall 0 r) := by
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
  have hzero : Tendsto (fun n => Ψ (w n) 0) atTop (𝓝 (g 0)) :=
    hlocal.tendsto_at (mem_ball_self hs)
  obtain ⟨B, hB⟩ := (isBounded_range_of_tendsto _ hzero).exists_norm_le
  let M := max (4 * D.P * D.r ^ 2) (2 * D.Q * D.r)
  have hmajorant := (fanMajorant_uniform_local_bounds D.P D.Q D.A D.r
    D.P_pos.le D.Q_pos.le D.A_pos.le D.r_pos D.small).1
  apply holomorphic_uniform_convergence_of_local (fun n => Ψ (w n)) g D.r r s (M + B)
    hr hrD hs (fun n => (D.all_words (w n)).1.differentiableOn) hg _ hlocal
  intro n z hz
  have hcenter : Ψ (w n) 0 = (fanHalfCenter (fanWordIndex 0 (w n)), 0) :=
    (D.all_words (w n)).2.2.1
  have hb : ‖Ψ (w n) 0‖ ≤ B := hB _ (mem_range_self n)
  have he : ‖Ψ (w n) z - Ψ (w n) 0‖ ≤ M := by
    rw [hcenter]
    exact (hmajorant _ _ (D.all_words (w n)).2.1 z hz).2
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he hb)

