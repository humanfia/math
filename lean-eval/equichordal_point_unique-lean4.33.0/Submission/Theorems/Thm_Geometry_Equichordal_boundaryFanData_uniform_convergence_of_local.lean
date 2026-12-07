import Submission.P2M.Sol_7fe7d9b69f4a459dafa7b2e3117bebb9
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Mathlib.Topology.UniformSpace.UniformConvergence

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_uniform_convergence_of_local (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (w : ℕ → List Bool) (g : ℂ → ℂ × ℂ) (r s : ℝ)
    (hr : 0 < r) (hrD : r < D.r) (hs : 0 < s)
    (hg : AnalyticOnNhd ℂ g (ball 0 D.r))
    (hlocal : TendstoUniformlyOn
      (fun n => fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) (w n))
      g atTop (ball 0 s)) :
    TendstoUniformlyOn
      (fun n => fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) (w n))
      g atTop (closedBall 0 r) := by
  first
    | (revert cfg D w g r s hr hrD hs hg hlocal; exact @_root_.P2M_Sol_7fe7d9b69f4a459dafa7b2e3117bebb9.solution)
    | (revert cfg D w g r s hr hrD hs hg hlocal; exact no_implicit_lambda% _root_.P2M_Sol_7fe7d9b69f4a459dafa7b2e3117bebb9.solution)
    | (revert cfg D w g r s hr hrD hs hg hlocal; exact _root_.P2M_Sol_7fe7d9b69f4a459dafa7b2e3117bebb9.solution)
    | (apply _root_.P2M_Sol_7fe7d9b69f4a459dafa7b2e3117bebb9.solution <;> assumption)
    | exact _root_.P2M_Sol_7fe7d9b69f4a459dafa7b2e3117bebb9.solution
    | (intros; apply _root_.P2M_Sol_7fe7d9b69f4a459dafa7b2e3117bebb9.solution <;> assumption)
