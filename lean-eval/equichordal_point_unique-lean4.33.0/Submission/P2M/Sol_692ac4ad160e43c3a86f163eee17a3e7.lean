import Submission.P2M.Context_463d87c55dc447ecb469e059ecf99940
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCurve_analytic_characteristic_bound
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCurve_characteristic_collapse
                                                           
                                                                                   
                                                                             

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_692ac4ad160e43c3a86f163eee17a3e7.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let ψ := boundaryFanSeed D.B
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧ 0 < C ∧
      (∀ w : List Bool, AnalyticOnNhd ℂ (Ψ w) (ball 0 r) ∧
        ∀ z : ℂ, ‖z‖ < r →
          ‖(Ψ w z).1 - fanHalfCenter (fanWordIndex 0 w)‖ ≤
            C * fanWordCharacteristic cfg.b w * ‖z‖ ^ 2 ∧
          ‖(Ψ w z).2‖ ≤ C * fanWordCharacteristic cfg.b w * ‖z‖) ∧
      ∀ w : ℕ → List Bool,
        Tendsto (fun n => fanWordCharacteristic cfg.b (w n)) atTop (𝓝 0) →
        TendstoUniformlyOn
          (fun n z => Ψ (w n) z - (fanHalfCenter (fanWordIndex 0 (w n)), 0))
          (fun _ => 0) atTop (ball (0 : ℂ) r) ∧
        TendstoUniformlyOn
          (fun n z => semiProjectivePoint (cfg.b : ℂ) (Ψ (w n) z).1 (Ψ (w n) z).2 -
            (fanHalfCenter (fanWordIndex 0 (w n)), 0))
          (fun _ => 0) atTop (ball (0 : ℂ) r) := by
  let ψ := boundaryFanSeed D.B
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
  obtain ⟨r, C, hr, hrs, hC, hwords⟩ := fanWordCurve_analytic_characteristic_bound
    cfg.b cfg.b_pos cfg.b_lt_half ψ D.seed_analytic D.seed_center
    (by rw [D.seed_deriv]) (min R D.r) (lt_min hR D.r_pos)
  have hrR : r < R := hrs.trans_le (min_le_left _ _)
  have hrD : r < D.r := hrs.trans_le (min_le_right _ _)
  refine ⟨r, C, hr, hrR, hrD, hC, ?_, ?_⟩
  · simpa only [← D.B.μ_eq] using hwords
  · intro w hc
    have hh := fanWordCurve_characteristic_collapse cfg.b cfg.b_pos cfg.b_lt_half ψ r C hr hC
      (fun v z hz => (hwords v).2 z hz) w hc
    simpa only [← D.B.μ_eq] using hh

