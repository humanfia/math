import Submission.P2M.Context_207bc932d2f84cf7a1c26ee2f3bf79f8
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_zero_characteristic_limit
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_zero_iff_activeTrace_escape
import Mathlib.Tactic
                                                                                  
                                                                                          
                     

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_5e01ce85746e4562bf63c4c774caf667.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ w : List Bool,
        K ≤ (fanWordActiveTrace w).length → ∀ z : ℂ, ‖z‖ < r →
          ‖Ψ w z - (fanHalfCenter (fanWordIndex 0 w), 0)‖ < ε ∧
          ‖semiProjectivePoint (cfg.b : ℂ) (Ψ w z).1 (Ψ w z).2 -
            (fanHalfCenter (fanWordIndex 0 w), 0)‖ < ε := by
  classical
  dsimp only
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
  obtain ⟨r, C, hr, hrR, hrD, hC, hbound, hlimit⟩ :=
    boundaryFanData_zero_characteristic_limit cfg D R hR
  refine ⟨r, hr, hrR, hrD, ?_⟩
  intro ε hε
  by_contra h
  push_neg at h
  choose w hw z hz hbad using h
  have hm : Tendsto (fun n => (fanWordActiveTrace (w n)).length) atTop atTop :=
    tendsto_atTop_mono hw tendsto_id
  have hc : Tendsto (fun n => fanWordCharacteristic cfg.b (w n)) atTop (𝓝 0) :=
    ((fanWordCharacteristic_zero_iff_activeTrace_escape cfg.b cfg.b_pos cfg.b_lt_half).2 w).1.mpr hm
  obtain ⟨hsemi, hcart⟩ := hlimit w hc
  have hs := Metric.tendstoUniformlyOn_iff.mp hsemi ε hε
  have ht := Metric.tendstoUniformlyOn_iff.mp hcart ε hε
  obtain ⟨n, hn, hn'⟩ := (hs.and ht).exists
  have hzn : z n ∈ ball (0 : ℂ) r := by simpa using hz n
  have h₁ : ‖Ψ (w n) (z n) - (fanHalfCenter (fanWordIndex 0 (w n)), 0)‖ < ε := by
    simpa only [dist_zero_left] using hn (z n) hzn
  have h₂ : ‖semiProjectivePoint (cfg.b : ℂ) (Ψ (w n) (z n)).1 (Ψ (w n) (z n)).2 -
      (fanHalfCenter (fanWordIndex 0 (w n)), 0)‖ < ε := by
    simpa only [dist_zero_left] using hn' (z n) hzn
  exact (not_le_of_gt h₂) (hbad n h₁)

