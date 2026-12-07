import Submission.P2M.Context_468ef8cb8a14495c93a49e091468e043
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_rescaled_parameter_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_fan_half_integer_center_bounds
                                                                                         
                                                               
                                                                       

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_511f70bf4adc4eebac885fbccb0f748c.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (H : BoundaryAnchoredHistory D n)
    (hH : (anchoredHistoryParameter H).val = 0) :
    ∀ i : Fin (n + 1), ∃ k : ℤ,
      anchoredHistoryPhase H i = affineToCP2 (fanHalfCenter k, 0) ∧
      1 / 2 - cfg.b ≤ ‖fanHalfCenter k - (cfg.b : ℂ)‖ ∧
      1 / 2 - cfg.b ≤ ‖fanHalfCenter k + (cfg.b : ℂ)‖ := by
  obtain ⟨⟨e, he⟩, _, _⟩ := boundaryAnchoredHistory_rescaled_parameter_fiber
    cfg D n 0 (by simpa using D.r_pos)
  have hHS : H ∈ {x : BoundaryAnchoredHistory D n |
      (anchoredHistoryParameter x).val = (D.B.μ : ℂ) ^ n * 0} := by
    simpa only [mem_ofPred_eq, mul_zero] using hH
  let w : Fin n → Bool := e.symm ⟨H, hHS⟩
  have hew : e w = ⟨H, hHS⟩ := e.apply_symm_apply _
  intro i
  let u := (List.ofFn w).drop i.val
  let k := fanWordIndex 0 u
  have hphase := he w i
  rw [hew] at hphase
  have hcoords := (fanHistory_coordinates (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    n w 0).2 i
  have hcenter := (D.all_words u).2.2.1
  have hcenterPhase : fanHistory (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w 0 i =
      (fanHalfCenter k, 0) := by
    rw [hcoords, mul_zero]
    change semiProjectivePoint (cfg.b : ℂ)
      (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) u 0).1
      (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) u 0).2 = _
    rw [hcenter]
    simp [semiProjectivePoint, k]
  obtain ⟨_, _, hminus, hplus, _, _⟩ :=
    fan_half_integer_center_bounds cfg.b cfg.b_pos cfg.b_lt_half k
  exact ⟨k, hphase.trans (congrArg affineToCP2 hcenterPhase), hminus, hplus⟩

