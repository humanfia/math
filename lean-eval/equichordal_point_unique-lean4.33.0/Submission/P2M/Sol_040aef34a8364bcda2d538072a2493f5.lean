import Submission.P2M.Context_113b8ee0c76e4f81bbe826326db42f22
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_boundary_koenigs_pair
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryKoenigsPair_fan_seed
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_exists_common_disk
import Mathlib.Tactic
                                                           
                                                                         
                                                                     
                                                                   
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal Filter Topology Metric Set

theorem _root_.P2M_Sol_040aef34a8364bcda2d538072a2493f5.solution (cfg : GeneralizedConfig) (R : ℝ) (hR : 0 < R) :
    ∃ D : BoundaryFanData cfg, D.r < R := by
  obtain ⟨B⟩ := normalized_boundary_koenigs_pair cfg
  obtain ⟨ha, hzero, hderiv, hphaseGerm⟩ :=
    boundaryKoenigsPair_fan_seed (frontier cfg.K) cfg.b cfg.b_pos cfg.b_lt_half B
  let ψ := boundaryFanSeed B
  obtain ⟨δ, hδ, hphaseBall⟩ := Metric.mem_nhds_iff.mp hphaseGerm
  have hcap : 0 < min R (min B.ε δ) := lt_min hR (lt_min B.ε_pos hδ)
  have hx : (deriv ψ 0).1 = 0 := congrArg Prod.fst hderiv
  obtain ⟨P, Q, A, r, hP, hQ, hA, hr, hrcap, hsmall, H⟩ :=
    fanWord_exists_common_disk cfg.b cfg.b_pos cfg.b_lt_half 0 ψ
      (min R (min B.ε δ)) hcap ha hzero hx
  have hrR : r < R := hrcap.trans_le (min_le_left _ _)
  have hrB : r < B.ε := hrcap.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ : r < δ := hrcap.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hphase : ∀ z ∈ ball (0 : ℂ) r,
      semiProjectivePoint (cfg.b : ℂ) (ψ z).1 (ψ z).2 = B.Φs z := by
    intro z hz
    exact hphaseBall ((ball_subset_ball hrδ.le) hz)
  have hinj : InjOn ψ (ball (0 : ℂ) r) := by
    intro z hz w hw hzw
    apply B.Φs_injective ((ball_subset_ball hrB.le) hz) ((ball_subset_ball hrB.le) hw)
    rw [← hphase z hz, ← hphase w hw, hzw]
  have hreal : ∀ t : ℝ, ‖(t : ℂ)‖ < r → ∃ p ∈ frontier cfg.K,
      semiProjectivePoint (cfg.b : ℂ) (ψ (t : ℂ)).1 (ψ (t : ℂ)).2 = complexifyPoint p := by
    intro t ht
    have htball : (t : ℂ) ∈ ball (0 : ℂ) r := by simpa only [mem_ball, dist_zero_right] using ht
    obtain ⟨p, hp, hΦp⟩ := B.Φs_real_boundary t ((ball_subset_ball hrB.le) htball)
    exact ⟨p, hp, (hphase (t : ℂ) htball).trans hΦp⟩
  let D : BoundaryFanData cfg :=
    { B := B
      P := P
      Q := Q
      A := A
      r := r
      P_pos := hP
      Q_pos := hQ
      A_pos := hA
      r_pos := hr
      r_lt_pair := hrB
      small := hsmall
      seed_analytic := ha
      seed_center := hzero
      seed_deriv := hderiv
      seed_phase := hphase
      seed_injective := hinj
      seed_real := hreal
      all_words := by
        intro w
        simpa only [B.μ_eq] using H w }
  exact ⟨D, hrR⟩

