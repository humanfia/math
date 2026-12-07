import Submission.P2M.Context_0cb212e70c214012a7698cb2c948b3f2
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_finite_horizontal_model
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_projective_model_exceptional_values
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_ordinary_parameter_localHomeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_isClosedMap_image_closed_discrete
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_proper_projections
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Tactic.FieldSimp
                                                                                        
                                                                                                    
                                                                                                   
                                                                          
                                                                                       
                                                                                  
                                                                          
                               

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_b3b481d1c47b4f229aed607d5e0c9dcf.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    let F := frontier {H : BoundaryAnchoredHistory D n | H.IsOrdinary}
    let q : BoundaryAnchoredHistory D n → ball (0 : ℂ) D.r := anchoredHistoryParameter
    IsDiscrete F ∧ IsClosed (q '' F) ∧ IsDiscrete (q '' F) ∧
      (∀ K : Set (BoundaryAnchoredHistory D n), IsCompact K → (K ∩ F).Finite) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ D.r ∧ ∀ H ∈ F, ε ≤ ‖(q H).val‖ := by
  classical
  let O := {H : BoundaryAnchoredHistory D n | H.IsOrdinary}
  let F := frontier O
  let q : BoundaryAnchoredHistory D n → ball (0 : ℂ) D.r := anchoredHistoryParameter
  obtain ⟨M, hMp, _, _, hMr, hlifts⟩ :=
    boundaryAnchoredHistory_finite_horizontal_model cfg D n
  let Z : Fin (n + 1) → Set M.carrier := fun i =>
    {x | anchoredHistoryPhase (M.history x) i ∈ cartesianProjectiveExceptionalLocus (cfg.b : ℂ)}
  let S : Set M.carrier := ⋃ i, Z i
  let E : Set (ball (0 : ℂ) D.r) := (q ∘ M.history) '' S
  obtain ⟨_, _, hSc, hSd, _, _, _, _, _, _, hEr, _⟩ :=
    boundaryAnchoredHistory_projective_model_exceptional_values cfg D n
      (q ∘ M.history) M.parameter_proper.isClosedMap M.parameter_open M.history
      (fun _ => rfl) hlifts
  have houtside (x : M.carrier) (hx : x ∉ S) : (M.history x).IsOrdinary := by
    intro i
    have hpi : anchoredHistoryPhase (M.history x) i ∉
        cartesianProjectiveExceptionalLocus (cfg.b : ℂ) := by
      intro hp
      exact hx (mem_iUnion.mpr ⟨i, hp⟩)
    obtain ⟨v, hv⟩ := (complexProjective_homogeneous_coordinates 2).2.1
      (anchoredHistoryPhase (M.history x) i)
    have hprod : v.val 2 * ((v.val 0 - (cfg.b : ℂ) * v.val 2) ^ 2 + v.val 1 ^ 2) *
        ((v.val 0 + (cfg.b : ℂ) * v.val 2) ^ 2 + v.val 1 ^ 2) ≠ 0 := by
      intro hh
      exact hpi ⟨v.val, v.property, hv, hh⟩
    have hz : v.val 2 ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).1
    have hl := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).2
    have hr := (mul_ne_zero_iff.mp hprod).2
    refine ⟨(v.val 0 / v.val 2, v.val 1 / v.val 2),
      hv.symm.trans ((cartesian_projective_affine_chart (cfg.b : ℂ)).2.1 v.val v.property hz),
      ?_, ?_⟩
    · have he : (v.val 0 / v.val 2 - (cfg.b : ℂ)) ^ 2 + (v.val 1 / v.val 2) ^ 2 =
          ((v.val 0 - (cfg.b : ℂ) * v.val 2) ^ 2 + v.val 1 ^ 2) / v.val 2 ^ 2 := by
        field_simp
      rw [he]
      exact div_ne_zero hl (pow_ne_zero _ hz)
    · have he : (v.val 0 / v.val 2 + (cfg.b : ℂ)) ^ 2 + (v.val 1 / v.val 2) ^ 2 =
          ((v.val 0 + (cfg.b : ℂ) * v.val 2) ^ 2 + v.val 1 ^ 2) / v.val 2 ^ 2 := by
        field_simp
      rw [he]
      exact div_ne_zero hr (pow_ne_zero _ hz)
  have hcover : F ⊆ M.history '' S := by
    intro H hH
    have hh : H ∈ closure O ∧ H ∉ O := by
      change H ∈ frontier {H : BoundaryAnchoredHistory D n | H.IsOrdinary} at hH
      rw [(boundaryAnchoredHistory_ordinary_parameter_localHomeomorph cfg D n).1.frontier_eq] at hH
      exact hH
    obtain ⟨x, rfl⟩ := hMr.symm ▸ hh.1
    refine ⟨x, ?_, rfl⟩
    exact Classical.byContradiction (fun hx => hh.2 (houtside x hx))
  have hFd : IsDiscrete F :=
    (isClosedMap_image_closed_discrete M.history hMp.isClosedMap S hSc hSd).2.mono hcover
  have hqc : IsClosedMap q := by
    have ha : Continuous (boundaryHistoryAnchor D) :=
      (cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous.comp
        ((D.B.Φs_analytic.mono (ball_subset_ball D.r_lt_pair.le)).continuousOn.domRestrict)
    exact (anchored_projective_history_proper_projections (cfg.b : ℂ)
      (boundaryHistoryAnchor D) ha n).1.isClosedMap
  have hqF := isClosedMap_image_closed_discrete q hqc F isClosed_frontier hFd
  refine ⟨hFd, hqF.1, hqF.2, fun K hK => ?_, ?_⟩
  · exact (hK.inter_right isClosed_frontier).finite (hFd.mono inter_subset_right)
  · obtain ⟨ε, hε, hεr, hεE⟩ := hEr
    refine ⟨ε, hε, hεr, fun H hH => ?_⟩
    apply le_of_not_gt
    intro hnorm
    obtain ⟨x, hx, rfl⟩ := hcover hH
    exact hεE (q (M.history x)) hnorm ⟨x, hx, rfl⟩

