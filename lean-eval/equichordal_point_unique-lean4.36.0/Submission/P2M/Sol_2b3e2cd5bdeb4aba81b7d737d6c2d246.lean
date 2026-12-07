import Submission.P2M.Context_af0947b40df342d3873e04ea3b3ba711
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_cartesianProjectiveArrow_target_localHomeomorph_affine
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_parameter_localHomeomorph
                                                                       
                                                                          
                                                                                               
                                                                                              

open Geometry.Equichordal Set Filter Topology Metric

theorem _root_.P2M_Sol_2b3e2cd5bdeb4aba81b7d737d6c2d246.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    IsOpen {H : BoundaryAnchoredHistory D n | H.IsOrdinary} ∧
    IsLocalHomeomorphOn
      (anchoredHistoryParameter : BoundaryAnchoredHistory D n → ball (0 : ℂ) D.r)
      {H : BoundaryAnchoredHistory D n | H.IsOrdinary} := by
  let S : Set (ℂ × ℂ) := {p | (p.1 - (cfg.b : ℂ)) ^ 2 + p.2 ^ 2 ≠ 0 ∧
    (p.1 + (cfg.b : ℂ)) ^ 2 + p.2 ^ 2 ≠ 0}
  have hS : IsOpen S := by
    show IsOpen ({p : ℂ × ℂ | (p.1 - (cfg.b : ℂ)) ^ 2 + p.2 ^ 2 ≠ 0} ∩
      {p : ℂ × ℂ | (p.1 + (cfg.b : ℂ)) ^ 2 + p.2 ^ 2 ≠ 0})
    apply IsOpen.inter
    · exact isOpen_ne.preimage (by fun_prop :
        Continuous (fun p : ℂ × ℂ => (p.1 - (cfg.b : ℂ)) ^ 2 + p.2 ^ 2))
    · exact isOpen_ne.preimage (by fun_prop :
        Continuous (fun p : ℂ × ℂ => (p.1 + (cfg.b : ℂ)) ^ 2 + p.2 ^ 2))
  have hphase (i : Fin (n + 1)) :
      Continuous (fun H : BoundaryAnchoredHistory D n => anchoredHistoryPhase H i) :=
    (continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hOrd : {H : BoundaryAnchoredHistory D n | H.IsOrdinary} =
      ⋂ i : Fin (n + 1), (fun H => anchoredHistoryPhase H i) ⁻¹' (affineToCP2 '' S) := by
    ext H
    constructor
    · intro h
      apply Set.mem_iInter.mpr
      intro i
      obtain ⟨p, he, hp, hq⟩ := h i
      exact ⟨p, ⟨hp, hq⟩, he.symm⟩
    · intro h i
      obtain ⟨p, ⟨hp, hq⟩, he⟩ := Set.mem_iInter.mp h i
      exact ⟨p, he.symm, hp, hq⟩
  refine ⟨?_, ?_⟩
  · rw [hOrd]
    exact isOpen_iInter_of_finite fun i =>
      ((cartesian_projective_affine_chart 0).1.isOpenMap S hS).preimage (hphase i)
  · have hΦ : Continuous (fun z : ball (0 : ℂ) D.r => D.B.Φs z.val) :=
      continuous_iff_continuousAt.mpr fun z =>
        (D.B.Φs_analytic z.val (ball_subset_ball D.r_lt_pair.le z.property)).continuousAt.comp
          continuous_subtype_val.continuousAt
    have hanchor : Continuous (boundaryHistoryAnchor D) :=
      (cartesian_projective_affine_chart 0).1.continuous.comp hΦ
    apply (anchored_projective_history_parameter_localHomeomorph (cfg.b : ℂ)
      (boundaryHistoryAnchor D) hanchor _
      (cartesianProjectiveArrow_target_localHomeomorph_affine (cfg.b : ℂ)) n).mono
    intro H hH i
    obtain ⟨p, hp, _, _⟩ := hH i.castSucc
    obtain ⟨q, hq, _, hqd⟩ := hH i.succ
    refine ⟨p, q, ?_, ?_⟩
    · exact Prod.ext hp hq
    · simpa only [affineDiscriminant, sub_neg_eq_add] using hqd

