import Submission.P2M.Context_e9eeb69690154b32a699e40996174cf0
import Submission.Theorems.Thm_Geometry_Equichordal_primitive_map_homeomorph_over_parameter_locus
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_ordinary_parameter_localHomeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_zero_parameter_axial_phases
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_rescaled_parameter_fiber
                                                                                      
                                                                                                   
                                                                                            
                                                                                         

open Geometry.Equichordal Set Filter Topology Metric Function

theorem _root_.P2M_Sol_93e7e55466fe452aa47eeca732a734e4.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    {X : Type*} [TopologicalSpace X]
    (p : X → BoundaryAnchoredHistory D n) (hp : Continuous p)
    (hopen : IsOpenMap (fun x => anchoredHistoryParameter (p x)))
    (hsep : Injective (pointedImageGerm p))
    (hcover : ∀ H : BoundaryAnchoredHistory D n, H.IsOrdinary → ∃ x, p x = H) :
    IsLocalHomeomorphOn p {x | (p x).IsOrdinary} ∧
    IsLocalHomeomorphOn (fun x => anchoredHistoryParameter (p x))
      {x | (p x).IsOrdinary} ∧
    IsLocalHomeomorphOn (fun x => anchoredHistoryParameter (p x))
      {x | (anchoredHistoryParameter (p x)).val = 0} ∧
    InjOn p {x | (p x).IsOrdinary} ∧
    (∃ e : {x : X | (p x).IsOrdinary} ≃ₜ
        {H : BoundaryAnchoredHistory D n | H.IsOrdinary},
      ∀ x, (e x).val = p x.val) ∧
    (∀ H : BoundaryAnchoredHistory D n, H.IsOrdinary → ∃! x, p x = H) ∧
    {x : X | (anchoredHistoryParameter (p x)).val = 0}.Finite ∧
    {x : X | (anchoredHistoryParameter (p x)).val = 0}.ncard = 2 ^ n := by
  have hOrd := boundaryAnchoredHistory_ordinary_parameter_localHomeomorph cfg D n
  obtain ⟨hpl, hql, hpinj, he⟩ := primitive_map_homeomorph_over_parameter_locus
    p anchoredHistoryParameter hp hopen hsep _ hOrd.1 hOrd.2
    (fun _ h => hcover _ h)
  have hzero (H : BoundaryAnchoredHistory D n)
      (hH : (anchoredHistoryParameter H).val = 0) : H.IsOrdinary := by
    intro i
    obtain ⟨k, hk, hm, hp⟩ :=
      boundaryAnchoredHistory_zero_parameter_axial_phases cfg D n H hH i
    have hδ : 0 < (1 / 2 : ℝ) - cfg.b := sub_pos.mpr cfg.b_lt_half
    refine ⟨(fanHalfCenter k, 0), hk, ?_, ?_⟩
    · simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, ne_eq, sq_eq_zero_iff]
        using norm_pos_iff.mp (hδ.trans_le hm)
    · simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, ne_eq, sq_eq_zero_iff]
        using norm_pos_iff.mp (hδ.trans_le hp)
  have hb : BijOn p {x : X | (anchoredHistoryParameter (p x)).val = 0}
      {H : BoundaryAnchoredHistory D n | (anchoredHistoryParameter H).val = 0} := by
    refine ⟨fun _ hx => hx, ?_, ?_⟩
    · intro x hx y hy hxy
      exact hpinj (hzero _ hx) (hzero _ hy) hxy
    · intro H hH
      obtain ⟨x, hx⟩ := hcover H (hzero H hH)
      refine ⟨x, ?_, hx⟩
      change (anchoredHistoryParameter (p x)).val = 0
      rw [hx]
      exact hH
  have hraw := boundaryAnchoredHistory_rescaled_parameter_fiber cfg D n 0
    (by simpa only [norm_zero] using D.r_pos)
  have hfin : {H : BoundaryAnchoredHistory D n |
      (anchoredHistoryParameter H).val = 0}.Finite := by
    simpa only [mul_zero] using hraw.2.1
  have hcard : {H : BoundaryAnchoredHistory D n |
      (anchoredHistoryParameter H).val = 0}.ncard = 2 ^ n := by
    simpa only [mul_zero] using hraw.2.2
  refine ⟨hpl, hql, hql.mono (fun x hx => hzero (p x) hx), hpinj, he, ?_,
    hb.finite_iff_finite.mpr hfin, hb.ncard_eq.trans hcard⟩
  intro H hH
  obtain ⟨x, hx⟩ := hcover H hH
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact hpinj (show (p y).IsOrdinary from hy.symm ▸ hH)
    (show (p x).IsOrdinary from hx.symm ▸ hH) (hy.trans hx.symm)

