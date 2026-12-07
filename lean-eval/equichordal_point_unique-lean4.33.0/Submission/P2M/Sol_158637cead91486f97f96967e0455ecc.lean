import Submission.P2M.Context_a160b702a71a45e688b8261f966b8e9f
import Submission.Theorems.Thm_Geometry_Equichordal_proper_open_model_connected_confinement
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_proper_projections
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Bounded
                                                                                
                                                                                       
                                                                          
                                                                   
                                            
                                            

open Geometry.Equichordal Set Topology Filter Metric Function

theorem _root_.P2M_Sol_158637cead91486f97f96967e0455ecc.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (A : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hA : IsPreconnected A) (hbound : Bornology.IsBounded (T.parameter '' A)) :
    ∃ n : ℕ, A ⊆ range (fun H : BoundaryAnchoredHistory D n =>
      (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) ∧
      IsCompact (closure A) := by
  let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
  have : T2Space W := T.hausdorff
  let e := fun (n : ℕ) (H : BoundaryAnchoredHistory D n) => (⟦⟨n, H⟩⟧ : W)
  obtain rfl | ⟨a, ha⟩ := A.eq_empty_or_nonempty
  · exact ⟨0, empty_subset _, by simp⟩
  obtain ⟨k, H, rfl⟩ := DirectLimit.exists_eq_mk T.transition a
  obtain ⟨R, hR⟩ := hbound.exists_norm_le
  have hlim : Tendsto (fun n : ℕ => D.B.μ ^ n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one D.B.μ_mem.1.le
      D.B.μ_mem.2).mul_const R
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds D.r_pos))
  let n := max k N
  have hn : D.B.μ ^ n * R < D.r := hN n (le_max_right _ _)
  let q : W → ℂ := fun w => (D.B.μ : ℂ)^n * T.parameter w
  have hμ : (D.B.μ : ℂ)^n ≠ 0 := pow_ne_zero _ (by
    exact_mod_cast D.B.μ_mem.1.ne')
  have hformula : ∀ H : BoundaryAnchoredHistory D n,
      q (e n H) = (anchoredHistoryParameter H).val := by
    intro H
    dsimp [q, e]
    rw [T.parameter_formula, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
  have heU : ∀ H : BoundaryAnchoredHistory D n, q (e n H) ∈ ball (0 : ℂ) D.r := by
    intro H
    rw [hformula]
    exact (anchoredHistoryParameter H).property
  have hanchor : Continuous (boundaryHistoryAnchor D) := by
    apply (cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous.comp
    exact (D.B.Φs_analytic.continuousOn.mono
      (ball_subset_ball D.r_lt_pair.le)).domRestrict
  have hp : IsProperMap (fun H : BoundaryAnchoredHistory D n =>
      (⟨q (e n H), heU H⟩ : ball (0 : ℂ) D.r)) := by
    have hfun : (fun H : BoundaryAnchoredHistory D n =>
        (⟨q (e n H), heU H⟩ : ball (0 : ℂ) D.r)) = anchoredHistoryParameter := by
      funext H
      exact Subtype.ext (hformula H)
    rw [hfun]
    exact (anchored_projective_history_proper_projections (cfg.b : ℂ)
      (boundaryHistoryAnchor D) hanchor n).1
  have hAU : A ⊆ q ⁻¹' ball (0 : ℂ) D.r := by
    intro w hw
    change q w ∈ ball (0 : ℂ) D.r
    rw [mem_ball, dist_zero_right]
    dsimp [q]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos D.B.μ_mem.1]
    exact (mul_le_mul_of_nonneg_left (hR _ ⟨w, hw, rfl⟩)
      (pow_nonneg D.B.μ_mem.1.le n)).trans_lt hn
  have hmeet : (A ∩ range (e n)).Nonempty := by
    refine ⟨e k H, ha, T.transition k n (le_max_left _ _) H, ?_⟩
    exact DirectLimit.mk_apply k n H (le_max_left _ _)
  have hsub := (proper_open_model_connected_confinement q (T.parameter_continuous.const_mul _) _ isOpen_ball
    (e n) (T.stage_open n).continuous (T.stage_open n).isOpen_range heU hp).2
      A hA hAU hmeet |>.1
  exact ⟨n, hsub, (T.stage_precompact n).of_isClosed_subset isClosed_closure
    (closure_mono hsub)⟩

