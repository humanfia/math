import Submission.P2M.Context_17059852886d43dd8eb6c010ee59328f
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryHistoryTubes
import Submission.Theorems.Thm_Geometry_Equichordal_finite_sections_covering
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_rescaled_parameter_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_analytic
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
                                                                
                                                                 
                                                                                         
                                                            
                                                                          
                                                                            

open Geometry.Equichordal Metric Set Topology

theorem _root_.P2M_Sol_7461b5aa434440e2a1840c83ab5834c3.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    (∃ e : ((Fin n → Bool) × ball (0 : ℂ) D.r) ≃ₜ BoundaryHistoryTube D n,
      (∀ w z, boundaryHistoryTubeParameter D n (e (w, z)) = z) ∧
      ∀ w z i, anchoredHistoryPhase (e (w, z)).val i =
        affineToCP2 (fanHistory (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w z.val i)) ∧
      IsProperMap (boundaryHistoryTubeParameter D n) ∧
      IsCoveringMap (boundaryHistoryTubeParameter D n) := by
  classical
  let : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  let : T2Space (BoundaryHistoryTube D n) :=
    inferInstanceAs (T2Space
      {x : BoundaryAnchoredHistory D n // ‖boundaryHistoryCoordinate D n x‖ < D.r})
  let B := ball (0 : ℂ) D.r
  let I := Fin n → Bool
  have hz (z : B) : ‖z.val‖ < D.r := by
    simpa only [B, mem_ball, dist_zero_right] using z.property
  choose E hE using fun z : B =>
    (boundaryAnchoredHistory_rescaled_parameter_fiber cfg D n z.val (hz z)).1
  have hμ : (D.B.μ : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne')
  have hp (w : I) (z : B) :
      boundaryHistoryCoordinate D n (E z w).val = z.val := by
    unfold boundaryHistoryCoordinate
    rw [(E z w).property]
    exact inv_mul_cancel_left₀ hμ z.val
  let s : I → B → BoundaryHistoryTube D n := fun w z =>
    ⟨(E z w).val, by rw [hp]; exact hz z⟩
  have hsparam (w : I) (z : B) : boundaryHistoryTubeParameter D n (s w z) = z :=
    Subtype.ext (hp w z)
  have hs (w : I) : Continuous (s w) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun z : B => (E z w).val)
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · apply continuous_induced_rng.mpr
      change Continuous (fun z : B => (anchoredHistoryParameter (E z w).val).val)
      have hh : (fun z : B => (anchoredHistoryParameter (E z w).val).val) =
          (fun z : B => (D.B.μ : ℂ) ^ n * z.val) :=
        funext fun z => (E z w).property
      rw [hh]
      exact continuous_const.mul continuous_subtype_val
    · apply continuous_induced_rng.mpr
      apply continuous_pi
      intro i
      change Continuous (fun z : B => anchoredHistoryPhase (E z w).val i)
      have hh : (fun z : B => anchoredHistoryPhase (E z w).val i) =
          (fun z : B => affineToCP2
            (fanHistory (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w z.val i)) :=
        funext fun z => hE z w i
      rw [hh]
      have hc : Continuous (fun z : B =>
          fanHistory (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w z.val) :=
        continuousOn_iff_continuous_domRestrict.mp
          (fanHistory_analytic (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) D.r
            D.B.μ_mem.1.le D.B.μ_mem.2.le (fun u => (D.all_words u).1) n w).continuousOn
      exact (cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous.comp
        ((continuous_apply i).comp hc)
  have hinj (z : B) : Function.Injective (fun w => s w z) := by
    intro v w hvw
    apply (E z).injective
    apply Subtype.ext
    exact congrArg (fun x : BoundaryHistoryTube D n => x.val) hvw
  have hfull (x : BoundaryHistoryTube D n) :
      ∃ w, s w (boundaryHistoryTubeParameter D n x) = x := by
    let z := boundaryHistoryTubeParameter D n x
    have hxp : (anchoredHistoryParameter x.val).val = (D.B.μ : ℂ) ^ n * z.val := by
      change _ = (D.B.μ : ℂ) ^ n *
        (((D.B.μ : ℂ) ^ n)⁻¹ * (anchoredHistoryParameter x.val).val)
      rw [mul_inv_cancel_left₀ hμ]
    let x' : {a : BoundaryAnchoredHistory D n |
        (anchoredHistoryParameter a).val = (D.B.μ : ℂ) ^ n * z.val} := ⟨x.val, hxp⟩
    refine ⟨(E z).symm x', ?_⟩
    apply Subtype.ext
    change (E z ((E z).symm x')).val = x.val
    exact congrArg (fun y => y.val) ((E z).apply_symm_apply x')
  have hpc : Continuous (boundaryHistoryTubeParameter D n) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : BoundaryHistoryTube D n => boundaryHistoryCoordinate D n x.val)
    unfold boundaryHistoryCoordinate
    exact continuous_const.mul (continuous_subtype_val.comp
      (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val : Continuous (fun x : BoundaryHistoryTube D n => x.val)))))
  obtain ⟨⟨e, he⟩, hproper, hcover⟩ :=
    finite_sections_covering (boundaryHistoryTubeParameter D n) hpc s hs hsparam hinj hfull
  refine ⟨⟨e, ?_, ?_⟩, hproper, hcover⟩
  · intro w z
    rw [he]
    exact hsparam w z
  · intro w z i
    rw [he]
    exact hE z w i

