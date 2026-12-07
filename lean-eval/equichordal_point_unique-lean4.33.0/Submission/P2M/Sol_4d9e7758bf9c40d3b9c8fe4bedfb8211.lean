import Submission.P2M.Context_b01c74a61ea64dec80e570ac9f9591df
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_principal_tail_deletion
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_core_principal_history_extension
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCore_principal_append_classification
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_projective_finite_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_iterate_stage_formula
                                                                                      
                     
                                                                                         
                                                                                    
                                                                                
                                                               
                                                                                    

open Geometry.Equichordal Set Metric Function

private theorem pow_small {cfg : GeneralizedConfig} (D : BoundaryFanData cfg) (n : ℕ) (z : ℂ) :
    ‖(D.B.μ : ℂ)^n * z‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos D.B.μ_mem.1]
  exact mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ D.B.μ_mem.1.le D.B.μ_mem.2.le)

private theorem core_stage (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (r : ℝ) (hrD : r < D.r)
    (hcore : ∀ w z, ‖z‖ < r →
      boundaryFanPhase D w z = boundaryFanPhase D (fanWordCore w) z)
    (n : ℕ) (w : List Bool) (hlen : w.length = n)
    (H : BoundaryAnchoredHistory D n) (z : ℂ) (hz : ‖z‖ < r)
    (hp : (anchoredHistoryParameter H).val = (D.B.μ : ℂ)^n * z)
    (hi : ∀ i : Fin (n + 1), anchoredHistoryPhase H i =
      affineToCP2 (boundaryFanPhase D (w.drop i.val) ((D.B.μ : ℂ)^i.val * z))) :
    (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition) ∈
      range (fun G : BoundaryAnchoredHistory D (fanWordCore w).length =>
        (⟦⟨(fanWordCore w).length, G⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) := by
  obtain ⟨k, hw⟩ := fanWordCore_principal_append_classification.1 w
  generalize hc : fanWordCore w = c at hw ⊢
  subst w
  simp only [List.length_append, List.length_replicate] at hlen
  subst n
  let z₀ : ball (0 : ℂ) D.r := ⟨(D.B.μ : ℂ)^c.length * z,
    by simpa only [mem_ball, dist_zero_right] using (pow_small D c.length z).trans_lt (hz.trans hrD)⟩
  have hscale := (rawBoundaryTrajectory_iterate_stage_formula cfg D T).2.2.2
  have hp' : anchoredHistoryParameter H = (boundaryHistoryScale D)^[k] z₀ := by
    apply Subtype.ext
    erw [hp, hscale]
    dsimp only [z₀]
    rw [pow_add]
    ring
  have htail : ∀ i : Fin (k + 1),
      anchoredHistoryPhase H ⟨c.length + i.val, by omega⟩ =
        boundaryHistoryAnchor D ((boundaryHistoryScale D)^[i.val] z₀) := by
    intro i
    erw [hi]
    have hd : (c ++ List.replicate k false).drop (c.length + i.val) =
        List.replicate (k - i.val) false := by simp
    rw [hd, hcore _ _ ((pow_small D _ z).trans_lt hz)]
    have hnil : fanWordCore (List.replicate (k - i.val) false) = [] := by
      simp [fanWordCore, List.rdropWhile_eq_nil_iff]
    rw [hnil]
    change affineToCP2 (semiProjectivePoint _ (boundaryFanSeed D.B _).1
      (boundaryFanSeed D.B _).2) = _
    rw [D.seed_phase _ (by simpa only [mem_ball, dist_zero_right] using
      (pow_small D _ z).trans_lt (hz.trans hrD))]
    change affineToCP2 (D.B.Φs _) = affineToCP2 (D.B.Φs _)
    congr 2
    rw [hscale]
    dsimp only [z₀]
    rw [pow_add]
    ring
  obtain ⟨G, _, _, hG⟩ := rawBoundaryTrajectory_principal_tail_deletion cfg D T c.length k H z₀ hp' htail
  exact ⟨G, hG.symm⟩

theorem _root_.P2M_Sol_4d9e7758bf9c40d3b9c8fe4bedfb8211.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ x : DirectLimit (BoundaryAnchoredHistory D) T.transition,
        ‖T.parameter x‖ < r → ∃ w : List Bool,
          fanWordCore w = w ∧
          T.phase x = affineToCP2 (boundaryFanPhase D w (T.parameter x)) ∧
          x ∈ range (fun H : BoundaryAnchoredHistory D w.length =>
            (⟦⟨w.length, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) := by
  obtain ⟨r, hr, hrR, hrD, hcore, _⟩ :=
    boundaryFanData_core_principal_history_extension cfg D R hR
  refine ⟨r, hr, hrR, hrD, ?_⟩
  intro x hx
  induction x using Quotient.inductionOn with
  | h a =>
    rcases a with ⟨n, H⟩
    let z := T.parameter (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)
    have hm : (D.B.μ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt D.B.μ_mem.1
    have hp : (anchoredHistoryParameter H).val = (D.B.μ : ℂ)^n * z := by
      dsimp only [z]
      rw [T.parameter_formula, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hm), one_mul]
    obtain ⟨⟨e, he⟩, _, _⟩ := boundaryFanData_projective_finite_fiber cfg D n z (hx.trans hrD)
    let p : {p : CartesianProjectiveHistory (cfg.b : ℂ) n |
        p.val (Fin.last n) = affineToCP2 (D.B.Φs ((D.B.μ : ℂ)^n * z))} :=
      ⟨H.val.2, by rw [← hp]; exact H.property⟩
    let v := e.symm p
    have hv : (e v).val = H.val.2 := congrArg Subtype.val (e.apply_symm_apply p)
    have hi : ∀ i : Fin (n + 1), anchoredHistoryPhase H i =
        affineToCP2 (boundaryFanPhase D ((List.ofFn v).drop i.val)
          ((D.B.μ : ℂ)^i.val * z)) := by
      intro i
      have hh := he v i
      rw [hv, (fanHistory_coordinates (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) n v z).2 i] at hh
      exact hh
    have hstage := core_stage cfg D T r hrD hcore n (List.ofFn v)
      List.length_ofFn H z hx hp hi
    refine ⟨fanWordCore (List.ofFn v), fanWordCore_principal_append_classification.2.2.1 _, ?_, ?_⟩
    · rw [T.phase_formula]
      have hi0 := hi 0
      simp only [Fin.val_zero, List.drop_zero, pow_zero, one_mul] at hi0
      rw [hi0, hcore _ z hx]
    · exact hstage

