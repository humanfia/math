import Submission.P2M.Context_f487b4ab8bd44d2fb4b7b420f1b0c13a
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_projective_finite_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_coordinates
import Mathlib.Tactic
                                                                   
                                                                                
                                                               
                     

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_251cdd8318034173b58e891187a57f90.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (x : DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hx : ‖T.parameter x‖ < D.r) :
    ∃ w : List Bool,
      T.phase x = affineToCP2 (semiProjectivePoint (cfg.b : ℂ)
        (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w (T.parameter x)).1
        (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w (T.parameter x)).2) := by
  classical
  induction x using Quotient.inductionOn with
  | h a =>
    rcases a with ⟨n, x⟩
    let z := T.parameter (⟦⟨n, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)
    have hm : (D.B.μ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt D.B.μ_mem.1
    have hz : (D.B.μ : ℂ)^n * z = (anchoredHistoryParameter x).val := by
      dsimp only [z]
      rw [T.parameter_formula, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hm), one_mul]
    obtain ⟨⟨e, he⟩, _, _⟩ := boundaryFanData_projective_finite_fiber cfg D n z hx
    have hterminal : x.val.2.val (Fin.last n) = affineToCP2 (D.B.Φs ((D.B.μ : ℂ)^n * z)) := by
      rw [hz]
      exact x.property
    let p : {p : CartesianProjectiveHistory (cfg.b : ℂ) n |
        p.val (Fin.last n) = affineToCP2 (D.B.Φs ((D.B.μ : ℂ)^n * z))} := ⟨x.val.2, hterminal⟩
    let w := e.symm p
    have hw : (e w).val = x.val.2 := congrArg Subtype.val (e.apply_symm_apply p)
    have hzero := he w (0 : Fin (n + 1))
    rw [hw] at hzero
    refine ⟨List.ofFn w, ?_⟩
    rw [T.phase_formula]
    change x.val.2.val 0 = _
    rw [hzero, (fanHistory_coordinates (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) n w z).2 0]
    simp only [Fin.val_zero, List.drop_zero, pow_zero, one_mul]
    rfl

