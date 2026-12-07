import Submission.P2M.Context_5f730711c3a34d6e9a5c6c475720022a
import Submission.Theorems.Thm_Geometry_Equichordal_norm_fderiv_sub_le_of_closedBall
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic
                                                                         
                                                   
                     

open Topology Filter Metric Set
open Geometry.Equichordal

theorem _root_.P2M_Sol_34d33c70ee034fb3968b6c5b90d4d0c8.solution
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f g : E → F} {x : E} {R δ C : ℝ}
    (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall x R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall x R))
    (hC : ∀ w ∈ Metric.closedBall x R, ‖f w - g w‖ ≤ C)
    (hCnonneg : 0 ≤ C) (k : ℕ) (hk : (k : ℝ) * δ ≤ R) :
    ∀ y ∈ Metric.closedBall x (R - (k : ℝ) * δ),
      ‖iteratedFDeriv ℂ k f y - iteratedFDeriv ℂ k g y‖ ≤
        C / δ ^ k := by
  induction k with
  | zero =>
      intro y hy
      have hy' : y ∈ Metric.closedBall x R := by simpa using hy
      calc
        ‖iteratedFDeriv ℂ 0 f y - iteratedFDeriv ℂ 0 g y‖ =
            ‖f y - g y‖ := by
          rw [← (continuousMultilinearCurryFin0 ℂ E F).norm_map]
          congr 1
        _ ≤ C := hC y hy'
        _ = C / δ ^ 0 := by simp
  | succ k ih =>
      intro y hy
      have hk' : (k : ℝ) * δ ≤ R := by
        have hkcast : (k : ℝ) ≤ (k.succ : ℕ) := by
          exact_mod_cast Nat.le_succ k
        calc
          (k : ℝ) * δ ≤ (k.succ : ℕ) * δ := by
            exact mul_le_mul_of_nonneg_right hkcast hδ.le
          _ ≤ R := hk
      have hclosedSubset : Metric.closedBall y δ ⊆
          Metric.closedBall x (R - (k : ℝ) * δ) := by
        intro w hw
        rw [Metric.mem_closedBall] at hw hy ⊢
        calc
          dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
          _ ≤ δ + (R - (k.succ : ℝ) * δ) :=
            add_le_add hw hy
          _ = R - (k : ℝ) * δ := by
            push_cast
            ring
      have hclosedSubsetR : Metric.closedBall y δ ⊆
          Metric.closedBall x R := by
        intro w hw
        have hw' := hclosedSubset hw
        rw [Metric.mem_closedBall] at hw' ⊢
        exact hw'.trans (sub_le_self R (mul_nonneg (Nat.cast_nonneg k) hδ.le))
      have hderiv := norm_fderiv_sub_le_of_closedBall hδ
        ((hf.iteratedFDeriv k).mono hclosedSubsetR)
        ((hg.iteratedFDeriv k).mono hclosedSubsetR)
        (fun w hw ↦ ih hk' w (hclosedSubset hw))
        (div_nonneg hCnonneg (pow_nonneg hδ.le k))
      calc
        ‖iteratedFDeriv ℂ k.succ f y -
            iteratedFDeriv ℂ k.succ g y‖ =
            ‖fderiv ℂ (iteratedFDeriv ℂ k f) y -
              fderiv ℂ (iteratedFDeriv ℂ k g) y‖ := by
          rw [show k.succ = k + 1 by omega,
            iteratedFDeriv_succ_eq_comp_left,
            iteratedFDeriv_succ_eq_comp_left]
          change ‖(continuousMultilinearCurryLeftEquiv ℂ
              (fun _ : Fin (k + 1) ↦ E) F).symm
                (fderiv ℂ (iteratedFDeriv ℂ k f) y) -
            (continuousMultilinearCurryLeftEquiv ℂ
              (fun _ : Fin (k + 1) ↦ E) F).symm
                (fderiv ℂ (iteratedFDeriv ℂ k g) y)‖ = _
          rw [← (continuousMultilinearCurryLeftEquiv ℂ
              (fun _ : Fin (k + 1) ↦ E) F).symm.map_sub,
            (continuousMultilinearCurryLeftEquiv ℂ
              (fun _ : Fin (k + 1) ↦ E) F).symm.norm_map]
        _ ≤ (C / δ ^ k) / δ := hderiv
        _ = C / δ ^ k.succ := by
          rw [pow_succ]
          field_simp


