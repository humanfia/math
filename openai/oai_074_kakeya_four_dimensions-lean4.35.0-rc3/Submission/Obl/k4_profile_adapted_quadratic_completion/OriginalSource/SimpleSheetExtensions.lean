import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SheetJetExtensions
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.CorePolynomials

/-! The actual simple polynomial equation supplies the fixed-degree first-jet extensions. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MvPolynomial Set Metric
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Lib.K4QuadraticSheets

noncomputable section

/-- No rational presentation remains as a caller premise: the ACTUAL simple quadratic
polynomial equation manufactures it, including the zero-hidden-curvature case. -/
theorem simple_polynomial_sheet_first_extensions (Q : MvPolynomial (Fin 4) ℂ)
    (hQ : Q.totalDegree ≤ 2) (F : ComplexBase → ℂ) (hF : ContDiffOn ℂ ⊤ F (ball 0 4))
    (hroot : ∀ z ∈ ball (0 : ComplexBase) 4, eval (Fin.snoc (fun i => z i) (F z)) Q = 0)
    (hsimple : ∀ z ∈ ball (0 : ComplexBase) 4,
      eval (Fin.snoc (fun i => z i) (F z)) (pderiv (3 : Fin 4) Q) ≠ 0)
    (f : Base → ℝ)
    (hreal : ∀ x ∈ ball (0 : Base) 4,
      F (WithLp.toLp 2 (fun i => (x i : ℂ))) = (f x : ℂ))
    (S : Poly) (hS : S.totalDegree ≤ 2) (lam : ℝ) (hlam : lam ≠ 0) :
    AlgebraicExtension 578 (fun x => eval (Fin.snoc (fun i => x i) (f x)) S / lam) ∧
      ∀ v : Base, AlgebraicExtension 578 (fun x => iteratedFDeriv ℝ 1
        (fun y => eval (Fin.snoc (fun i => y i) (f y)) S / lam) x (fun _ => v)) := by
  have hB : (zeroHidden (pderiv (3 : Fin 4) Q)).totalDegree ≤ 2 :=
    (zeroHidden_degree _).trans ((totalDegree_pderiv_le' Q _ (d := 1) hQ).trans (by norm_num))
  have hC : (zeroHidden Q).totalDegree ≤ 2 := (zeroHidden_degree Q).trans hQ
  apply simple_branch_quadratic_first_extensions (zeroHidden (pderiv (3 : Fin 4) Q))
    (zeroHidden Q) hB hC (qc Q / 2) F hF ?_ ?_ f hreal S hS lam hlam
  · intro z hz
    rw [eval_zeroHidden, eval_zeroHidden]
    have hv := eval_snoc_quadratic Q hQ (fun i => z i) (F z)
    change eval (Fin.snoc (fun i => z i) (F z)) Q =
      eval (Fin.snoc (fun i => z i) 0) Q +
        eval (Fin.snoc (fun i => z i) 0) (pderiv (3 : Fin 4) Q) * F z +
          qc Q / 2 * (F z) ^ 2 at hv
    exact hv.symm.trans (hroot z hz)
  · intro z hz
    rw [eval_zeroHidden]
    have hd := eval_snoc_pderiv Q hQ (fun i => z i) (F z)
    change eval (Fin.snoc (fun i => z i) (F z)) (pderiv (3 : Fin 4) Q) =
      eval (Fin.snoc (fun i => z i) 0) (pderiv (3 : Fin 4) Q) + qc Q * F z at hd
    have heq : 2 * (qc Q / 2) = qc Q := by ring
    rw [heq, ← hd]
    exact hsimple z hz

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
