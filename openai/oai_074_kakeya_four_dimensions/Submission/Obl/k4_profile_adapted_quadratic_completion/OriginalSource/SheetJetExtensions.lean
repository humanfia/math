import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Interface
import Submission.Obl.k4_physical_parent_potential_candidates.Analytic.QuadraticBranchExtensions

/-!
# First-jet algebraic extensions of actual quadratic sheet signals

The accepted rational square-root jet construction supplies the FIRST derivatives needed
for the pair-level critical cut, as well as the scalar signal itself. The degree is fixed
before every polynomial coefficient, core, intercept, or direction.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MvPolynomial Set Metric
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic

noncomputable section

/-- A simple quadratic branch and any genuine quadratic signal have algebraic real
extensions for their value and every FIRST directional derivative, at one fixed degree. -/
theorem simple_branch_quadratic_first_extensions
    (B C₀ : MvPolynomial (Fin 3) ℂ) (hB : B.totalDegree ≤ 2) (hC : C₀.totalDegree ≤ 2)
    (a : ℂ) (F : ComplexBase → ℂ) (hF : ContDiffOn ℂ ⊤ F (ball 0 4))
    (hroot : ∀ z ∈ ball (0 : ComplexBase) 4,
      eval (fun i => z i) C₀ + eval (fun i => z i) B * F z + a * (F z) ^ 2 = 0)
    (hsimple : ∀ z ∈ ball (0 : ComplexBase) 4, eval (fun i => z i) B + 2 * a * F z ≠ 0)
    (f : Base → ℝ)
    (hreal : ∀ x ∈ ball (0 : Base) 4, F (DenseJet.realSlice x) = (f x : ℂ))
    (S : Poly) (hS : S.totalDegree ≤ 2) (lam : ℝ) (hlam : lam ≠ 0) :
    AlgebraicExtension 578 (fun x => eval (Fin.snoc (fun i => x i) (f x)) S / lam) ∧
      ∀ v : Base, AlgebraicExtension 578 (fun x => iteratedFDeriv ℝ 1
        (fun y => eval (Fin.snoc (fun i => y i) (f y)) S / lam) x (fun _ => v)) := by
  obtain ⟨Δ, U, V, W, hΔne, hWne, hΔ, hU, hV, hW, hdata⟩ :=
    presentation_of_simple_quadratic_branch 2 B C₀ hB hC a (ball 0 4)
      (by simp) F hroot hsimple
  let s : ComplexBase → ℂ := fun z => eval (fun i => z i) B + 2 * a * F z
  have hBsm : ContDiffOn ℂ ⊤ (fun z : ComplexBase => eval (fun i => z i) B) (ball 0 4) := by
    apply Submission.Obl.k4_quadratic_sheet_continuation.contDiffOn_polynomial_eval
    intro i
    fun_prop
  have hs : DifferentiableOn ℂ s (ball 0 4) :=
    (hBsm.add ((contDiffOn_const : ContDiffOn ℂ ⊤
      (fun _ : ComplexBase => 2 * a) (ball 0 4)).mul hF)).differentiableOn (by simp)
  have hjet := hasRealExtension_quadratic_residual_jet 6 (by norm_num) Δ U V W
    hΔ hU hV hW hΔne hWne s F hs hF
    (fun z hz => (hdata z hz).1) (fun z hz => (hdata z hz).2.1) f hreal S hS lam hlam
  constructor
  · have hh := (hjet 0 0).mono_degree (show 8 * (3 ^ 0 * (4 * 6)) + 2 ≤ 578 by norm_num)
    have hh' : HasRealExtension 578
        (fun x => eval (Fin.snoc (fun i => x i) (f x)) S / lam) := by
      simpa only [iteratedFDeriv_zero_apply] using hh
    exact hh' 
  · intro v
    exact (hjet v 1).mono_degree (by norm_num)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
