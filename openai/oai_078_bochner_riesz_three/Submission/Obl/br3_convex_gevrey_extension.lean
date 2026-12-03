import Mathlib
import ChallengeDeps
import Submission.Obl.br3_convex_gevrey_extension.Positivity
import Submission.Obl.br3_convex_gevrey_extension.Bounds
set_option linter.unusedVariables false

/-!
# `Submission.br3_convex_gevrey_extension`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_convex_gevrey_extension`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_convex_gevrey_extension/`
belong to this obligation.
-/

theorem Submission.br3_convex_gevrey_extension : ∀ R : ℝ, 0 < R → ∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ) (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (c₀ c₁ A₀ : ℝ), 0 < c₀ ∧ 1 ≤ A₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ (∀ q : EuclideanSpace ℝ (Fin 2), HasGradientAt h (G q) q) ∧ (∀ q : EuclideanSpace ℝ (Fin 2), ‖q‖ ≤ R → h q = Real.sqrt (1 + ‖q‖ ^ 2)) ∧ (∀ (q u w : EuclideanSpace ℝ (Fin 2)), inner ℝ (fderiv ℝ G q u) w = inner ℝ u (fderiv ℝ G q w)) ∧ (∀ (q u : EuclideanSpace ℝ (Fin 2)), c₀ * ‖u‖ ^ 2 ≤ inner ℝ (fderiv ℝ G q u) u ∧ inner ℝ (fderiv ℝ G q u) u ≤ c₁ * ‖u‖ ^ 2) ∧ (∀ (j : ℕ) (q : EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ j (fderiv ℝ G) q‖ ≤ A₀ ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3) := by
  intro R hR
  obtain ⟨c₀, hc₀, hcoercive⟩ :=
    Submission.Obl.br3_convex_gevrey_extension.field_coercive R
  obtain ⟨A, hA, hgevrey⟩ :=
    Submission.Obl.br3_convex_gevrey_extension.field_hessian_gevrey R
  refine ⟨Submission.Obl.br3_convex_gevrey_extension.phase R,
    Submission.Obl.br3_convex_gevrey_extension.field R, c₀, A, A,
    hc₀, hA, Submission.Obl.br3_convex_gevrey_extension.field_contDiff R,
    Submission.Obl.br3_convex_gevrey_extension.phase_gradient R,
    fun q hq => Submission.Obl.br3_convex_gevrey_extension.phase_eq_sqrt R hR hq,
    Submission.Obl.br3_convex_gevrey_extension.hessian_symmetric R, ?_, hgevrey⟩
  intro q u
  refine ⟨hcoercive q u, ?_⟩
  have hb : ‖fderiv ℝ (Submission.Obl.br3_convex_gevrey_extension.field R) q‖ ≤ A := by
    simpa using hgevrey 0 q
  calc
    inner ℝ (fderiv ℝ (Submission.Obl.br3_convex_gevrey_extension.field R) q u) u ≤
        ‖fderiv ℝ (Submission.Obl.br3_convex_gevrey_extension.field R) q u‖ * ‖u‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ (‖fderiv ℝ (Submission.Obl.br3_convex_gevrey_extension.field R) q‖ * ‖u‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (A * ‖u‖) * ‖u‖ := by gcongr
    _ = A * ‖u‖ ^ 2 := by ring
