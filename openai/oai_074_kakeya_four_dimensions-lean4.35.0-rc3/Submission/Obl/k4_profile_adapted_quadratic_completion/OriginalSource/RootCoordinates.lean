import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.RootCovariance
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuarterCoreRows

/-!
# Native class windows have the same global center

Only base coordinates were changed, and the class equation was not scaled. Returning from
any original-packet native core therefore gives exactly the same signed class root/vertex
formula in the ORIGINAL physical base variables.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MvPolynomial Set
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

noncomputable section

/-- Exact equality at EVERY original incidence; no class membership is required. -/
theorem quarter_class_graph_eq_global {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (P : Poly) (hP : P.totalDegree ≤ 2) (c : Base) {r : ℝ} (hr : 0 < r)
    (z : Incidence) (positive : Bool) :
    let x := quarterNativePoint p b hQ hκ c r z
    realRootGraph (corePolynomial (unitNativeTest p b 1 P) (fun i => c i) (4 * r))
        positive (fun i => x i) =
      realRootGraph P positive (Fin.init (point z.1 z.2)) := by
  let x := quarterNativePoint p b hQ hκ c r z
  have hunit : c + (4 * r) • x = unitBasePoint p b hQ hκ z :=
    nativeCoreCoordinates_inverse c hr.ne' _
  apply realRootGraph_eq_of_hidden_values _ _
    ((corePolynomial_degree _ _ _).trans ((unitNativeTest_degree _ _ _ _).trans hP)) hP
  intro w
  rw [eval_corePolynomial]
  change eval (Fin.snoc (fun i => (c + (4 * r) • x) i) w) (unitNativeTest p b 1 P) = _
  rw [hunit]
  change eval (Fin.snoc (originalUnitBaseEncoding p b hQ hκ (basePoint z)) w)
    (unitNativeTest p b 1 P) = _
  rw [eval_unitNativeTest_at_original, inv_one, one_mul]
  apply congrArg (fun y : Fin 4 → ℝ => eval y P)
  ext i
  fin_cases i <;> rfl

/-- Subtracting the class intercept commutes with both exact coordinate changes. -/
theorem quarter_intercept_graph_eq_global {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (P : Poly) (hP : P.totalDegree ≤ 2) (c : Base) {r : ℝ} (hr : 0 < r)
    (offset : ℝ) (z : Incidence) (positive : Bool) :
    let x := quarterNativePoint p b hQ hκ c r z
    realRootGraph (corePolynomial (unitNativeTest p b 1 P) (fun i => c i) (4 * r) - C offset)
        positive (fun i => x i) =
      realRootGraph (P - C offset) positive (Fin.init (point z.1 z.2)) := by
  have hshift : corePolynomial (unitNativeTest p b 1 (P - C offset))
      (fun i => c i) (4 * r) =
      corePolynomial (unitNativeTest p b 1 P) (fun i => c i) (4 * r) - C offset := by
    simp [corePolynomial, unitNativeTest]
  have hh := quarter_class_graph_eq_global p b hQ hκ (P - C offset)
    ((totalDegree_sub _ _).trans (max_le hP (by simp))) c hr z positive
  simpa only [hshift] using hh

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
