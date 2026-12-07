import Submission.P2M.Sol_73521fb3c94c4e2ab0b877560ab6ba74
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fan_rational_majorant_bounds (μ P Q A d t : ℝ)
    (hμ : 0 < μ) (hμ1 : μ < 1) (hP : 0 < P) (hQ : 0 < Q)
    (hA : 0 < A) (hd : 0 < d) (ht : 0 ≤ t)
    (hsmall : A * t ^ 2 ≤ 1 / 2) (hsep : 8 * P * t ^ 2 ≤ d)
    (hbudget : 4 * Q ^ 2 ≤ P * (1 - μ ^ 2))
    (habsorb : 16 * P * μ ^ 2 ≤ A * d * (1 - μ ^ 2)) :
    let D := 1 - A * t ^ 2
    let Dμ := 1 - A * (μ * t) ^ 2
    let ε := 4 * P * (μ * t) ^ 2 / d
    0 < D ∧ D ≤ Dμ ∧ 0 ≤ ε ∧ ε ≤ 1 / 2 ∧
      P * (μ * t) ^ 2 / Dμ ^ 2 ≤ ε * d ∧
      (1 + ε) / (1 - ε) ≤ Dμ / D ∧
      P * (μ * t) ^ 2 / Dμ ^ 2 + 4 * (Q * t / D) ^ 2 ≤ P * t ^ 2 / D ^ 2 ∧
      P * t ^ 2 / D ^ 2 ≤ 4 * P * t ^ 2 ∧ Q * t / D ≤ 2 * Q * t := by
  first
    | (revert μ P Q A d t hμ hμ1 hP hQ hA hd ht hsmall hsep hbudget habsorb; exact @_root_.P2M_Sol_73521fb3c94c4e2ab0b877560ab6ba74.solution)
    | (revert μ P Q A d t hμ hμ1 hP hQ hA hd ht hsmall hsep hbudget habsorb; exact no_implicit_lambda% _root_.P2M_Sol_73521fb3c94c4e2ab0b877560ab6ba74.solution)
    | (revert μ P Q A d t hμ hμ1 hP hQ hA hd ht hsmall hsep hbudget habsorb; exact _root_.P2M_Sol_73521fb3c94c4e2ab0b877560ab6ba74.solution)
    | (apply _root_.P2M_Sol_73521fb3c94c4e2ab0b877560ab6ba74.solution <;> assumption)
    | exact _root_.P2M_Sol_73521fb3c94c4e2ab0b877560ab6ba74.solution
    | (intros; apply _root_.P2M_Sol_73521fb3c94c4e2ab0b877560ab6ba74.solution <;> assumption)
