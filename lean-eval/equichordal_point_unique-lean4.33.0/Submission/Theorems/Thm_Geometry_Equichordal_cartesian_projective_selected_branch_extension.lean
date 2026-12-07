import Submission.P2M.Sol_811621efb2174a909bd7448b2fb8081e
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_selected_branch_extension (b a : ℂ) (P Q : ℂ → Fin 3 → ℂ)
    (hP : AnalyticAt ℂ P a) (hP0 : P a ≠ 0)
    (hcenter : ¬ ∀ᶠ z in 𝓝 a, P z 0 = b * P z 2 ∧ P z 1 = 0)
    (hinf : ¬ ∀ᶠ z in 𝓝 a, P z 2 = 0 ∧ P z 0 ^ 2 + P z 1 ^ 2 = 0)
    (hQ : ∀ᶠ z in 𝓝[≠] a, ContinuousAt Q z)
    (hQne : ∀ᶠ z in 𝓝[≠] a, Q z ≠ 0)
    (hrel : ∀ᶠ z in 𝓝[≠] a, CartesianHomogeneousEquationsOn b (P z) (Q z)) :
    ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V a ∧ V a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a, P z ≠ 0 ∧ V z ≠ 0 ∧
        CartesianHomogeneousEquationsOn b (P z) (V z)) ∧
      (∀ᶠ z in 𝓝[≠] a, ∃ c : ℂ, c ≠ 0 ∧ Q z = c • V z) ∧
      ∀ U : ℂ → Fin 3 → ℂ, AnalyticAt ℂ U a → U a ≠ 0 →
        (∀ᶠ z in 𝓝[≠] a, ∃ c : ℂ, c ≠ 0 ∧ Q z = c • U z) →
        ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
          ∀ᶠ z in 𝓝 a, U z = g z • V z := by
  first
    | (revert b a P Q hP hP0 hcenter hinf hQ hQne hrel; exact @_root_.P2M_Sol_811621efb2174a909bd7448b2fb8081e.solution)
    | (revert b a P Q hP hP0 hcenter hinf hQ hQne hrel; exact no_implicit_lambda% _root_.P2M_Sol_811621efb2174a909bd7448b2fb8081e.solution)
    | (revert b a P Q hP hP0 hcenter hinf hQ hQne hrel; exact _root_.P2M_Sol_811621efb2174a909bd7448b2fb8081e.solution)
    | (apply _root_.P2M_Sol_811621efb2174a909bd7448b2fb8081e.solution <;> assumption)
    | exact _root_.P2M_Sol_811621efb2174a909bd7448b2fb8081e.solution
    | (intros; apply _root_.P2M_Sol_811621efb2174a909bd7448b2fb8081e.solution <;> assumption)
