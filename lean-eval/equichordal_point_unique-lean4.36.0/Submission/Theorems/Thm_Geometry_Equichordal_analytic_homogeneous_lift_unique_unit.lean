import Submission.P2M.Sol_08d30c8139be4e15b4be18eb976555d0
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic

open Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_homogeneous_lift_unique_unit (n : ℕ) (P Q : ℂ → Fin n → ℂ) (a : ℂ)
    (hP : AnalyticAt ℂ P a) (hQ : AnalyticAt ℂ Q a)
    (hP0 : P a ≠ 0) (hQ0 : Q a ≠ 0)
    (hcross : ∀ᶠ z in 𝓝[≠] a, ∀ i j, P z i * Q z j = P z j * Q z i) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a, Q z = g z • P z) ∧
      ∀ h : ℂ → ℂ, (∀ᶠ z in 𝓝 a, Q z = h z • P z) →
        h =ᶠ[𝓝 a] g := by
  first
    | (revert n P Q a hP hQ hP0 hQ0 hcross; exact @_root_.P2M_Sol_08d30c8139be4e15b4be18eb976555d0.solution)
    | (revert n P Q a hP hQ hP0 hQ0 hcross; exact no_implicit_lambda% _root_.P2M_Sol_08d30c8139be4e15b4be18eb976555d0.solution)
    | (revert n P Q a hP hQ hP0 hQ0 hcross; exact _root_.P2M_Sol_08d30c8139be4e15b4be18eb976555d0.solution)
    | (apply _root_.P2M_Sol_08d30c8139be4e15b4be18eb976555d0.solution <;> assumption)
    | exact _root_.P2M_Sol_08d30c8139be4e15b4be18eb976555d0.solution
    | (intros; apply _root_.P2M_Sol_08d30c8139be4e15b4be18eb976555d0.solution <;> assumption)
