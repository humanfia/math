import Submission.P2M.Sol_8abab79f68f14db5849f7a1a1f6f604f
import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_curve_homogeneous_exponential_gauge {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (b : ℂ) (P : M → Fin 3 → ℂ) (τ : M → ℂ)
    (hP : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω P)
    (hτ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ)
    (hτn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, τ y = τ x)
    (hD : ∀ x, ¬ ∀ᶠ y in 𝓝 x, (P y 0 - b * P y 2) ^ 2 + P y 1 ^ 2 = 0) :
    ∃ c : ℂ, let Q : M → Fin 3 → ℂ := fun x => Complex.exp (c * τ x) • P x;
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω Q ∧
      (∀ x i, Q x i = 0 ↔ P x i = 0) ∧
      (∀ x, Q x = 0 ↔ P x = 0) ∧
      (∀ x, (Q x 0 - b * Q x 2) ^ 2 + Q x 1 ^ 2 =
        Complex.exp (2 * c * τ x) * ((P x 0 - b * P x 2) ^ 2 + P x 1 ^ 2)) ∧
      (∀ x, ¬ ∀ᶠ y in 𝓝 x, (Q y 0 - b * Q y 2) ^ 2 + Q y 1 ^ 2 =
        (Q x 0 - b * Q x 2) ^ 2 + Q x 1 ^ 2) ∧
      ∀ x (hpx : P x ≠ 0) (hqx : Q x ≠ 0),
        projectivizeVector 2 (Q x) hqx = projectivizeVector 2 (P x) hpx := by
  first
    | (revert M b P τ hP hτ hτn hD; exact @_root_.P2M_Sol_8abab79f68f14db5849f7a1a1f6f604f.solution)
    | (revert M b P τ hP hτ hτn hD; exact no_implicit_lambda% _root_.P2M_Sol_8abab79f68f14db5849f7a1a1f6f604f.solution)
    | (revert M b P τ hP hτ hτn hD; exact _root_.P2M_Sol_8abab79f68f14db5849f7a1a1f6f604f.solution)
    | (apply _root_.P2M_Sol_8abab79f68f14db5849f7a1a1f6f604f.solution <;> assumption)
    | exact _root_.P2M_Sol_8abab79f68f14db5849f7a1a1f6f604f.solution
    | (intros; apply _root_.P2M_Sol_8abab79f68f14db5849f7a1a1f6f604f.solution <;> assumption)
