import Submission.P2M.Sol_f93bbf54dc6b4d71afad3afbf3f8a360
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveAffineCharts
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_curve_horizontal_model_ordinary_height {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (b : ℂ) (P : M → Fin 3 → ℂ) (s : M → CP2) (τ : M → ℂ)
    (hP : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω P)
    (hτ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ)
    (hτn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, τ y = τ x)
    (hs : Continuous s)
    (hsource : ∀ a (h : P a ≠ 0), s a = projectivizeVector 2 (P a) h)
    (hZ : ∀ a, ¬ ∀ᶠ w in 𝓝 a, P w 2 = 0)
    (hD : ∀ a, ¬ ∀ᶠ w in 𝓝 a,
      (P w 0 - b * P w 2) ^ 2 + P w 1 ^ 2 =
        0) :
    let T : Set (M × CP2) := closure {v : M × CP2 |
      P v.1 2 ≠ 0 ∧ (P v.1 0 - b * P v.1 2) ^ 2 + P v.1 1 ^ 2 ≠ 0 ∧
        CartesianProjectiveRelation b (s v.1) v.2}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧
        ∃ C : ChartedSpace (Fin 2 → ℂ) CP2, letI := C;
          IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω CP2 ∧
          ∃ (q : X → M) (p : X → CP2) (V : X → Fin 3 → ℂ),
            IsProperMap q ∧ Function.Surjective q ∧ IsOpenMap q ∧
            (∀ a : M, (q ⁻¹' {a}).Finite) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (s ∘ q) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω p ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω V ∧
            (∀ x, ¬ ∀ᶠ y in 𝓝 x, V y 2 = 0) ∧
            (∀ x (h : V x ≠ 0), p x = projectivizeVector 2 (V x) h) ∧
            IsProperMap (fun x => (q x, p x)) ∧
            range (fun x => (q x, p x)) = T ∧
            (∀ v : M × CP2, {x | (q x, p x) = v}.Finite) ∧
            (∀ x, CartesianProjectiveRelation b (s (q x)) (p x)) ∧
            (∀ x, V x 2 ≠ 0 ↔ P (q x) 2 ≠ 0 ∧
              (P (q x) 0 - b * P (q x) 2) ^ 2 + P (q x) 1 ^ 2 ≠ 0) := by
  first
    | (revert M b P s τ hP hτ hτn hs hsource hZ hD; exact @_root_.P2M_Sol_f93bbf54dc6b4d71afad3afbf3f8a360.solution)
    | (revert M b P s τ hP hτ hτn hs hsource hZ hD; exact no_implicit_lambda% _root_.P2M_Sol_f93bbf54dc6b4d71afad3afbf3f8a360.solution)
    | (revert M b P s τ hP hτ hτn hs hsource hZ hD; exact _root_.P2M_Sol_f93bbf54dc6b4d71afad3afbf3f8a360.solution)
    | (apply _root_.P2M_Sol_f93bbf54dc6b4d71afad3afbf3f8a360.solution <;> assumption)
    | exact _root_.P2M_Sol_f93bbf54dc6b4d71afad3afbf3f8a360.solution
    | (intros; apply _root_.P2M_Sol_f93bbf54dc6b4d71afad3afbf3f8a360.solution <;> assumption)
