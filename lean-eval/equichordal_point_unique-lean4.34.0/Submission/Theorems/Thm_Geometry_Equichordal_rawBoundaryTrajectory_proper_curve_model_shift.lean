import Submission.P2M.Sol_5ae0d8d469dc46a485942e5db8f7793a
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Set Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_proper_curve_model_shift (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ, ℂ) ω (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (hfa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f 0 1 (Nat.le_succ 0)))
    [T2Space (DirectLimit X f)] [ChartedSpace ℂ (DirectLimit X f)]
    [IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f)]
    (hinc : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)))
    (p : ∀ n, X n → BoundaryAnchoredHistory D n)
    (P : DirectLimit X f → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : IsProperMap P)
    (hformula : ∀ n (x : X n), P ⟦⟨n, x⟩⟧ = ⟦⟨n, p n x⟩⟧)
    (d : ∀ n, X (n + 1) → X n)
    (hd : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (d n))
    (hdf : ∀ n y, (d n ⁻¹' {y}).Finite)
    (hsquare : ∀ n x,
      d (n + 1) (f (n + 1) (n + 2) (Nat.le_succ (n + 1)) x) =
        f n (n + 1) (Nat.le_succ n) (d n x))
    (hdrop : ∀ n x, p n (d n x) = anchoredHistoryDrop n (p (n + 1) x)) :
    ∃ σ : DirectLimit X f → DirectLimit X f,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ ∧ IsProperMap σ ∧
      (∀ y, (σ ⁻¹' {y}).Finite) ∧
      (∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) ∧
      P ∘ σ = T.shift ∘ P ∧
      (∀ x, T.parameter (P (σ x)) = (D.B.μ : ℂ) * T.parameter (P x)) ∧
      (∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
        (T.phase (P x)) (T.phase (P (σ x)))) ∧
      (Injective σ ↔ ∀ n, Injective (d n)) ∧
      ((∀ n, Surjective (d n)) → Surjective σ) ∧
      (∀ τ : DirectLimit X f → DirectLimit X f,
        (∀ n (x : X (n + 1)), τ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) → τ = σ) := by
  first
    | (revert cfg D T X f hf hfa hinc p P hP hformula d hd hdf hsquare hdrop; exact @_root_.P2M_Sol_5ae0d8d469dc46a485942e5db8f7793a.solution)
    | (revert cfg D T X f hf hfa hinc p P hP hformula d hd hdf hsquare hdrop; exact no_implicit_lambda% _root_.P2M_Sol_5ae0d8d469dc46a485942e5db8f7793a.solution)
    | (revert cfg D T X f hf hfa hinc p P hP hformula d hd hdf hsquare hdrop; exact _root_.P2M_Sol_5ae0d8d469dc46a485942e5db8f7793a.solution)
    | (apply _root_.P2M_Sol_5ae0d8d469dc46a485942e5db8f7793a.solution <;> assumption)
    | exact _root_.P2M_Sol_5ae0d8d469dc46a485942e5db8f7793a.solution
    | (intros; apply _root_.P2M_Sol_5ae0d8d469dc46a485942e5db8f7793a.solution <;> assumption)
