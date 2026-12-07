import Submission.P2M.Sol_8d25234825b846a0a69660138af3e0a4
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic

open Set Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.sequential_directLimit_holomorphic_shift (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ, ℂ) ω (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    [ChartedSpace ℂ (DirectLimit X f)] [IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f)]
    (hq : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)))
    (s : X 0 → X 0) (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s)
    (d : ∀ n, X (n + 1) → X n)
    (hd : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (d n))
    (hzero : ∀ x, d 0 (f 0 1 (by omega) x) = s x)
    (hsquare : ∀ n x,
      d (n + 1) (f (n + 1) (n + 2) (by omega) x) =
        f n (n + 1) (by omega) (d n x)) :
    ∃! σ : DirectLimit X f → DirectLimit X f,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ ∧
      (∀ x : X 0, σ ⟦⟨0, x⟩⟧ = ⟦⟨0, s x⟩⟧) ∧
      (∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) ∧
      (Function.Injective σ ↔ ∀ n, Function.Injective (d n)) ∧
      ((∀ n, Function.Surjective (d n)) → Function.Surjective σ) := by
  first
    | (revert X f hf hq s hs d hd hzero hsquare; exact @_root_.P2M_Sol_8d25234825b846a0a69660138af3e0a4.solution)
    | (revert X f hf hq s hs d hd hzero hsquare; exact no_implicit_lambda% _root_.P2M_Sol_8d25234825b846a0a69660138af3e0a4.solution)
    | (revert X f hf hq s hs d hd hzero hsquare; exact _root_.P2M_Sol_8d25234825b846a0a69660138af3e0a4.solution)
    | (apply _root_.P2M_Sol_8d25234825b846a0a69660138af3e0a4.solution <;> assumption)
    | exact _root_.P2M_Sol_8d25234825b846a0a69660138af3e0a4.solution
    | (intros; apply _root_.P2M_Sol_8d25234825b846a0a69660138af3e0a4.solution <;> assumption)
