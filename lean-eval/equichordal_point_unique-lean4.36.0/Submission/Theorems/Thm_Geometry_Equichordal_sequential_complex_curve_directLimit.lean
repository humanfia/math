import Submission.P2M.Sol_2a014e57eddb41069ffc587bc6b9f4df
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Logic.Relation

open Set Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.sequential_complex_curve_directLimit (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, T2Space (X n)] [∀ n, SecondCountableTopology (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ, ℂ) ω (X n)]
    (step : ∀ n, X n → X (n + 1))
    (ho : ∀ n, IsOpenEmbedding (step n))
    (ha : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (step n)) :
    ∃ f : ∀ i j, i ≤ j → C(X i, X j), ∃ ds : DirectedSystem X (f · · ·),
      (∀ i j h x, f i j h x = Nat.leRecOn h (fun {n} => step n) x) ∧
      (letI := ds;
        (∀ a b : Σ n, X n, (⟦a⟧ : DirectLimit X f) = ⟦b⟧ ↔
          Relation.EqvGen
            (fun p q : Σ n, X n => ∃ n x, p = ⟨n, x⟩ ∧ q = ⟨n + 1, step n x⟩) a b) ∧
        T2Space (DirectLimit X f) ∧ SecondCountableTopology (DirectLimit X f) ∧
        (∀ n, IsOpenEmbedding (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f))) ∧
        (∃ K : CompactExhaustion (DirectLimit X f), ∀ n, ∃ i, ∃ L : Set (X i),
          IsCompact L ∧ (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) '' L = K n) ∧
        ∃ c : ChartedSpace ℂ (DirectLimit X f),
          (letI := c; IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f) ∧
            ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
              (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)))) := by
  first
    | (revert X step ho ha; exact @_root_.P2M_Sol_2a014e57eddb41069ffc587bc6b9f4df.solution)
    | (revert X step ho ha; exact no_implicit_lambda% _root_.P2M_Sol_2a014e57eddb41069ffc587bc6b9f4df.solution)
    | (revert X step ho ha; exact _root_.P2M_Sol_2a014e57eddb41069ffc587bc6b9f4df.solution)
    | (apply _root_.P2M_Sol_2a014e57eddb41069ffc587bc6b9f4df.solution <;> assumption)
    | exact _root_.P2M_Sol_2a014e57eddb41069ffc587bc6b9f4df.solution
    | (intros; apply _root_.P2M_Sol_2a014e57eddb41069ffc587bc6b9f4df.solution <;> assumption)
