import Submission.P2M.Sol_c06fcbe5660a494888ed6e0e513edcb3
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Set Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.directLimit_complex_manifold {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ω (X i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (ha : ∀ i j h, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f i j h)) :
    ∃ c : ChartedSpace ℂ (DirectLimit X f),
      (letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f) ∧
        ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f))) := by
  first
    | (revert ι X f hf ha; exact @_root_.P2M_Sol_c06fcbe5660a494888ed6e0e513edcb3.solution)
    | (revert ι X f hf ha; exact no_implicit_lambda% _root_.P2M_Sol_c06fcbe5660a494888ed6e0e513edcb3.solution)
    | (revert ι X f hf ha; exact _root_.P2M_Sol_c06fcbe5660a494888ed6e0e513edcb3.solution)
    | (apply _root_.P2M_Sol_c06fcbe5660a494888ed6e0e513edcb3.solution <;> assumption)
    | exact _root_.P2M_Sol_c06fcbe5660a494888ed6e0e513edcb3.solution
    | (intros; apply _root_.P2M_Sol_c06fcbe5660a494888ed6e0e513edcb3.solution <;> assumption)
