import Submission.P2M.Sol_09f04d4d4d9547198a088a345db33007
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Set Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.directLimit_holomorphic_lift {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ω (X i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    [ChartedSpace ℂ (DirectLimit X f)] [IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f)]
    (hq : ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)))
    {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ω N]
    (u : ∀ i, X i → N) (hu : ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (u i))
    (hcompat : ∀ i j h x, u i x = u j (f i j h x)) :
    ∃! g : DirectLimit X f → N,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g ∧
      ∀ i (x : X i), g ⟦⟨i, x⟩⟧ = u i x := by
  first
    | (revert ι X f hf hq E N u hu hcompat; exact @_root_.P2M_Sol_09f04d4d4d9547198a088a345db33007.solution)
    | (revert ι X f hf hq E N u hu hcompat; exact no_implicit_lambda% _root_.P2M_Sol_09f04d4d4d9547198a088a345db33007.solution)
    | (revert ι X f hf hq E N u hu hcompat; exact _root_.P2M_Sol_09f04d4d4d9547198a088a345db33007.solution)
    | (apply _root_.P2M_Sol_09f04d4d4d9547198a088a345db33007.solution <;> assumption)
    | exact _root_.P2M_Sol_09f04d4d4d9547198a088a345db33007.solution
    | (intros; apply _root_.P2M_Sol_09f04d4d4d9547198a088a345db33007.solution <;> assumption)
