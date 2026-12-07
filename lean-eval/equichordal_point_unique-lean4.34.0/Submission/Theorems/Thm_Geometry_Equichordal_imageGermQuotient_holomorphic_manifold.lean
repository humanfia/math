import Submission.P2M.Sol_87248cb2fd5441fd9c400303e53f9332
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Topology Filter Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.imageGermQuotient_holomorphic_manifold {I M E : Type*} [Countable I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (U : I → Set ℂ) (f : I → ℂ → M)
    (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hf : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (f i) (U i))
    (hinj : ∀ i, InjOn (f i) (U i)) :
    T2Space (ImageGermQuotient U f) ∧
      SecondCountableTopology (ImageGermQuotient U f) ∧
      (∀ i, IsOpenEmbedding (imageGermChart U f i)) ∧
      Continuous (imageGermProjection U f) ∧
      (∀ x : ImageGermQuotient U f, ∃ V : Set (ImageGermQuotient U f),
        IsOpen V ∧ x ∈ V ∧ InjOn (imageGermProjection U f) V) ∧
      Set.range (imageGermProjection U f) = ⋃ i, f i '' U i ∧
      (∀ i (z : U i),
        pointedImageGerm (imageGermProjection U f) (imageGermChart U f i z) =
          pointedImageGerm (f i) z.1) ∧
      ∃ A : I → OpenPartialHomeomorph ℂ (ImageGermQuotient U f),
        (∀ i, (A i).source = U i) ∧
        (∀ i (z : U i), A i z.1 = imageGermChart U f i z) ∧
        (∀ i j, AnalyticOnNhd ℂ ((A i).trans (A j).symm)
          ((A i).trans (A j).symm).source) ∧
        ∃ a : ChartedSpace ℂ (ImageGermQuotient U f),
          a.atlas = Set.range (fun i => (A i).symm) ∧
          (letI := a;
            IsManifold 𝓘(ℂ, ℂ) ω (ImageGermQuotient U f) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (imageGermProjection U f)) := by
  first
    | (revert I M E U f hU hne hf hinj; exact @_root_.P2M_Sol_87248cb2fd5441fd9c400303e53f9332.solution)
    | (revert I M E U f hU hne hf hinj; exact no_implicit_lambda% _root_.P2M_Sol_87248cb2fd5441fd9c400303e53f9332.solution)
    | (revert I M E U f hU hne hf hinj; exact _root_.P2M_Sol_87248cb2fd5441fd9c400303e53f9332.solution)
    | (apply _root_.P2M_Sol_87248cb2fd5441fd9c400303e53f9332.solution <;> assumption)
    | exact _root_.P2M_Sol_87248cb2fd5441fd9c400303e53f9332.solution
    | (intros; apply _root_.P2M_Sol_87248cb2fd5441fd9c400303e53f9332.solution <;> assumption)
