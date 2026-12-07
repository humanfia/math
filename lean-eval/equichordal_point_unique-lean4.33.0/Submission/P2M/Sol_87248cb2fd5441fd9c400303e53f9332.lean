import Submission.P2M.Context_696c523d2a21438c8834d221432ac17f
import Submission.Theorems.Thm_Geometry_Equichordal_imageGermQuotient_complex_manifold_in_charts
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                                     
                                                      

open Geometry.Equichordal
open Topology Filter Set
open scoped Manifold ContDiff

/-- The canonical pointed-image quotient carries the analytic parameter atlas. -/
theorem _root_.P2M_Sol_87248cb2fd5441fd9c400303e53f9332.solution {I M E : Type*} [Countable I]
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
  have han : ∀ i z, z ∈ U i → AnalyticAt ℂ ((chartAt E (f i z)) ∘ f i) z := by
    intro i z hz
    have h := (contMDiffAt_iff_target.mp ((hf i).contMDiffAt ((hU i).mem_nhds hz))).2
    have h' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω ((chartAt E (f i z)) ∘ f i) z := by
      simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using h
    exact h'.contDiffAt.analyticAt
  obtain ⟨hT2, hcount, hcharts, hcont, hlocinj, hrange, hgerms,
      A, hsources, hparams, htrans, a, hatlas, hmanifold, hcoord⟩ :=
    imageGermQuotient_complex_manifold_in_charts U f hU hne
      (fun i => (hf i).continuousOn) (chartAt E) (mem_chart_source E) han hinj
  refine ⟨hT2, hcount, hcharts, hcont, hlocinj, hrange, hgerms,
    A, hsources, hparams, htrans, a, hatlas, ?_⟩
  let := a
  have := hmanifold
  refine ⟨hmanifold, fun x => contMDiffAt_iff_target.mpr ⟨hcont.continuousAt, ?_⟩⟩
  simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using hcoord x

