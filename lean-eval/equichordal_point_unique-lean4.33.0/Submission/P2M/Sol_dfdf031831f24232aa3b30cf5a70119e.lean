import Submission.P2M.Context_66e272bb2eb84767b6c9a59c6eb4cdb5
import Submission.Theorems.Thm_Geometry_Equichordal_quotient_sigma_open_charts
import Submission.Theorems.Thm_Geometry_Equichordal_complex_manifold_of_open_parameter_cover
import Submission.Theorems.Thm_Geometry_Equichordal_imageGermSetoid_local_analytic_changes_in_charts
import Submission.Theorems.Thm_Geometry_Equichordal_imageGermSetoid_isClosed_in_charts
import Submission.Theorems.Thm_Geometry_Equichordal_imageGermQuotient_projection
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
                                                                   
                                                                                 
                                                                                         
                                                                           
                                                                     
                                                
                                     

open Geometry.Equichordal
open Topology Filter Set Bundle
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_dfdf031831f24232aa3b30cf5a70119e.solution {I M E : Type*} [Countable I] [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (U : I → Set ℂ) (f : I → ℂ → M)
    (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (U i))
    (c : M → OpenPartialHomeomorph M E) (hc : ∀ y, y ∈ (c y).source)
    (han : ∀ i z, z ∈ U i → AnalyticAt ℂ ((c (f i z)) ∘ f i) z)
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
            ∀ x : ImageGermQuotient U f,
              ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω
                (c (imageGermProjection U f x) ∘ imageGermProjection U f) x) := by
  have hlocal := imageGermSetoid_local_analytic_changes_in_charts U f hU hf c hc han hinj
  obtain ⟨_, hcharts, hsep, hcount⟩ := quotient_sigma_open_charts U hU
    (imageGermSetoid U f)
    (fun i z w h => Subtype.ext (hinj i z.2 w.2 (congrArg Prod.fst h)))
    (fun p q h => by
      obtain ⟨e, hp, he, _, _, hs, ht, hr⟩ := hlocal p q h
      exact ⟨e, hp, he, hs, ht, hr⟩)
  have hcover : ∀ x : ImageGermQuotient U f,
      ∃ i, ∃ z : U i, imageGermChart U f i z = x := by
    intro x
    induction x using Quotient.inductionOn with
    | h p => exact ⟨p.1, p.2, rfl⟩
  obtain ⟨hproj, hrange, hgerms⟩ := imageGermQuotient_projection U f hU hf hcharts
  obtain ⟨A, hsources, hparams, htrans, a, hatlas, hmanifold⟩ :=
    complex_manifold_of_open_parameter_cover U hU hne (imageGermChart U f)
      hcharts hcover (fun i j z w h => by
        obtain ⟨e, hz, he, hea, _, hs, ht, hr⟩ := hlocal ⟨i, z⟩ ⟨j, w⟩ (Quotient.exact h)
        exact ⟨e, hz, he, hea, hs, ht, fun t ht => Quotient.sound (hr t ht)⟩)
  have hlocinj : ∀ x : ImageGermQuotient U f, ∃ V : Set (ImageGermQuotient U f),
      IsOpen V ∧ x ∈ V ∧ InjOn (imageGermProjection U f) V := by
    intro x
    obtain ⟨i, z, rfl⟩ := hcover x
    refine ⟨range (imageGermChart U f i), (hcharts i).isOpenMap.isOpen_range,
      mem_range_self z, ?_⟩
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hvw
    exact congrArg (imageGermChart U f i) (Subtype.ext (hinj i v.2 w.2 hvw))
  refine ⟨hsep.mpr (imageGermSetoid_isClosed_in_charts U f hU hf c hc han hinj),
    hcount inferInstance, hcharts, hproj, hlocinj, hrange, hgerms,
    A, hsources, hparams, htrans, a, hatlas, ?_⟩
  let := a
  have := hmanifold
  refine ⟨hmanifold, ?_⟩
  intro x
  obtain ⟨i, z, rfl⟩ := hcover x
  have hmem : (A i).symm ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (ImageGermQuotient U f) := by
    apply StructureGroupoid.subset_maximalAtlas
    rw [show atlas ℂ (ImageGermQuotient U f) = _ from hatlas]
    exact ⟨i, rfl⟩
  have hzA : z.1 ∈ (A i).source := by rw [hsources]; exact z.2
  have hxA : imageGermChart U f i z ∈ (A i).target := by
    rw [← hparams i z]
    exact (A i).map_source hzA
  let C := c (f i z)
  let P := imageGermProjection U f
  have hnear : (C ∘ P ∘ A i) =ᶠ[𝓝 z.1] (C ∘ f i) := by
    filter_upwards [(hU i).mem_nhds z.2] with t ht
    change C (P (A i t)) = C (f i t)
    rw [hparams i ⟨t, ht⟩]
    rfl
  have hparam : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (C ∘ P ∘ A i) z.1 :=
    ((han i z.1 z.2).congr hnear.symm).contDiffAt.contMDiffAt
  have hcoord : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A i).symm (imageGermChart U f i z) :=
    contMDiffAt_of_mem_maximalAtlas hmem hxA
  have hinverse : (A i).symm (imageGermChart U f i z) = z.1 := by
    rw [← hparams i z]
    exact (A i).left_inv hzA
  have heq : (C ∘ P ∘ A i ∘ (A i).symm) =ᶠ[𝓝 (imageGermChart U f i z)] (C ∘ P) := by
    filter_upwards [(A i).open_target.mem_nhds hxA] with y hy
    simp only [Function.comp_apply, (A i).right_inv hy]
  have hresult := (hparam.comp_of_eq hcoord hinverse).congr_of_eventuallyEq heq.symm
  exact hresult

