import Submission.P2M.Context_7244874cd6f94946b5bf63e38e8ac15a
import Submission.Theorems.Thm_Geometry_Equichordal_proper_analytic_image_germ_of_accumulating_intersections
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
                                                                                                 
                                                

open Geometry.Equichordal Topology Filter Set IsManifold
open scoped Manifold ContDiff

private theorem coordinate_germ {X Y E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (f : X → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) (x : X) :
    AnalyticAt ℂ ((chartAt E (f x)) ∘ f ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) ∧
      ¬ ∀ᶠ z in 𝓝 ((chartAt ℂ x) x),
        (chartAt E (f x)) (f ((chartAt ℂ x).symm z)) = (chartAt E (f x)) (f x) := by
  let s := (chartAt ℂ x).symm
  let c := chartAt E (f x)
  have hs : x ∈ s.target := mem_chart_source ℂ x
  have hc : f x ∈ c.source := mem_chart_source E (f x)
  constructor
  · have hsc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s (s.symm x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) (s.map_target hs)
    have hcc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c (f x) :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hc
    have hfc := (hf x).comp_of_eq hsc (s.right_inv hs)
    exact (hcc.comp_of_eq hfc (congrArg f (s.right_inv hs))).contDiffAt.analyticAt
  · intro heq
    apply hnon x
    have hevent : ∀ᶠ z in 𝓝 (s.symm x), f (s z) = f x := by
      have hfc := (hf.continuous.continuousAt.comp (s.continuousAt (s.map_target hs))).tendsto
      simp only [Function.comp_apply, s.right_inv hs] at hfc
      filter_upwards [heq, hfc (c.open_source.mem_nhds hc)] with z hz hcz
      exact c.injOn hcz hc hz
    rw [← s.right_inv hs, ← s.map_nhds_eq (s.map_target hs)]
    simpa only [Filter.eventually_map, s.right_inv hs] using hevent

theorem _root_.P2M_Sol_674c3f8ede604a619d6fc1f7614723e8.solution {X Z Y E : Type*}
    [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ, ℂ) ω Z]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f : X → Y) (g : Z → Y)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hproper : IsProperMap f)
    (hfn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x)
    (hgn : ∀ z, ¬ ∀ᶠ w in 𝓝 z, g w = g z)
    (hrange : range g ⊆ range f) :
    range (pointedImageGerm g) ⊆ range (pointedImageGerm f) := by
  rintro _ ⟨z, rfl⟩
  let s : X → OpenPartialHomeomorph ℂ X := fun x => (chartAt ℂ x).symm
  let c : Y → OpenPartialHomeomorph Y E := chartAt E
  have hs : ∀ x, x ∈ (s x).target := fun x => mem_chart_source ℂ x
  have hc : ∀ y, y ∈ (c y).source := fun y => mem_chart_source E y
  let e := (chartAt ℂ z).symm
  let a := e.symm z
  have he : z ∈ e.target := mem_chart_source ℂ z
  let γ : ℂ → Y := g ∘ e
  have hγa : γ a = g z := congrArg g (e.right_inv he)
  have hγcont : ContinuousAt γ a :=
    hg.continuous.continuousAt.comp (e.continuousAt (e.map_target he))
  have hγan : AnalyticAt ℂ ((c (γ a)) ∘ γ) a := by
    rw [hγa]
    simpa only [c, γ, a, e, Function.comp_assoc, OpenPartialHomeomorph.symm_symm] using
      (coordinate_germ g hg hgn z).1
  have hγnon : ¬ ∀ᶠ w in 𝓝 a, c (γ a) (γ w) = c (γ a) (γ a) := by
    rw [hγa]
    simpa only [c, γ, a, e, Function.comp_apply, OpenPartialHomeomorph.symm_symm] using
      (coordinate_germ g hg hgn z).2
  obtain ⟨x, hx⟩ := proper_analytic_image_germ_of_accumulating_intersections
    f hproper s hs c hc (fun x => (coordinate_germ f hf hfn x).1)
      (fun x => (coordinate_germ f hf hfn x).2) γ a hγcont hγan hγnon
      (Filter.Eventually.of_forall (fun w => hrange ⟨e w, rfl⟩)).frequently
  refine ⟨x, hx.symm.trans ?_⟩
  apply Prod.ext hγa
  change Filter.map (g ∘ e) (𝓝 a) = Filter.map g (𝓝 z)
  rw [← Filter.map_map, e.map_nhds_eq (e.map_target he), e.right_inv he]

