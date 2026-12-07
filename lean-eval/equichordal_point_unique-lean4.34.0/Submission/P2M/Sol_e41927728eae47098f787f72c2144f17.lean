import Submission.P2M.Context_026ff240c0b345f38929e3d9ee0d27d8
import Submission.Theorems.Thm_Geometry_Equichordal_currentImageGerm_local_equality_of_analytic_charts
import Submission.Theorems.Thm_Geometry_Equichordal_currentImageGerm_relation_isClosed_of_analytic_charts
import Submission.Theorems.Thm_Geometry_Equichordal_currentImageGermQuotient_open_projection
import Submission.Theorems.Thm_Geometry_Equichordal_discrete_fibers_of_nonconstant_analytic_local_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_complex_manifold_of_open_analytic_parameter_cover
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Bases
                                                                                           
                                                                                              
                                                                                 
                                                                                                  
                                                                                          
                                                
                             

open Geometry.Equichordal Topology Filter Set
open IsManifold
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_e41927728eae47098f787f72c2144f17.solution {X Y E : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f : X → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    T2Space (CurrentImageGermQuotient f) ∧
      SecondCountableTopology (CurrentImageGermQuotient f) ∧
      IsOpenQuotientMap (currentImageGermQuotientMap f) ∧
      Continuous (currentImageGermProjection f) ∧
      (∀ y : Y, IsDiscrete (f ⁻¹' {y})) ∧
      range (currentImageGermProjection f) = range f ∧
      (∀ p : CurrentImageGermQuotient f, ∃ W : Set (CurrentImageGermQuotient f),
        IsOpen W ∧ p ∈ W ∧ InjOn (currentImageGermProjection f) W) ∧
      Function.Injective (pointedImageGerm (currentImageGermProjection f)) ∧
      (∀ x, pointedImageGerm (currentImageGermProjection f)
        (currentImageGermQuotientMap f x) = pointedImageGerm f x) ∧
      ∃ a : ChartedSpace ℂ (CurrentImageGermQuotient f),
        (letI := a; IsManifold 𝓘(ℂ, ℂ) ω (CurrentImageGermQuotient f) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (currentImageGermQuotientMap f) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (currentImageGermProjection f)) := by
  let s : X → OpenPartialHomeomorph ℂ X := fun x => (chartAt ℂ x).symm
  let c : Y → OpenPartialHomeomorph Y E := chartAt E
  have hs : ∀ x, x ∈ (s x).target := fun x => mem_chart_source ℂ x
  have hc : ∀ y, y ∈ (c y).source := fun y => mem_chart_source E y
  have han : ∀ x z, z ∈ (s x).source →
      AnalyticAt ℂ ((c (f (s x z))) ∘ f ∘ s x) z := by
    intro x z hz
    have hsc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (s x) z :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz
    have hcc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (c (f (s x z))) (f (s x z)) :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) (hc _)
    exact (hcc.comp z ((hf (s x z)).comp z hsc)).contDiffAt.analyticAt
  have hnon' : ∀ x z, z ∈ (s x).source → ¬ ∀ᶠ w in 𝓝 z,
      c (f (s x z)) (f (s x w)) = c (f (s x z)) (f (s x z)) := by
    intro x z hz heq
    apply hnon (s x z)
    rw [← (s x).map_nhds_eq hz]
    change ∀ᶠ w in 𝓝 z, f (s x w) = f (s x z)
    have hfc := hf.continuous.continuousAt.comp ((s x).continuousAt hz)
    filter_upwards [heq,
      hfc.preimage_mem_nhds ((c (f (s x z))).open_source.mem_nhds (hc _))] with w hw hcw
    exact (c (f (s x z))).injOn hcw (hc _) hw
  have han0 : ∀ x, AnalyticAt ℂ
      ((c (f x) : Y → E) ∘ f ∘ (s x : ℂ → X)) ((s x).symm x) := by
    intro x
    simpa only [(s x).right_inv (hs x)] using
      han x ((s x).symm x) ((s x).map_target (hs x))
  have hnon0 : ∀ x, ¬ ∀ᶠ z in 𝓝 ((s x).symm x),
      c (f x) (f (s x z)) = c (f x) (f x) := by
    intro x
    simpa only [(s x).right_inv (hs x)] using
      hnon' x ((s x).symm x) ((s x).map_target (hs x))
  have hlocal := currentImageGerm_local_equality_of_analytic_charts f hf.continuous
    s hs c hc han0 hnon0
  obtain ⟨hq, hπ, hrange, hπinj, hgerm⟩ :=
    currentImageGermQuotient_open_projection f hf.continuous hlocal
  have hclosed := currentImageGerm_relation_isClosed_of_analytic_charts f hf.continuous
    s hs c hc han0 hnon0
  have hT2 : T2Space (CurrentImageGermQuotient f) :=
    (t2Space_iff_of_isOpenQuotientMap hq).mpr (by
      convert hclosed using 1
      ext p
      change (Quotient.mk _ p.1 = Quotient.mk _ p.2) ↔ _
      rw [Quotient.eq]
      exact Prod.ext_iff)
  letI := hT2
  have hdis := discrete_fibers_of_nonconstant_analytic_local_coordinates f s hs
    (fun x => c (f x)) han0 hnon0
  have hsep : Function.Injective (pointedImageGerm (currentImageGermProjection f)) := by
    intro u v huv
    obtain ⟨x, rfl⟩ := hq.surjective u
    obtain ⟨y, rfl⟩ := hq.surjective v
    apply Quotient.sound
    exact (hgerm x).symm.trans (huv.trans (hgerm y))
  let q := currentImageGermQuotientMap f
  let π := currentImageGermProjection f
  let F : X → ℂ → CurrentImageGermQuotient f := fun x => q ∘ s x
  let k : CurrentImageGermQuotient f → CurrentImageGermQuotient f → E :=
    fun p => c (π p) ∘ π
  have hFopen : ∀ x z, z ∈ (s x).source →
      Filter.map (F x) (𝓝 z) = 𝓝 (F x z) := by
    intro x z hz
    rw [show F x = q ∘ s x from rfl, ← Filter.map_map,
      (s x).map_nhds_eq hz, hq.map_nhds_eq]
    rfl
  have hFcover : ∀ p : CurrentImageGermQuotient f,
      ∃ x z, z ∈ (s x).source ∧ F x z = p := by
    intro p
    obtain ⟨x, rfl⟩ := hq.surjective p
    refine ⟨x, (s x).symm x, (s x).map_target (hs x), ?_⟩
    change q (s x ((s x).symm x)) = q x
    rw [(s x).right_inv (hs x)]
  have hkinj : ∀ p, ∃ W : Set (CurrentImageGermQuotient f),
      IsOpen W ∧ p ∈ W ∧ InjOn (k p) W := by
    intro p
    obtain ⟨W, hW, hpW, hinj⟩ := hπinj p
    refine ⟨W ∩ π ⁻¹' (c (π p)).source,
      hW.inter ((c (π p)).open_source.preimage hπ),
      ⟨hpW, hc (π p)⟩, ?_⟩
    intro v hv w hw heq
    exact hinj hv.1 hw.1 ((c (π p)).injOn hv.2 hw.2 heq)
  obtain ⟨a, hman, hπanalytic, hqanalytic⟩ :=
    complex_manifold_of_open_analytic_parameter_cover (fun x => (s x).source)
      (fun x => (s x).open_source) F hFopen hFcover k hkinj
      (fun x z hz => han x z hz) (fun x z hz => hnon' x z hz)
  refine ⟨hT2, TopologicalSpace.Quotient.secondCountableTopology hq.isOpenMap,
    hq, hπ, hdis, hrange, hπinj, hsep, hgerm, a, ?_⟩
  letI := a
  letI := hman
  refine ⟨hman, ?_, ?_⟩
  · intro x
    have hcoord : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (s x).symm x :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) (hs x)
    have hparam : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (q ∘ s x) ((s x).symm x) :=
      (hqanalytic x).contMDiffAt ((s x).open_source.mem_nhds ((s x).map_target (hs x)))
    have heq : (q ∘ s x ∘ (s x).symm) =ᶠ[𝓝 x] q := by
      filter_upwards [(s x).open_target.mem_nhds (hs x)] with y hy
      simp only [Function.comp_apply, (s x).right_inv hy]
    exact (hparam.comp x hcoord).congr_of_eventuallyEq heq.symm
  · intro p
    have hback : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω
        (c (π p)).symm (c (π p) (π p)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (π p))
        ((c (π p)).map_source (hc _))
    have heq : ((c (π p)).symm ∘ c (π p) ∘ π) =ᶠ[𝓝 p] π := by
      filter_upwards [hπ.continuousAt.preimage_mem_nhds
        ((c (π p)).open_source.mem_nhds (hc _))] with y hy
      change (c (π p)).symm (c (π p) (π y)) = π y
      exact (c (π p)).left_inv hy
    exact (hback.comp p (hπanalytic p)).congr_of_eventuallyEq heq.symm

