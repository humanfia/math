import Submission.P2M.Context_a454f7745b394644a8f42197844c10ca
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_punctured_biholomorphic
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_analyticAt_chart
import Mathlib.Topology.DiscreteSubset
                                                             
                                                                           
                                                                         
                                      

open Geometry.Equichordal Topology Filter Set
open scoped Manifold

set_option autoImplicit false

theorem _root_.P2M_Sol_510879f71df34f60be28f05f4e834b8b.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hnonconst : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    IsClosed (ramificationLocus f) ∧ IsDiscrete (ramificationLocus f) := by
  have hclosed : IsClosed (ramificationLocus f) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx' : ∃ U ∈ 𝓝 x, InjOn f U := by
      simpa only [ramificationLocus, mem_compl_iff, mem_setOf_eq, not_not] using hx
    obtain ⟨U, hU, hUinj⟩ := hx'
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    apply mem_of_superset (hVopen.mem_nhds hxV)
    intro y hy
    exact fun h => h ⟨V, hVopen.mem_nhds hy, hUinj.mono hVU⟩
  refine ⟨hclosed, isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_⟩
  intro x hx
  let ex := chartAt ℂ x
  let ey := chartAt ℂ (f x)
  let F : ℂ → ℂ := fun z => ey (f (ex.symm z))
  have hF : AnalyticAt ℂ F (ex x) := mdifferentiable_analyticAt_chart f hf x
  have hF0 : F (ex x) = ey (f x) := by
    dsimp [F]
    rw [ex.left_inv (mem_chart_source ℂ x)]
  have hn : ¬ ∀ᶠ z in 𝓝 (ex x), F z = F (ex x) := by
    intro hlocal
    have hpull := (ex.continuousAt (mem_chart_source ℂ x)).eventually hlocal
    have htarget : ∀ᶠ y in 𝓝 x, f y ∈ ey.source :=
      (hf x).continuousAt (ey.open_source.mem_nhds (mem_chart_source ℂ (f x)))
    apply hnonconst x
    filter_upwards [hpull, ex.open_source.mem_nhds (mem_chart_source ℂ x), htarget]
      with y hy hyx hyf
    apply ey.injOn hyf (mem_chart_source ℂ (f x))
    simpa only [F, ex.left_inv hyx, ex.left_inv (mem_chart_source ℂ x)] using hy
  obtain ⟨U, hUopen, hxU, hUtarget, _, hUinv⟩ :=
    analyticAt_punctured_biholomorphic F (ex x) hF hn ex.target
      (ex.open_target.mem_nhds (ex.map_source (mem_chart_source ℂ x)))
  let W : Set M := ex.source ∩ ex ⁻¹' U
  have hWopen : IsOpen W := ex.isOpen_inter_preimage hUopen
  have hxW : x ∈ W := ⟨mem_chart_source ℂ x, hxU⟩
  refine ⟨W, hWopen, ?_⟩
  ext y
  constructor
  · rintro ⟨hyW, hyR⟩
    change y = x
    by_contra hyx
    have hexne : ex y ≠ ex x := fun h => hyx (ex.injOn hyW.1 (mem_chart_source ℂ x) h)
    obtain ⟨_, e, hye, heU, heF, _, _⟩ := hUinv (ex y) hyW.2 hexne
    let V : Set M := ex.source ∩ ex ⁻¹' e.source
    have hVopen : IsOpen V := ex.isOpen_inter_preimage e.open_source
    have hyV : y ∈ V := ⟨hyW.1, hye⟩
    apply hyR
    refine ⟨V, hVopen.mem_nhds hyV, ?_⟩
    intro p hp q hq hpq
    apply ex.injOn hp.1 hq.1
    apply e.injOn hp.2 hq.2
    rw [heF]
    change ey (f (ex.symm (ex p))) = ey (f (ex.symm (ex q)))
    rw [ex.left_inv hp.1, ex.left_inv hq.1, hpq]
  · rintro rfl
    exact ⟨hxW, hx⟩

