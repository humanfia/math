import Submission.P2M.Context_28095e06bd0c47679facae0cbeb6926a
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_analyticAt_chart
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.DiscreteSubset
                                                                         
                                           
                                      

open Geometry.Equichordal Filter Set
open scoped Topology Manifold

set_option autoImplicit false

theorem _root_.P2M_Sol_081a275dd9784c1a84cab3e57d61b90e.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hnonconst : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    IsOpenMap f ∧ ∀ y : N, IsDiscrete (f ⁻¹' {y}) := by
  have hn (x : M) : ¬ ∀ᶠ z in 𝓝 ((chartAt ℂ x) x),
      (chartAt ℂ (f x)) (f ((chartAt ℂ x).symm z)) =
        (chartAt ℂ (f x)) (f x) := by
    intro hlocal
    let ex := chartAt ℂ x
    let ey := chartAt ℂ (f x)
    have hpull := (ex.continuousAt (mem_chart_source ℂ x)).eventually hlocal
    have htarget : ∀ᶠ t in 𝓝 x, f t ∈ ey.source :=
      (hf x).continuousAt (ey.open_source.mem_nhds (mem_chart_source ℂ (f x)))
    apply hnonconst x
    filter_upwards [hpull, ex.open_source.mem_nhds (mem_chart_source ℂ x), htarget]
      with t ht htx htf
    apply ey.injOn htf (mem_chart_source ℂ (f x))
    change ey (f (ex.symm (ex t))) = ey (f x) at ht
    rwa [ex.left_inv htx] at ht
  constructor
  · apply isOpenMap_iff_nhds_le.mpr
    intro x
    let ex := chartAt ℂ x
    let ey := chartAt ℂ (f x)
    let F : ℂ → ℂ := fun z => ey (f (ex.symm z))
    have hF : AnalyticAt ℂ F (ex x) := mdifferentiable_analyticAt_chart f hf x
    have hF0 : F (ex x) = ey (f x) := by
      dsimp [F]
      rw [ex.left_inv (mem_chart_source ℂ x)]
    have hopen := hF.eventually_constant_or_nhds_le_map_nhds.resolve_left
      (by simpa only [hF0] using hn x)
    have hm : Filter.map F (𝓝 (ex x)) = Filter.map ey (Filter.map f (𝓝 x)) := by
      change Filter.map (ey ∘ f ∘ ex.symm) (𝓝 (ex x)) = _
      rw [← Filter.map_map, ← Filter.map_map, ex.symm_map_nhds_eq (mem_chart_source ℂ x)]
    rw [hF0, hm] at hopen
    have hback := Filter.map_mono (m := ey.symm) hopen
    rw [ey.symm_map_nhds_eq (mem_chart_source ℂ (f x)),
      Filter.map_map, Filter.map_map] at hback
    refine hback.trans_eq (Filter.map_congr ?_)
    filter_upwards [(hf x).continuousAt
      (ey.open_source.mem_nhds (mem_chart_source ℂ (f x)))] with t ht
    exact ey.left_inv ht
  · intro y
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    have hfx : f x = y := hx
    let ex := chartAt ℂ x
    let ey := chartAt ℂ (f x)
    let F : ℂ → ℂ := fun z => ey (f (ex.symm z))
    have hF : AnalyticAt ℂ F (ex x) := mdifferentiable_analyticAt_chart f hf x
    have hF0 : F (ex x) = ey (f x) := by
      dsimp [F]
      rw [ex.left_inv (mem_chart_source ℂ x)]
    have hne := (hF.eventually_eq_or_eventually_ne analyticAt_const).resolve_left
      (by simpa only [hF0] using hn x)
    have hpull := (ex.continuousAt (mem_chart_source ℂ x)).eventually
      (eventually_nhdsWithin_iff.mp hne)
    have hisolated : ∀ᶠ t in 𝓝 x, f t = y → t = x := by
      filter_upwards [hpull, ex.open_source.mem_nhds (mem_chart_source ℂ x)]
        with t ht htx hft
      by_contra htxne
      have hext : ex t ≠ ex x := fun h =>
        htxne (ex.injOn htx (mem_chart_source ℂ x) h)
      apply ht hext
      change ey (f (ex.symm (ex t))) = ey (f x)
      rw [ex.left_inv htx]
      exact congrArg ey (hft.trans hfx.symm)
    obtain ⟨U, hU, hUopen, hxU⟩ := eventually_nhds_iff.mp hisolated
    refine ⟨U, hUopen, ?_⟩
    ext t
    constructor
    · rintro ⟨htU, hft⟩
      exact hU t htU hft
    · rintro rfl
      exact ⟨hxU, hx⟩

