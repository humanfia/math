import Submission.P2M.Context_1f28607026b349868f637b0cd6438256
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_analyticAt_chart
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.DiscreteSubset
                                                                         
                                              
                                      

open Geometry.Equichordal Filter Set Topology
open scoped Manifold

theorem _root_.P2M_Sol_4305864f75c74c83a194c781485db430.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T1Space N] [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (c : N) (hlocal : ∀ x, ¬ ∀ᶠ t in 𝓝 x, f t = c) :
    IsClosed (f ⁻¹' {c}) ∧ IsDiscrete (f ⁻¹' {c}) := by
  refine ⟨isClosed_singleton.preimage hf.continuous,
    isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_⟩
  intro x hx
  have hfx : f x = c := hx
  let ex := chartAt ℂ x
  let ey := chartAt ℂ (f x)
  let F : ℂ → ℂ := fun z => ey (f (ex.symm z))
  have hF : AnalyticAt ℂ F (ex x) := mdifferentiable_analyticAt_chart f hf x
  have hF0 : F (ex x) = ey (f x) := by
    dsimp [F]
    rw [ex.left_inv (mem_chart_source ℂ x)]
  have hn : ¬ ∀ᶠ z in 𝓝 (ex x), F z = ey (f x) := by
    intro hconstant
    have hpull := (ex.continuousAt (mem_chart_source ℂ x)).eventually hconstant
    have htarget : ∀ᶠ t in 𝓝 x, f t ∈ ey.source :=
      (hf x).continuousAt (ey.open_source.mem_nhds (mem_chart_source ℂ (f x)))
    apply hlocal x
    filter_upwards [hpull, ex.open_source.mem_nhds (mem_chart_source ℂ x), htarget]
      with t ht htx htf
    rw [← hfx]
    apply ey.injOn htf (mem_chart_source ℂ (f x))
    change ey (f (ex.symm (ex t))) = ey (f x) at ht
    rwa [ex.left_inv htx] at ht
  have hne := (hF.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hn
  have hpull := (ex.continuousAt (mem_chart_source ℂ x)).eventually
    (eventually_nhdsWithin_iff.mp hne)
  have hisolated : ∀ᶠ t in 𝓝 x, f t = c → t = x := by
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

