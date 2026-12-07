import Submission.P2M.Context_184e717f3f904f89ae99614ffb711913
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_analyticAt_chart
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Connected.Clopen
                                                                         
                                              
                                        

open Geometry.Equichordal Filter Metric Set
open scoped Topology Manifold

set_option autoImplicit false

-- The locus of germs with the prescribed constant value is open and closed.
theorem _root_.P2M_Sol_e94c5e7cb56c4e5498eb5724a9dd19a8.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    [PreconnectedSpace M] (f : M → N)
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (a : M) (c : N) (hlocal : ∀ᶠ x in 𝓝 a, f x = c) :
    ∀ x, f x = c := by
  let S : Set M := {x | ∀ᶠ t in 𝓝 x, f t = c}
  have hSopen : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hSclosed : IsClosed S := by
    apply isClosed_iff_nhds.mpr
    intro x hx
    let ex := chartAt ℂ x
    let ey := chartAt ℂ (f x)
    let F : ℂ → ℂ := fun z => ey (f (ex.symm z))
    have hF : AnalyticAt ℂ F (ex x) := mdifferentiable_analyticAt_chart f hf x
    have hex : Tendsto ex.symm (𝓝 (ex x)) (𝓝 x) := by
      simpa only [ex.left_inv (mem_chart_source ℂ x)] using
        (ex.symm.continuousAt (ex.map_source (mem_chart_source ℂ x))).tendsto
    have hall : ∀ᶠ z in 𝓝 (ex x),
        AnalyticAt ℂ F z ∧ z ∈ ex.target ∧ f (ex.symm z) ∈ ey.source := by
      filter_upwards [hF.eventually_analyticAt,
        ex.open_target.mem_nhds (ex.map_source (mem_chart_source ℂ x)),
        ((hf x).continuousAt.tendsto.comp hex).eventually
          (ey.open_source.mem_nhds (mem_chart_source ℂ (f x)))] with z hz hzex hzey
      exact ⟨hz, hzex, hzey⟩
    obtain ⟨r, hr, hrprop⟩ := Metric.mem_nhds_iff.mp hall
    let U : Set M := ex.source ∩ ex ⁻¹' ball (ex x) r
    have hUnhds : U ∈ 𝓝 x := inter_mem
      (ex.open_source.mem_nhds (mem_chart_source ℂ x))
      ((ex.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds (ball_mem_nhds _ hr))
    obtain ⟨t, htU, htS⟩ := hx U hUnhds
    have hft : f t = c := htS.self_of_nhds
    have hext : ex.symm (ex t) = t := ex.left_inv htU.1
    have hctarget : c ∈ ey.source := by
      have h := (hrprop htU.2).2.2
      rwa [hext, hft] at h
    have htconst : ∀ᶠ z in 𝓝 (ex t), F z = ey c := by
      have htc : Tendsto ex.symm (𝓝 (ex t)) (𝓝 t) := by
        simpa only [hext] using (ex.symm.continuousAt (ex.map_source htU.1)).tendsto
      filter_upwards [htc.eventually htS] with z hz
      exact congrArg ey hz
    have hFball : AnalyticOnNhd ℂ F (ball (ex x) r) := fun z hz => (hrprop hz).1
    have hconstant : EqOn F (fun _ => ey c) (ball (ex x) r) :=
      hFball.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected htU.2 htconst
    change ∀ᶠ t in 𝓝 x, f t = c
    filter_upwards [hUnhds] with z hz
    have hzcoord := hconstant hz.2
    have hzsource := (hrprop hz.2).2.2
    dsimp [F] at hzcoord
    rw [ex.left_inv hz.1] at hzcoord hzsource
    exact ey.injOn hzsource hctarget hzcoord
  have hSuniv : S = univ := (show IsClopen S from ⟨hSclosed, hSopen⟩).eq_univ ⟨a, hlocal⟩
  intro x
  have hx : x ∈ S := by rw [hSuniv]; trivial
  exact hx.self_of_nhds

