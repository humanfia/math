import Submission.P2M.Context_b5e7f5e522f04bc788c539ba65d631ba
import Submission.Theorems.Thm_Geometry_Equichordal_closed_open_map_connected_components_fiber_bound
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_eq_const_of_eventuallyEq
import Mathlib.Geometry.Manifold.ContMDiff.Basic
                                                                                         
                                                                                 
                                                

open Geometry.Equichordal Filter Set Topology
open scoped Manifold

theorem _root_.P2M_Sol_177a9ab443594383aa23bae923a500a6.solution {M N B : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace B]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    [PreconnectedSpace B]
    (q : M → B) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (b : B) (c : N) (havoid : ∀ x, q x = b → f x ≠ c) :
    ∀ x : M, ¬ ∀ᶠ t in 𝓝 x, f t = c := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have honto := (closed_open_map_connected_components_fiber_bound q hclosed hopen).1
  intro x hx
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
    (show IsPreconnected (U : Set M) from isPreconnected_connectedComponent)
  have hval : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Subtype.val : U → M) :=
    (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := 1)).mdifferentiable (by decide)
  have hfu : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun t : U => f t.val) :=
    hf.comp hval
  let a : U := ⟨x, mem_connectedComponent⟩
  have hta : Tendsto (Subtype.val : U → M) (𝓝 a) (𝓝 x) :=
    (continuous_subtype_val : Continuous (Subtype.val : U → M)).continuousAt.tendsto
  have hlu : ∀ᶠ t : U in 𝓝 a, f t.val = c := hta.eventually hx
  have hconst := mdifferentiable_eq_const_of_eventuallyEq (fun t : U => f t.val)
    hfu a c hlu
  obtain ⟨z, hzx, hzb⟩ : b ∈ q '' connectedComponent x := by
    rw [honto x]
    trivial
  exact havoid z hzb (hconst ⟨z, hzx⟩)

