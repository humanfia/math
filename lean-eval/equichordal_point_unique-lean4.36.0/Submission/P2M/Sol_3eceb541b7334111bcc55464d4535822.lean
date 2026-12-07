import Submission.P2M.Context_366d55315437479587ceaaa02d61cc5e
import Submission.Theorems.Thm_Geometry_Equichordal_closed_open_map_connected_components_fiber_bound
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_eq_const_of_eventuallyEq
import Mathlib.Geometry.Manifold.ContMDiff.Basic
                                                                                         
                                                                                 
                                                

open Geometry.Equichordal Filter Set Topology
open scoped Manifold

theorem _root_.P2M_Sol_3eceb541b7334111bcc55464d4535822.solution {M N B : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace B]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    [PreconnectedSpace B]
    (q : M → B) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (b : B) (c : N) :
    (∀ x : M, ¬ ∀ᶠ t in 𝓝 x, f t = c) ↔
      ∀ x : M, q x = b → ¬ ∀ᶠ t in 𝓝 x, f t = c := by
  constructor
  · exact fun h x _ => h x
  intro havoid x hx
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have honto := (closed_open_map_connected_components_fiber_bound q hclosed hopen).1
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
    (show IsPreconnected (U : Set M) from isPreconnected_connectedComponent)
  have hval : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Subtype.val : U → M) :=
    (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := 1)).mdifferentiable (by decide)
  let a : U := ⟨x, mem_connectedComponent⟩
  have hta : Tendsto (Subtype.val : U → M) (𝓝 a) (𝓝 x) :=
    (continuous_subtype_val : Continuous (Subtype.val : U → M)).continuousAt.tendsto
  have hlu : ∀ᶠ t : U in 𝓝 a, f t.val = c :=
    hta.eventually hx
  have hconst := mdifferentiable_eq_const_of_eventuallyEq (fun t : U => f t.val)
    (hf.comp hval) a c hlu
  obtain ⟨z, hzx, hzb⟩ : b ∈ q '' connectedComponent x := by
    rw [honto x]
    trivial
  apply havoid z hzb
  filter_upwards [isOpen_connectedComponent.mem_nhds hzx] with y hy
  exact hconst ⟨y, hy⟩

