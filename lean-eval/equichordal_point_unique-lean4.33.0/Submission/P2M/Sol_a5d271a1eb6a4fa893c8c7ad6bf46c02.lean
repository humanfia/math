import Submission.P2M.Context_a349b13a0b0345078a19db14b01d55f3
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_scalar_constant_germ_values
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_fiber_closed_discrete_of_no_constant_germ
import Mathlib.Topology.Compactness.Lindelof
                                                                                
                                                                                                  
                                            

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_a5d271a1eb6a4fa893c8c7ad6bf46c02.solution {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f : X → ℂ) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) :
    {c : ℂ | ¬ (f ⁻¹' {c}).Countable}.Countable ∧
      ∀ c : ℂ, ¬ (f ⁻¹' {c}).Countable →
        ∃ x : X, f x = c ∧ ∀ᶠ y in 𝓝 x, f y = c := by
  let C : Set X := {x | ∀ᶠ y in 𝓝 x, f y = f x}
  have hcount : (f '' C).Countable := (holomorphic_scalar_constant_germ_values f hf).2.1
  have hmem (c : ℂ) (hc : ¬ (f ⁻¹' {c}).Countable) : c ∈ f '' C := by
    by_contra hnot
    have hlocal : ∀ x : X, ¬ ∀ᶠ y in 𝓝 x, f y = c := by
      intro x hx
      apply hnot
      exact ⟨x, hx.mono (fun y hy => hy.trans hx.self_of_nhds.symm), hx.self_of_nhds⟩
    exact hc ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (mdifferentiable_fiber_closed_discrete_of_no_constant_germ
        f (hf.mdifferentiable (by simp)) c hlocal).2)
  refine ⟨hcount.mono (fun c hc => hmem c hc), ?_⟩
  intro c hc
  obtain ⟨x, hx, hxc⟩ := hmem c hc
  exact ⟨x, hxc, hx.mono (fun y hy => hy.trans hxc)⟩

