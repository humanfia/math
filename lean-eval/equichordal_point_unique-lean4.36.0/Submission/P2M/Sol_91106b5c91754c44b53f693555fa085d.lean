import Submission.P2M.Context_36d7c40fedfc45478f06cf060932adc7
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic
import Submission.Theorems.Thm_Geometry_Equichordal_bounded_holomorphic_escaping_ray_avoiding_countable
                                        
                                                 
                                                
                                                 
                                                  
                                             
                                                                                            

open Topology Filter Set
open scoped Manifold
set_option autoImplicit false

theorem _root_.P2M_Sol_91106b5c91754c44b53f693555fa085d.solution
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
    (f : M → ℂ) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hbound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (A : Set ℂ) (hA : A.Countable)
    (hlimits : ∀ F : ℝ → M, Continuous F →
      (∀ x : M, ¬Tendsto F atTop (𝓝 x)) →
      ∀ c : ℂ, Tendsto (fun t => f (F t)) atTop (𝓝 c) → c ∈ A) :
    IsLocallyConstant f := by
  classical
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  apply (IsLocallyConstant.iff_eventually_eq f).mpr
  intro x
  by_contra hx
  let C : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let : Nonempty C := ⟨⟨x, mem_connectedComponent⟩⟩
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp
    (show IsPreconnected (C : Set M) from isPreconnected_connectedComponent)
  let g : C → ℂ := fun y => f y.val
  have hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g :=
    hf.comp ((contMDiff_subtype_val (n := 1)).mdifferentiable (by decide))
  have hgbound : ∃ B : ℝ, ∀ y : C, ‖g y‖ ≤ B := by
    obtain ⟨B, hB⟩ := hbound
    exact ⟨B, fun y => hB y.val⟩
  have hgnonconstant : ¬∃ c : ℂ, ∀ y : C, g y = c := by
    rintro ⟨c, hc⟩
    apply hx
    filter_upwards [isOpen_connectedComponent.mem_nhds
      (mem_connectedComponent (x := x))] with y hy
    exact (hc ⟨y, hy⟩).trans (hc ⟨x, mem_connectedComponent⟩).symm
  obtain ⟨c, hcA, F, hF, hFc, hFescape⟩ :=
    Geometry.Equichordal.bounded_holomorphic_escaping_ray_avoiding_countable
      g hg hgbound hgnonconstant A hA
  let G : ℝ → M := fun t => (F t).val
  have hG : Continuous G := continuous_subtype_val.comp hF
  have hGescape : ∀ y : M, ¬Tendsto G atTop (𝓝 y) := by
    intro y hy
    have hyC : y ∈ connectedComponent x := isClosed_connectedComponent.mem_of_tendsto hy
      (Eventually.of_forall fun t => (F t).property)
    have hFy : Tendsto F atTop (𝓝 (⟨y, hyC⟩ : C)) :=
      (Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff).mpr hy
    exact hFescape ⟨y, hyC⟩ hFy
  exact hcA (hlimits G hG hGescape c hFc)

