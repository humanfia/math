import Submission.P2M.Context_95c027d0183540d5867bba0b6f26718d
import Submission.Theorems.Thm_Geometry_Equichordal_bounded_holomorphic_locallyConstant_of_countable_asymptotic_values
import Mathlib.Geometry.Manifold.Algebra.LieGroup
                                                                                                           
                                                 

open Geometry.Equichordal Topology Filter Set
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_c210f476af554975be8de2ef053d41df.solution {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (g : M → ℂ) (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g)
    (hg0 : ∀ x, g x ≠ 0)
    (hbound : ∃ B : ℝ, ∀ x, ‖(g x)⁻¹‖ ≤ B)
    (A : Set ℂ) (hA : A.Countable)
    (hescape : ∀ F : ℝ → M, Continuous F → ∀ c : ℂ,
      Tendsto (g ∘ F) atTop (𝓝 c) →
      (∀ x : M, ¬ Tendsto F atTop (𝓝 x)) → c ∈ A) :
    IsLocallyConstant g := by
  classical
  have hinv : IsLocallyConstant (fun x => (g x)⁻¹) := by
    apply bounded_holomorphic_locallyConstant_of_countable_asymptotic_values
      (fun x => (g x)⁻¹) ((hg.inv₀ hg0).mdifferentiable (by simp)) hbound
      (insert 0 ((fun z : ℂ => z⁻¹) '' A)) ((hA.image _).insert 0)
    intro F hF hno c hc
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · apply Or.inr
      refine ⟨c⁻¹, hescape F hF c⁻¹ ?_ hno, inv_inv c⟩
      simpa only [Function.comp_def, inv_inv] using hc.inv₀ hc0
  simpa only [Function.comp_def, inv_inv] using hinv.comp (fun z : ℂ => z⁻¹)

