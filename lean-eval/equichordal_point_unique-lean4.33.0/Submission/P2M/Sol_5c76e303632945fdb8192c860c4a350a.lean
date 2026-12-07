import Submission.P2M.Context_e2f277ea91cb49d3aa1e396d695a494c
import Submission.Theorems.Thm_Geometry_Equichordal_reciprocal_action_product_estimates
import Submission.Theorems.Thm_Geometry_Equichordal_cyclic_action_free_proper_of_scaling_coordinate
import Mathlib.Topology.Covering.Quotient
                                                                            
                                                                                        
                                         

open Geometry.Equichordal

theorem _root_.P2M_Sol_5c76e303632945fdb8192c860c4a350a.solution {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [AddAction ℤ X] [ContinuousConstVAdd ℤ X]
    (s u : X → ℂ) (hcs : Continuous s)
    (μ δ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ)
    (hs : ∀ x, s ((1 : ℤ) +ᵥ x) = (μ : ℂ) * s x)
    (hu : ∀ x, u ((1 : ℤ) +ᵥ x) = (μ : ℂ)⁻¹ * u x)
    (hsep : ∀ x, δ ≤ max ‖s x‖ ‖u x‖) :
    IsAddQuotientCoveringMap (Quotient.mk (AddAction.orbitRel ℤ X)) ℤ ∧
      T2Space (AddAction.orbitRel.Quotient ℤ X) := by
  have hdata := reciprocal_action_product_estimates s u μ δ hμ0 hμ1 hδ hs hu hsep
  have hrpos : ∀ x, 0 < ‖s x‖ := fun x => norm_pos_iff.mpr (hdata x).1
  have hrscale (x : X) : ‖s ((1 : ℤ) +ᵥ x)‖ = μ * ‖s x‖ := by
    rw [hs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ0]
  obtain ⟨hfree, hproper⟩ := cyclic_action_free_proper_of_scaling_coordinate
    (fun x => ‖s x‖) hcs.norm hrpos μ hμ0 hμ1 hrscale
  haveI : ProperlyDiscontinuousVAdd ℤ X := hproper
  haveI : IsCancelVAdd ℤ X := isCancelVAdd_iff_eq_zero_of_vadd_eq.mpr hfree
  exact ⟨isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd, inferInstance⟩

