import Submission.P2M.Context_143773fa76044546a1c3d474de58d4cb
import Submission.Theorems.Thm_Geometry_Equichordal_cyclic_action_scaling_coordinate
import Submission.Theorems.Thm_Geometry_Equichordal_reciprocal_scaling_separation_bound
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
                                                                         
                                                                            
                                     
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_681a539d5db245cc801092a61e50953d.solution {X : Type*} [AddAction ℤ X]
    (s u : X → ℂ) (μ δ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ)
    (hs : ∀ x, s ((1 : ℤ) +ᵥ x) = (μ : ℂ) * s x)
    (hu : ∀ x, u ((1 : ℤ) +ᵥ x) = (μ : ℂ)⁻¹ * u x)
    (hsep : ∀ x, δ ≤ max ‖s x‖ ‖u x‖) :
    ∀ x, s x ≠ 0 ∧ u x ≠ 0 ∧ μ * δ ^ 2 ≤ ‖s x * u x‖ ∧
      ‖(s x * u x)⁻¹‖ ≤ (μ * δ ^ 2)⁻¹ ∧
      ∀ n : ℤ, s (n +ᵥ x) * u (n +ᵥ x) = s x * u x := by
  have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hμ0
  have hsall := cyclic_action_scaling_coordinate s (μ : ℂ) hμne hs
  have huall := cyclic_action_scaling_coordinate u (μ : ℂ)⁻¹ (inv_ne_zero hμne) hu
  have hμnorm : ‖(μ : ℂ)‖ = μ := by simp [abs_of_pos hμ0]
  intro x
  have hsnorm (n : ℤ) : ‖s (n +ᵥ x)‖ = μ ^ n * ‖s x‖ := by
    rw [hsall, norm_mul, norm_zpow, hμnorm]
  have hunorm (n : ℤ) : ‖u (n +ᵥ x)‖ = μ ^ (-n) * ‖u x‖ := by
    rw [huall, norm_mul, norm_zpow, norm_inv, hμnorm, inv_zpow, zpow_neg]
  obtain ⟨hspos, hupos, hprod⟩ := reciprocal_scaling_separation_bound
    μ δ ‖s x‖ ‖u x‖ hμ0 hμ1 hδ (norm_nonneg _) (norm_nonneg _)
    (fun n => by simpa only [hsnorm, hunorm] using hsep (n +ᵥ x))
  have hp : μ * δ ^ 2 ≤ ‖s x * u x‖ := by simpa only [norm_mul] using hprod
  refine ⟨norm_pos_iff.mp hspos, norm_pos_iff.mp hupos, hp, ?_, ?_⟩
  · rw [norm_inv]
    exact inv_anti₀ (mul_pos hμ0 (sq_pos_of_pos hδ)) hp
  · intro n
    rw [hsall, huall, inv_zpow]
    calc
      (μ : ℂ) ^ n * s x * (((μ : ℂ) ^ n)⁻¹ * u x) =
          ((μ : ℂ) ^ n * ((μ : ℂ) ^ n)⁻¹) * (s x * u x) := by ring
      _ = s x * u x := by rw [mul_inv_cancel₀ (zpow_ne_zero _ hμne), one_mul]

