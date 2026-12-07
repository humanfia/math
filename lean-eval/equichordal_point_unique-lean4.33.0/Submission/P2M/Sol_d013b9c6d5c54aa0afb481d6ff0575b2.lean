import Submission.P2M.Context_791292eaeea246c296e875bb69adf9f9
import Submission.Theorems.Thm_Geometry_Equichordal_scaling_coordinate_proper_of_compact_band
import Mathlib.Analysis.Complex.Basic
                                                                                  
                                     

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_d013b9c6d5c54aa0afb481d6ff0575b2.solution {X : Type*} [TopologicalSpace X] [AddAction ℤ X]
    (s : X → ℂ) (hs : Continuous s) (hs0 : ∀ x, s x ≠ 0)
    (μ a : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (ha : 0 < a)
    (hscale : ∀ x, s ((1 : ℤ) +ᵥ x) = (μ : ℂ) * s x)
    (hact : ∀ n : ℤ, Continuous (fun x : X => n +ᵥ x))
    (hband : IsCompact {x | a ≤ ‖s x‖ ∧ ‖s x‖ ≤ a / μ}) :
    IsProperMap (fun x => (⟨s x, hs0 x⟩ : {z : ℂ // z ≠ 0})) := by
  have hnorm (x : X) : 0 < ‖s x‖ := norm_pos_iff.mpr (hs0 x)
  have hnormscale (x : X) : ‖s ((1 : ℤ) +ᵥ x)‖ = μ * ‖s x‖ := by
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ0]
  have hp := scaling_coordinate_proper_of_compact_band
    (fun x => ‖s x‖) hs.norm hnorm μ a hμ0 hμ1 ha hnormscale hact hband
  let r : {z : ℂ // z ≠ 0} → {t : ℝ // 0 < t} :=
    fun z => ⟨‖z.val‖, norm_pos_iff.mpr z.property⟩
  exact isProperMap_of_comp_of_t2 (hs.subtype_mk _) 
    (show Continuous r from continuous_subtype_val.norm.subtype_mk _) hp

