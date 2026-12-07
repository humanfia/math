import Submission.P2M.Context_516eee23aa5d4f91b5c33c82b3d0e9bd
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_equichordal_no_nonzero_zero
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_constant_of_square_and_no_finite_zero
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eq_iff_eventually_eval_eq
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eval_scale_cofinite
import Mathlib.Tactic
                                                                            
                                                                                      
                                                                          
                                                                    
                     

open Filter Geometry.Equichordal

theorem _root_.P2M_Sol_504018be1cdb4318b82304bd918be27f.solution {μ b : ℝ} {X W D : RatFunc ℂ}
    (hμ : μ ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0) :
    0 < ratFiniteOrder 0 W := by
  have hD : D ≠ 0 := by
    intro hz
    have hh := hP8.direction
    simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at hh
    exact zero_ne_one hh
  have hsquare : (W⁻¹ / D) ^ 2 = 1 + (W⁻¹) ^ 2 := by
    have hd : (D ^ 2)⁻¹ = 1 + W ^ 2 :=
      (eq_inv_of_mul_eq_one_right hP8.direction).symm
    rw [div_pow, div_eq_mul_inv, hd]
    field_simp [hW]
    ring
  have honly := ratfunc_equichordal_no_nonzero_zero hμ hb hP8 hW
  by_contra hpos
  have hall : ∀ a : ℂ, ratFiniteOrder a W ≤ 0 := by
    intro a
    by_contra ha
    have hapos : 0 < ratFiniteOrder a W := lt_of_not_ge ha
    exact hpos ((honly a hapos) ▸ hapos)
  obtain ⟨c, hc⟩ := ratfunc_constant_of_square_and_no_finite_zero W (W⁻¹ / D) hW hall hsquare
  have hCc : RatFunc.C c ≠ 0 := hc ▸ hW
  have hscale : scaleRatFunc (μ : ℂ) hP8.μ_ne_zero (RatFunc.C c) = RatFunc.C c := by
    apply (ratfunc_eq_iff_eventually_eval_eq _ _).mpr
    filter_upwards [ratfunc_eval_scale_cofinite (μ : ℂ) hP8.μ_ne_zero (RatFunc.C c)]
      with z hz
    simpa only [RatFunc.eval_C, RingHom.id_apply] using hz
  have hcross := hP8.cross
  simp only [hc, hscale] at hcross
  have hh := mul_right_cancel₀ hCc hcross
  have hbzero : RatFunc.C (b : ℂ) = 0 := by linear_combination -hh / 2
  have hbC : RatFunc.C (b : ℂ) ≠ 0 := by
    intro hh
    have hb0 : (b : ℂ) = 0 := RatFunc.C_injective (by simpa only [map_zero] using hh)
    exact hb.1.ne' (by exact_mod_cast hb0)
  exact hbC hbzero

