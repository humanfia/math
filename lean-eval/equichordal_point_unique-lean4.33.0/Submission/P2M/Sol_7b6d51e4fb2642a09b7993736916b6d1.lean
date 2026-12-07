import Submission.P2M.Context_fbc0072c505340e6ab08235db87ce92d
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_equichordal_no_nonzero_zero
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_order_infinity_of_unique_simple_zero_and_square
import Submission.Theorems.Thm_Geometry_Equichordal_rational_equichordal_obstruction
import Mathlib.Tactic
                                                            
                                                                            
                                                                                                
                                                                         
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_7b6d51e4fb2642a09b7993736916b6d1.solution {μ b : ℝ} {X W D : RatFunc ℂ}
    (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0)
    (hzero0 : ratFiniteOrder 0 W = 1) : False := by
  have hden : 0 < 1 + 2 * b := by linarith [hb.1]
  have hμpos : 0 < μ := by
    rw [hμeq]
    exact div_pos (by linarith [hb.2]) hden
  have hμlt : μ < 1 := by
    rw [hμeq]
    exact (div_lt_one hden).mpr (by linarith [hb.1])
  have hD : D ≠ 0 := by
    intro hz
    have h := hP8.direction
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
    exact zero_ne_one h
  let f : RatFunc ℂ := W⁻¹
  let R : RatFunc ℂ := f / D
  have hinverse : f * W = 1 := inv_mul_cancel₀ hW
  have hRfD : R * D = f := div_mul_cancel₀ f hD
  have hDinverse : (D^2)⁻¹ = 1 + W^2 :=
    (eq_inv_of_mul_eq_one_right hP8.direction).symm
  have hsquare : R^2 = 1 + f^2 := by
    dsimp [R]
    rw [div_pow, div_eq_mul_inv, hDinverse]
    dsimp [f]
    field_simp [hW]
    ring
  have honly := ratfunc_equichordal_no_nonzero_zero ⟨hμpos, hμlt⟩ hb hP8 hW
  have hzeroInf := ratfunc_order_infinity_of_unique_simple_zero_and_square
    hW hinverse hzero0 honly hsquare
  exact rational_equichordal_obstruction hb hμeq hP8 hW hzero0 hzeroInf

