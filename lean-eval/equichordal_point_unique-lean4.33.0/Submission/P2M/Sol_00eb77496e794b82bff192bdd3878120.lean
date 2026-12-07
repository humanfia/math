import Submission.P2M.Context_176922b91fbf46d4a0f8e5d5ef4680a6
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_equichordal_no_nonzero_zero
import Submission.Theorems.Thm_Geometry_Equichordal_two_simple_poles_normal_form
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_laurent_square_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_reciprocalDifference_eq_inv
import Submission.Theorems.Thm_Geometry_Equichordal_reciprocalDifference_rescale
import Submission.Theorems.Thm_Geometry_Equichordal_standard_reciprocalDifference_ne
                                                            
                                                
                                                    
                                                          
                                              
                     
                                                                            
                                                                     
                                                                             
                                                                    
                                                                     
                                                                         

open Polynomial
open Geometry.Equichordal

namespace Geometry.Equichordal

private theorem scaleRatFunc_algebraMap (μ : ℂ) (hμ : μ ≠ 0) (p : ℂ[X]) :
    scaleRatFunc μ hμ (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ p) := by
  have hscale : nonZeroDivisors (Polynomial ℂ) ≤
      (nonZeroDivisors (Polynomial ℂ)).comap (scalePolynomial μ) := by
    intro q hq
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_iff_ne_zero.mpr hμ)).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hq)
  change RatFunc.mapRingHom (scalePolynomial μ) hscale
      (algebraMap ℂ[X] (RatFunc ℂ) p) = _
  rw [RatFunc.coe_mapRingHom_eq_coe_map]
  calc
    RatFunc.map (scalePolynomial μ) hscale
        (algebraMap ℂ[X] (RatFunc ℂ) p) =
      RatFunc.map (scalePolynomial μ) hscale
        (algebraMap ℂ[X] (RatFunc ℂ) p /
          algebraMap ℂ[X] (RatFunc ℂ) (1 : ℂ[X])) := by simp
    _ = algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ p) /
        algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ 1) :=
      RatFunc.map_apply_div (scalePolynomial μ) hscale p 1
    _ = _ := by simp

private theorem scaleRatFunc_C (μ : ℂ) (hμ : μ ≠ 0) (c : ℂ) :
    scaleRatFunc μ hμ (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C]
  rw [scaleRatFunc_algebraMap]
  simp [scalePolynomial, Polynomial.compRingHom]

end Geometry.Equichordal

theorem _root_.P2M_Sol_00eb77496e794b82bff192bdd3878120.solution {μ b : ℝ} {X W D : RatFunc ℂ}
    (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0)
    (hzero0 : ratFiniteOrder 0 W = 1)
    (hzeroInf : ratOrderAtInfinity W = 1) : False := by
  have hden : 0 < 1 + 2 * b := by linarith [hb.1]
  have hμpos : 0 < μ := by
    rw [hμeq]
    exact div_pos (by linarith [hb.2]) hden
  have hμlt : μ < 1 := by
    rw [hμeq]
    exact (div_lt_one hden).mpr (by linarith [hb.1])
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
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
  have hno := ratfunc_equichordal_no_nonzero_zero
    ⟨hμpos, hμlt⟩ hb hP8 hW
  obtain ⟨α, β, γ, hα, hβ, hform⟩ :=
    two_simple_poles_normal_form hW hinverse hzero0 hzeroInf hno
  obtain ⟨e, hef, heR⟩ :=
    ratfunc_laurent_square_normalization hα hβ hform hsquare
  have hid0 := reciprocalDifference_eq_inv hμc hbc
    hinverse hP8.cross hP8.xShift hRfD
  have hscalarR : (2 * b)⁻¹ = (1 + μ) / (1 - μ) := by
    rw [hμeq]
    field_simp [hb.1.ne', hden.ne']
    ring
  have hscalarC : ((2 : ℂ) * (b : ℂ))⁻¹ =
      (((1 + μ) / (1 - μ) : ℝ) : ℂ) := by
    exact_mod_cast hscalarR
  have hscalar : (2 * RatFunc.C (b : ℂ))⁻¹ =
      RatFunc.C (((1 + μ) / (1 - μ) : ℝ) : ℂ) := by
    rw [← map_ofNat RatFunc.C 2, ← map_mul, ← map_inv₀ RatFunc.C, hscalarC]
  have hid : reciprocalDifference f (μ : ℂ) hμc =
      RatFunc.C (((1 + μ) / (1 - μ) : ℝ) : ℂ) / R := by
    rw [hid0]
    calc
      (2 * RatFunc.C (b : ℂ) * R)⁻¹ =
          (2 * RatFunc.C (b : ℂ))⁻¹ / R := by
        simp [div_eq_mul_inv, mul_comm]
      _ = _ := by rw [hscalar]
  have htransport : reciprocalDifference standardF (μ : ℂ) hμc =
      RatFunc.C (((1 + μ) / (1 - μ) : ℝ) : ℂ) / rescaleRat e R := by
    rw [← hef, reciprocalDifference_rescale, hid]
    simp only [rescaleRat, map_div₀, scaleRatFunc_C]
  exact standard_reciprocalDifference_ne hμpos hμlt heR htransport

