import Submission.P2M.Context_d24a8cf7419b4dd1939ed8eedd6fc8ec
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
                                                            
                                                
                                                    
                                                          
                                              
                     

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

private theorem scalePolynomial_mul (a b : ℂ) (p : ℂ[X]) :
    scalePolynomial a (scalePolynomial b p) =
      scalePolynomial (a * b) p := by
  change (p.comp (Polynomial.C b * Polynomial.X)).comp
      (Polynomial.C a * Polynomial.X) =
    p.comp (Polynomial.C (a * b) * Polynomial.X)
  rw [Polynomial.comp_assoc]
  congr 1
  simp
  ring

private theorem scaleRatFunc_mul
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (f : RatFunc ℂ) :
    scaleRatFunc a ha (scaleRatFunc b hb f) =
      scaleRatFunc (a * b) (mul_ne_zero ha hb) f := by
  induction f using RatFunc.induction_on with
  | f p q hq =>
      simp only [map_div₀, scaleRatFunc_algebraMap]
      congr 1
      · exact congrArg (algebraMap ℂ[X] (RatFunc ℂ))
          (scalePolynomial_mul a b p)
      · exact congrArg (algebraMap ℂ[X] (RatFunc ℂ))
          (scalePolynomial_mul a b q)

private theorem scaleRatFunc_one (f : RatFunc ℂ) :
    scaleRatFunc 1 one_ne_zero f = f := by
  induction f using RatFunc.induction_on with
  | f p q hq =>
      simp only [map_div₀, scaleRatFunc_algebraMap]
      have hp : scalePolynomial 1 p = p := by
        change p.comp (Polynomial.C 1 * Polynomial.X) = p
        simp
      have hq' : scalePolynomial 1 q = q := by
        change q.comp (Polynomial.C 1 * Polynomial.X) = q
        simp
      rw [hp, hq']

private theorem scaleRatFunc_inv_cancel
    (a : ℂ) (ha : a ≠ 0) (f : RatFunc ℂ) :
    scaleRatFunc a⁻¹ (inv_ne_zero ha) (scaleRatFunc a ha f) = f := by
  rw [scaleRatFunc_mul]
  simpa only [inv_mul_cancel₀ ha] using scaleRatFunc_one f

end Geometry.Equichordal

theorem _root_.P2M_Sol_b6cb90ea5e6f47798465769b371dd0a9.solution {μ b : ℂ} (hμ : μ ≠ 0) (hb : b ≠ 0)
    {X W A f R : RatFunc ℂ}
    (hinverse : f * W = 1)
    (hcross : (scaleRatFunc μ hμ X - RatFunc.C b) * scaleRatFunc μ hμ W =
      (scaleRatFunc μ hμ X + RatFunc.C b) * W)
    (hshift : scaleRatFunc μ hμ X = -X + A)
    (hRfD : R * A = f) :
    reciprocalDifference f μ hμ = (2 * RatFunc.C b * R)⁻¹ := by
  have hB : RatFunc.C b ≠ 0 := by
    simpa only [map_zero] using RatFunc.C_injective.ne hb
  have hf : f ≠ 0 := by
    intro hf
    have h := hinverse
    rw [hf, zero_mul] at h
    exact zero_ne_one h
  have hfPlus :
      scaleRatFunc μ hμ f *
          scaleRatFunc μ hμ W = 1 := by
    have h := congrArg (scaleRatFunc μ hμ) hinverse
    simpa only [map_mul, map_one] using h
  have hfMinus :
      scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f *
          scaleRatFunc μ⁻¹ (inv_ne_zero hμ) W = 1 := by
    have h := congrArg
      (scaleRatFunc μ⁻¹ (inv_ne_zero hμ)) hinverse
    simpa only [map_mul, map_one] using h
  have hcrossMinus :
      (X - RatFunc.C b) * W =
        (X + RatFunc.C b) *
          scaleRatFunc μ⁻¹ (inv_ne_zero hμ) W := by
    have h := congrArg
      (scaleRatFunc μ⁻¹ (inv_ne_zero hμ)) hcross
    simp only [map_mul, map_sub, map_add, scaleRatFunc_C] at h
    rw [scaleRatFunc_inv_cancel, scaleRatFunc_inv_cancel] at h
    exact h
  have hrelMinus :
      scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f *
          (X - RatFunc.C b) =
        f * (X + RatFunc.C b) := by
    calc
      scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f *
          (X - RatFunc.C b) =
        scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f *
          (X - RatFunc.C b) * (f * W) := by
            rw [hinverse]
            ring
      _ = scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f * f *
          ((X - RatFunc.C b) * W) := by ring
      _ = scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f * f *
          ((X + RatFunc.C b) *
            scaleRatFunc μ⁻¹ (inv_ne_zero hμ) W) := by
            rw [hcrossMinus]
      _ = f * (X + RatFunc.C b) *
          (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f *
            scaleRatFunc μ⁻¹ (inv_ne_zero hμ) W) := by
            ring
      _ = f * (X + RatFunc.C b) := by
            rw [hfMinus]
            ring
  have hrelPlus :
      f *
          (scaleRatFunc μ hμ X - RatFunc.C b) =
        scaleRatFunc μ hμ f *
          (scaleRatFunc μ hμ X + RatFunc.C b) := by
    calc
      f *
          (scaleRatFunc μ hμ X - RatFunc.C b) =
        f *
          (scaleRatFunc μ hμ X - RatFunc.C b) *
            (scaleRatFunc μ hμ f *
              scaleRatFunc μ hμ W) := by
                rw [hfPlus]
                ring
      _ = f * scaleRatFunc μ hμ f *
          ((scaleRatFunc μ hμ X - RatFunc.C b) *
            scaleRatFunc μ hμ W) := by ring
      _ = f * scaleRatFunc μ hμ f *
          ((scaleRatFunc μ hμ X + RatFunc.C b) *
            W) := by
                rw [hcross]
      _ = scaleRatFunc μ hμ f *
          (scaleRatFunc μ hμ X + RatFunc.C b) *
            (f * W) := by
                ring
      _ = scaleRatFunc μ hμ f *
          (scaleRatFunc μ hμ X + RatFunc.C b) := by
                rw [hinverse]
                ring
  have hminus :
      scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f ≠ 0 := by
    intro hzero
    have heq := sub_eq_zero.mp hzero
    have h := hrelMinus
    rw [heq] at h
    have hcancel := mul_left_cancel₀ hf h
    have htwo : (2 : RatFunc ℂ) * RatFunc.C b = 0 := by
      calc
        (2 : RatFunc ℂ) * RatFunc.C b =
            (X + RatFunc.C b) -
              (X - RatFunc.C b) := by ring
        _ = 0 := by rw [hcancel]; ring
    exact hB ((mul_eq_zero.mp htwo).resolve_left (by norm_num))
  have hplus :
      f - scaleRatFunc μ hμ f ≠ 0 := by
    intro hzero
    have heq := sub_eq_zero.mp hzero
    have h := hrelPlus
    rw [← heq] at h
    have hcancel := mul_left_cancel₀ hf h
    have htwo : (2 : RatFunc ℂ) * RatFunc.C b = 0 := by
      calc
        (2 : RatFunc ℂ) * RatFunc.C b =
            (scaleRatFunc μ hμ X + RatFunc.C b) -
              (scaleRatFunc μ hμ X - RatFunc.C b) := by
                ring
        _ = 0 := by rw [hcancel]; ring
    exact hB ((mul_eq_zero.mp htwo).resolve_left (by norm_num))
  have hxCross :
      (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f) * X =
        RatFunc.C b *
          (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f + f) := by
    linear_combination hrelMinus
  have hxPlusCross :
      (f - scaleRatFunc μ hμ f) *
          scaleRatFunc μ hμ X =
        RatFunc.C b *
          (f + scaleRatFunc μ hμ f) := by
    linear_combination hrelPlus
  have hx : X =
      RatFunc.C b *
        (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f + f) /
          (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f) := by
    apply (eq_div_iff hminus).2
    simpa [mul_comm] using hxCross
  have hxPlus : scaleRatFunc μ hμ X =
      RatFunc.C b *
        (f + scaleRatFunc μ hμ f) /
          (f - scaleRatFunc μ hμ f) := by
    apply (eq_div_iff hplus).2
    simpa [mul_comm] using hxPlusCross
  have hshift : A = X + scaleRatFunc μ hμ X := by
    calc
      A = X + (-X + A) := by ring
      _ = X + scaleRatFunc μ hμ X := by
        rw [← hshift]
  have hD : A =
      2 * RatFunc.C b * f *
        ((scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f)⁻¹ +
          (f - scaleRatFunc μ hμ f)⁻¹) := by
    calc
      A = X + scaleRatFunc μ hμ X := hshift
      _ = (RatFunc.C b *
            (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f + f) /
              (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f)) +
          scaleRatFunc μ hμ X :=
            congrArg (fun z => z + scaleRatFunc μ hμ X) hx
      _ = (RatFunc.C b *
            (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f + f) /
              (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f)) +
          (RatFunc.C b *
            (f + scaleRatFunc μ hμ f) /
              (f - scaleRatFunc μ hμ f)) :=
            congrArg
              (fun z => RatFunc.C b *
                (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f + f) /
                  (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f) + z)
              hxPlus
      _ = _ := by
        field_simp [hminus, hplus]
        ring
  have hunit :
      (2 * RatFunc.C b * R) *
        ((scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f)⁻¹ +
          (f - scaleRatFunc μ hμ f)⁻¹) = 1 := by
    apply (mul_left_cancel₀ hf)
    calc
      f * ((2 * RatFunc.C b * R) *
          ((scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f)⁻¹ +
            (f - scaleRatFunc μ hμ f)⁻¹)) =
        R * (2 * RatFunc.C b * f *
          ((scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f)⁻¹ +
            (f - scaleRatFunc μ hμ f)⁻¹)) := by ring
      _ = R * A := by rw [← hD]
      _ = f := hRfD
      _ = f * 1 := by ring
  have hRD :
      (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f)⁻¹ +
          (f - scaleRatFunc μ hμ f)⁻¹ =
        (2 * RatFunc.C b * R)⁻¹ :=
    eq_inv_of_mul_eq_one_right hunit
  exact hRD

