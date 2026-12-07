import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.RingDivision

namespace Geometry.Equichordal
open Polynomial

noncomputable def scalePolynomial (μ : ℂ) : ℂ[X] →+* ℂ[X] :=
  Polynomial.compRingHom (Polynomial.C μ * Polynomial.X)

noncomputable def scaleRatFunc (μ : ℂ) (hμ : μ ≠ 0) :
    RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (scalePolynomial μ) (by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_iff_ne_zero.mpr hμ)).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hp))

structure RatIdentitiesP8 (μ b : ℝ)
    (X W D : RatFunc ℂ) : Prop where
  μ_ne_zero : (μ : ℂ) ≠ 0
  direction : D^2 * (1 + W^2) = 1
  xShift : scaleRatFunc (μ : ℂ) μ_ne_zero X = -X + D
  cross :
    (scaleRatFunc (μ : ℂ) μ_ne_zero X - RatFunc.C (b : ℂ)) *
        scaleRatFunc (μ : ℂ) μ_ne_zero W =
      (scaleRatFunc (μ : ℂ) μ_ne_zero X + RatFunc.C (b : ℂ)) * W

noncomputable def rescaleRat (e : ℂˣ) (f : RatFunc ℂ) : RatFunc ℂ :=
  scaleRatFunc (e : ℂ) e.ne_zero f

noncomputable def reciprocalDifference
    (f : RatFunc ℂ) (μ : ℂ) (hμ : μ ≠ 0) :
    RatFunc ℂ :=
  (scaleRatFunc μ⁻¹ (inv_ne_zero hμ) f - f)⁻¹ +
    (f - scaleRatFunc μ hμ f)⁻¹

noncomputable def ratFiniteOrder (a : ℂ) (f : RatFunc ℂ) : ℤ :=
  (Polynomial.rootMultiplicity a f.num : ℤ) -
    (Polynomial.rootMultiplicity a f.denom : ℤ)

noncomputable def ratOrderAtInfinity (f : RatFunc ℂ) : ℤ := -f.intDegree

noncomputable def standardF : RatFunc ℂ :=
  ((RatFunc.X : RatFunc ℂ) - RatFunc.X⁻¹) / RatFunc.C 2

noncomputable def standardRf : RatFunc ℂ :=
  ((RatFunc.X : RatFunc ℂ) + RatFunc.X⁻¹) / RatFunc.C 2

end Geometry.Equichordal
