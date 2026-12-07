-- Adapted from: here:o031 (x0060, Model.lean, for the chart and its generic equivalence)
import Submission.Lib.LevelThirteenDescent
namespace Submission.Lib.LevelThirteenChartPairs
open Polynomial QuadraticAlgebra LevelThirteenDescent
noncomputable section
/-- The coefficient of the ordinate in the integral equation. -/
def hPoly (R : Type*) [CommRing R] : R[X] := X ^ 3 + X ^ 2 + 1
/-- The constant on the right of the integral equation. -/
def gPoly (R : Type*) [CommRing R] : R[X] := X * (X + 1)
/-- The affine chart with equation Z²+hZ=X(X+1). -/
abbrev Chart (R : Type*) [CommRing R] := QuadraticAlgebra R[X] (gPoly R) (-hPoly R)
/-- Replacing the rational ordinate by 2Z+h gives the integral equation. -/
def genericEquiv : AffineRing ≃ₐ[ℚ[X]] Chart ℚ :=
  changeGeneratorEquiv _ _ ((Units.map (Polynomial.C : ℚ →+* ℚ[X]).toMonoidHom)
    (Units.mk0 2 (by norm_num))) (hPoly ℚ)
    (by simp [curvePolynomial, gPoly, hPoly, map_ofNat]; ring)
    (by simp [hPoly, map_ofNat]; ring)
/-- Base change of the two polynomial coefficients of the chart. -/
def mapChart {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Chart R →+* Chart S where
  toFun u := ⟨u.re.map f, u.im.map f⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' u v := by ext <;> simp [Polynomial.map_add]
  map_mul' u v := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
      simp [gPoly, hPoly, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_neg,
        Polynomial.map_pow]
/-- Inclusion of the integral chart in the rational affine ring. -/
def toAffine : Chart ℤ →+* AffineRing :=
  genericEquiv.symm.toRingEquiv.toRingHom.comp (mapChart (Int.castRingHom ℚ))
/-- The polynomial coordinate in the integral chart. -/
def x : Chart ℤ := ⟨X, 0⟩
/-- The colength over the constant field. -/
abbrev colength (I : Ideal AffineRing) : ℕ := Module.finrank ℚ (AffineRing ⧸ I)
/-- The sections u and w/Xᵐ match modulo 2ᵏ, u is primitive at 2, and the total
pole order of w/Xᵐ at the two infinities is at most the colength of I. -/
def ChartPair (I : Ideal AffineRing) (k : ℕ) (u w : Chart ℤ) (m : ℕ) : Prop :=
  toAffine u ∈ I ∧ toAffine w ∈ I ∧ ¬(2 : Chart ℤ) ∣ u ∧
    (2 : Chart ℤ) ^ k ∣ w - x ^ m * u ∧ w.norm.natDegree ≤ colength I + 2 * m
end
end Submission.Lib.LevelThirteenChartPairs
