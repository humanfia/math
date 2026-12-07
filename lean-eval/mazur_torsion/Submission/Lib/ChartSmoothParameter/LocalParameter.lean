import Mathlib
namespace Submission.Lib.ChartSmoothParameter
open AlgebraicGeometry CategoryTheory
open scoped Polynomial
noncomputable section
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
theorem smooth_polynomial_line (R : Type u) [CommRing R] :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
    (MvPolynomial.uniqueAlgEquiv R (Fin 1))
end
end Submission.Lib.ChartSmoothParameter
