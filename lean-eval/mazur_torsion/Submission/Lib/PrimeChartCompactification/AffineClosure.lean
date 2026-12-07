import Submission.Lib.PrimeChartCompactification.ProjectiveLine
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PolynomialAlgebra
namespace Submission.Lib.PrimeChartCompactification.AffineClosure
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct
noncomputable section
universe u
variable (R : Type u) [CommRing R]
abbrev structureMap (A : Type u) [CommRing A] [Algebra R A] :
    Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
end
end Submission.Lib.PrimeChartCompactification.AffineClosure
