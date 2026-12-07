import Submission.Lib.PointedAlbanese
namespace Submission.Lib.AbelSum
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.PointedAlbanese
universe u
variable {S : Scheme.{u}} {U : Over S}
/-- The sum of the values at the coordinates of an ordered tuple.
The group law on scheme morphisms is written multiplicatively. -/
noncomputable def sumMap (A : AbelianScheme S) (a : U ⟶ A.group.X) (n : ℕ) :
    piObj (fun _ : Fin n => U) ⟶ A.group.X :=
  letI := A.commutative
  Finset.univ.prod (fun i : Fin n => Pi.π (fun _ : Fin n => U) i ≫ a)
end Submission.Lib.AbelSum
