import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Submission.Lib.PointedAlbanese
/-! Degree-zero divisors on geometric points and their values in abelian varieties.
The base change of a pointed abelian scheme uses the construction from o048, x0099,
AbelDescent.lean (d4613df).
Adapted from: here:o048
-/
namespace Submission.Lib.GeometricDivisors
open AlgebraicGeometry CategoryTheory Limits MonObj
open scoped CategoryTheory.Obj
open Submission.Lib.PointedAlbanese
universe u
/-- Base change of an abelian scheme as a bundled abelian scheme. -/
noncomputable abbrev baseChange {S T : Scheme.{u}} (i : T ⟶ S) (A : AbelianScheme S) :
    AbelianScheme T where
  group := (Over.pullback i).mapGrp.obj A.group
  smooth := by
    have := A.smooth
    exact inferInstanceAs (Smooth (pullback.snd _ _))
  proper := by
    have := A.proper
    exact inferInstanceAs (IsProper (pullback.snd _ _))
  connected := by
    have := A.connected
    exact inferInstanceAs (GeometricallyConnected (pullback.snd _ _))
  commutative := by
    have := A.commutative
    exact inferInstanceAs (IsCommMonObj ((Over.pullback i).obj A.group.X))
/-- The induced section after base change of a pointed scheme. -/
noncomputable def pullSection {S T : Scheme.{u}} (i : T ⟶ S) {X : Over S}
    (c : Over.mk (𝟙 S) ⟶ X) : Over.mk (𝟙 T) ⟶ (Over.pullback i).obj X :=
  Functor.LaxMonoidal.ε (Over.pullback i) ≫ (Over.pullback i).map c
variable {K : Type u} [Field K]
/-- The geometric point of the base corresponding to the algebraic closure. -/
noncomputable abbrev geometricPoint (K : Type u) [Field K] :
    Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
/-- Points of a variety over the algebraic closure of its base field. -/
abbrev Points (X : Over (Spec (.of K))) := Over.mk (geometricPoint K) ⟶ X
/-- Finite integral combinations of geometric points whose coefficients sum to zero. -/
noncomputable abbrev DivisorZero (X : Over (Spec (.of K))) : AddSubgroup (Points X →₀ ℤ) :=
  (Finsupp.liftAddHom fun _ : Points X ↦ AddMonoidHom.id ℤ).ker
/-- Sum of the images of a divisor, with multiplicities. The group law on morphisms
to a group object is written multiplicatively. -/
noncomputable def value {X : Over (Spec (.of K))} (A : AbelianScheme (Spec (.of K)))
    (f : X ⟶ A.group.X) (D : DivisorZero X) : Points A.group.X :=
  letI := A.commutative
  D.val.prod fun x n ↦ (x ≫ f) ^ n
/-- The degree-zero relations among the images of the geometric points. -/
def relations {X : Over (Spec (.of K))} (A : AbelianScheme (Spec (.of K)))
    (f : X ⟶ A.group.X) : Set (DivisorZero X) := {D | value A f D = 1}
/-- A degree-zero divisor is principal when its coefficients at geometric points
are the orders of a single nonzero rational function on the geometric fiber. -/
def IsPrincipal {X : Over (Spec (.of K))} [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] (D : DivisorZero X) : Prop :=
  let Y := pullback X.hom (geometricPoint K)
  letI : IsIntegral Y := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := X.hom)) _ _
  ∃ u : Y.functionField, u ≠ 0 ∧ ∀ x : Points X,
    let p : Spec (.of (AlgebraicClosure K)) ⟶ Y :=
      pullback.lift x.left (𝟙 _) (x.w.trans (Category.id_comp _).symm)
    D.val x = Y.ord u (p (IsLocalRing.closedPoint (AlgebraicClosure K)))
end Submission.Lib.GeometricDivisors
