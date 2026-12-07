import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.LimitsOver
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
namespace Submission.Lib.PointedAlbanese
open AlgebraicGeometry CategoryTheory MonObj
universe u
/-- A smooth proper commutative group scheme with geometrically connected fibers. -/
structure AbelianScheme (S : Scheme.{u}) where
  group : Grp (Over S)
  smooth : Smooth group.X.hom
  proper : IsProper group.X.hom
  connected : GeometricallyConnected group.X.hom
  commutative : IsCommMonObj group.X
/-- The map sends the chosen section to the identity. Every pointed map to an
abelian scheme factors uniquely through it by a group homomorphism. -/
def IsAlbanese {S : Scheme.{u}} {X : Over S} (c : Over.mk (𝟙 S) ⟶ X)
    (J : AbelianScheme S) (a : X ⟶ J.group.X) : Prop :=
  c ≫ a = η[J.group.X] ∧
    ∀ (B : AbelianScheme S) (f : X ⟶ B.group.X), c ≫ f = η[B.group.X] →
      ∃! h : J.group.X ⟶ B.group.X, IsMonHom h ∧ a ≫ h = f
end Submission.Lib.PointedAlbanese
