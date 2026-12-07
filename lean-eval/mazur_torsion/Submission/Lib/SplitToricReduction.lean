-- Adapted from: here:o093
import Mathlib
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Submission.Lib.PointedAlbanese
namespace Submission.Lib.SplitToricReduction
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory IsLocalRing
open Submission.Lib.PointedAlbanese
open scoped CategoryTheory.Obj
noncomputable section
abbrev wittRing (p : ℕ) [Fact p.Prime] := WittVector p (AlgebraicClosure (ZMod p))
scoped instance wittCharZero (p : ℕ) [Fact p.Prime] : CharZero (wittRing p) := by
  let e := (WittVector.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).comp
    (WittVector.equiv p).symm.toRingHom
  exact charZero_of_injective_ringHom (f := e)
    ((WittVector.map_injective _ (algebraMap (ZMod p) _).injective).comp
      (WittVector.equiv p).symm.injective : Function.Injective e)
variable (R K : Type) [CommRing R] [IsDomain R] [Field K] [CharZero K] [Algebra R K]
  [IsFractionRing R K]
abbrev genericFiber {B : Type} [CommRing B] [Algebra B K] :=
  Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap B K)))
/-- A smooth separated quasicompact integral group model whose marked generic
fiber is the given rational abelian variety. -/
structure Model (A : AbelianScheme (Spec (.of ℚ))) where
  group : Grp (Over (Spec (.of R)))
  smooth : Smooth group.X.hom
  separated : IsSeparated group.X.hom
  qc : QuasiCompact group.X.hom
  commutative : IsCommMonObj group.X
  mark : (genericFiber K).mapGrp.obj group ≅ (genericFiber K).mapGrp.obj A.group
  extend : ∀ (W : Over (Spec (.of R))), Smooth W.hom →
    Function.Surjective (fun g : W ⟶ group.X ↦ (genericFiber K).map g)
variable {R K}
abbrev splitTorus (k : Type) [Field k] (L : Type) [AddCommGroup L] : Grp (Over (Spec (.of k))) :=
  (hopfSpec (.of k)).obj (.op (CommHopfAlgCat.of k (AddMonoidAlgebra k L)))
/-- A split torus identified with the entire identity component of a group
scheme over the residue field. -/
structure Component {k : Type} [Field k] (G : Grp (Over (Spec (.of k))))
    (L : Type) [AddCommGroup L] where
  inclusion : splitTorus k L ⟶ G
  immersion : IsOpenImmersion inclusion.hom.hom.left
  range_eq : Set.range inclusion.hom.hom.left =
    connectedComponent ((1 : 𝟙_ (Over (Spec (.of k))) ⟶ G.X).left (closedPoint k))
/-- Purely toric reduction at the level prime. The rank of the character
lattice is intrinsic to the presented identity component. -/
structure AtLevel (p : ℕ) [Fact p.Prime] (A : AbelianScheme (Spec (.of ℚ))) where
  lattice : Type
  [group : AddCommGroup lattice]
  [free : Module.Free ℤ lattice]
  [finite : Module.Finite ℤ lattice]
  model : Model (wittRing p) (FractionRing (wittRing p)) A
  component : Component ((Over.pullback (Spec.map (CommRingCat.ofHom (residue (wittRing p))))).mapGrp.obj
    model.group) lattice
end
end Submission.Lib.SplitToricReduction
