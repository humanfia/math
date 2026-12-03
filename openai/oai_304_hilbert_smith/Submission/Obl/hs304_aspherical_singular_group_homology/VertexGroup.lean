import Submission.Obl.hs304_aspherical_singular_group_homology.CategoryLifting

/-! Reduction of a connected fundamental groupoid to its chosen vertex group. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_aspherical_singular_group_homology

open CategoryTheory

/-- Conjugate every arrow to a fixed vertex using chosen isomorphisms. -/
def vertexGroupFunctor {C : Type} [Groupoid.{0} C] (x : C) (e : ∀ y : C, x ≅ y) :
    C ⥤ SingleObj (End x) where
  obj _ := SingleObj.star (End x)
  map {y z} f := (show End x from (e y).hom ≫ f ≫ (e z).inv)
  map_id y := by
    change (e y).hom ≫ 𝟙 y ≫ (e y).inv = 𝟙 x
    simp
  map_comp {y z w} f g := by
    change (e y).hom ≫ (f ≫ g) ≫ (e w).inv =
      ((e y).hom ≫ f ≫ (e z).inv) ≫ ((e z).hom ≫ g ≫ (e w).inv)
    simp [Category.assoc]

/-- Conjugation to a vertex is fully faithful. -/
def vertexGroupFunctorFullyFaithful {C : Type} [Groupoid.{0} C]
    (x : C) (e : ∀ y : C, x ≅ y) : (vertexGroupFunctor x e).FullyFaithful where
  preimage {y z} g := (e y).inv ≫ g ≫ (e z).hom
  map_preimage {y z} g := by
    change (e y).hom ≫ ((e y).inv ≫ g ≫ (e z).hom) ≫ (e z).inv = g
    simp [Category.assoc]
  preimage_map {y z} f := by
    change (e y).inv ≫ ((e y).hom ≫ f ≫ (e z).inv) ≫ (e z).hom = f
    simp [Category.assoc]

local instance vertexGroupFunctorFull {C : Type} [Groupoid.{0} C]
    (x : C) (e : ∀ y : C, x ≅ y) : (vertexGroupFunctor x e).Full :=
  (vertexGroupFunctorFullyFaithful x e).full

local instance vertexGroupFunctorFaithful {C : Type} [Groupoid.{0} C]
    (x : C) (e : ∀ y : C, x ≅ y) : (vertexGroupFunctor x e).Faithful :=
  (vertexGroupFunctorFullyFaithful x e).faithful

/-- Paths from the basepoint supply the chosen groupoid isomorphisms. -/
def basepointIso {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (y : FundamentalGroupoid X) : FundamentalGroupoid.mk x ≅ y :=
  (Groupoid.isoEquivHom _ _).symm
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y.as))

/-- The vertex-group functor with Mathlib's literal cubical first homotopy group. -/
def fundamentalVertexFunctor (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    FundamentalGroupoid X ⥤ SingleObj (HomotopyGroup.Pi 1 X x) :=
  vertexGroupFunctor (FundamentalGroupoid.mk x) (basepointIso x) ⋙
    (HomotopyGroup.pi1MulEquivFundamentalGroup (X := X) (x := x)).symm.toSingleObjEquiv.functor

local instance fundamentalVertexFunctorFull (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) : (fundamentalVertexFunctor X x).Full := by
  dsimp [fundamentalVertexFunctor]
  infer_instance

local instance fundamentalVertexFunctorFaithful (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) : (fundamentalVertexFunctor X x).Faithful := by
  dsimp [fundamentalVertexFunctor]
  infer_instance

/-- The nerve map from a connected fundamental groupoid to the literal first
homotopy group lifts every simplex boundary. -/
theorem fundamental_groupoid_vertex_nerve_lifting (X : Type) [TopologicalSpace X]
    (x : X) (hconn : PathConnectedSpace X) :
    ∃ p : nerve (FundamentalGroupoid X) ⟶ nerve (SingleObj (HomotopyGroup.Pi 1 X x)),
      ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p := by
  letI := hconn
  refine ⟨nerveMap (fundamentalVertexFunctor X x), fun n => ?_⟩
  apply nerveMap_boundary_lifting
  intro y
  exact ⟨FundamentalGroupoid.mk x, Subsingleton.elim _ _⟩

end Submission.Obl.hs304_aspherical_singular_group_homology
