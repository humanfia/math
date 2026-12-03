import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
Single complexes in the bounded-below derived category: the triangle of a
short exact sequence, shifts of single complexes, and the recognition of an
object with cohomology in one degree.

`singleTrianglePlus`, its distinguishedness and
`triangulated_property_of_shortExact` are adapted from session x0610 of this
LOT tree (obligation o165, branch x0610,
Submission/Lib/HS304PolyhedronCutoff/SingleTrianglePlus.lean).
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The usual short-exact-sequence triangle, inside the actual bounded-below
derived category. -/
def singleTrianglePlus {S : ShortComplex C} (hS : S.ShortExact) :
    Triangle (DerivedCategory.Plus C) :=
  Triangle.mk ((DerivedCategory.Plus.singleFunctor C 0).map S.f)
    ((DerivedCategory.Plus.singleFunctor C 0).map S.g)
    (DerivedCategory.Plus.ι.preimage
      ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₃ ≫ hS.singleδ ≫
        (shiftFunctor (DerivedCategory C) (1 : ℤ)).map
          ((DerivedCategory.Plus.singleFunctorιIso C 0).inv.app S.X₁) ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
          ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁)))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
theorem singleTrianglePlus_distinguished {S : ShortComplex C} (hS : S.ShortExact) :
    singleTrianglePlus hS ∈ distTriang (DerivedCategory.Plus C) := by
  change (DerivedCategory.Plus.ι.mapTriangle.obj (singleTrianglePlus hS)) ∈
    distTriang (DerivedCategory C)
  apply isomorphic_distinguished _ hS.singleTriangle_distinguished _
  refine Triangle.isoMk _ _
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₁)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₂)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₃) ?_ ?_ ?_
  · exact (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality S.f
  · exact (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality S.g
  · change (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.ι.preimage _) ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app
          ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁)) ≫
        (shiftFunctor (DerivedCategory C) (1 : ℤ)).map
          ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₁) = _
    rw [Functor.map_preimage]
    simp

/-- A triangulated property containing the last two terms of a short exact
sequence also contains its first term. -/
theorem triangulated_property_of_shortExact (P : ObjectProperty (DerivedCategory.Plus C))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : P ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₂))
    (h₃ : P ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₃)) :
    P ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁) :=
  P.ext_of_isTriangulatedClosed₁ (singleTrianglePlus hS)
    (singleTrianglePlus_distinguished hS) h₂ h₃

/-- Single complexes in any degree are shifts of degree-zero ones. -/
theorem prop_single_of_prop_single_zero (P : ObjectProperty (DerivedCategory.Plus C))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (A : C) (s : ℤ)
    (h : P ((DerivedCategory.Plus.singleFunctor C 0).obj A)) :
    P ((DerivedCategory.Plus.singleFunctor C s).obj A) := by
  have h' : P (((DerivedCategory.Plus.singleFunctor C 0).obj A)⟦-s⟧) := P.le_shift (-s) _ h
  exact P.prop_of_iso (((DerivedCategory.Plus.singleFunctors C).shiftIso (-s) s 0
    (by simp)).app A) h'

/-- A bounded-below derived object whose cohomology vanishes outside one degree
is the single complex of that cohomology object. -/
theorem plus_iso_single_of_homology (X : DerivedCategory.Plus C) (s : ℤ)
    (h : ∀ r : ℤ, r ≠ s → IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj X)) :
    Nonempty (X ≅ (DerivedCategory.Plus.singleFunctor C s).obj
      ((DerivedCategory.Plus.homologyFunctor C s).obj X)) := by
  have hGE : (DerivedCategory.Plus.ι.obj X).IsGE s := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    exact h i (by omega)
  have hLE : (DerivedCategory.Plus.ι.obj X).IsLE s := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact h i (by omega)
  obtain ⟨Y, ⟨e⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Plus.ι.obj X) s
  let e' : X ≅ (DerivedCategory.Plus.singleFunctor C s).obj Y :=
    DerivedCategory.Plus.ι.preimageIso
      (e ≪≫ ((DerivedCategory.Plus.singleFunctorιIso C s).app Y).symm)
  let eY : (DerivedCategory.Plus.homologyFunctor C s).obj X ≅ Y :=
    (DerivedCategory.Plus.homologyFunctor C s).mapIso e' ≪≫
      (DerivedCategory.homologyFunctor C s).mapIso
        ((DerivedCategory.Plus.singleFunctorιIso C s).app Y) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C s).app Y
  exact ⟨e' ≪≫ (DerivedCategory.Plus.singleFunctor C s).mapIso eY.symm⟩

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
