-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/SingleTrianglePlus.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Pretriangulated

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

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

/-- A triangulated property containing the last two terms of a sheaf short
exact sequence also contains its first term. -/
theorem triangulated_property_of_shortExact (P : ObjectProperty (DerivedCategory.Plus C))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : P ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₂))
    (h₃ : P ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₃)) :
    P ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁) :=
  P.ext_of_isTriangulatedClosed₁ (singleTrianglePlus hS)
    (singleTrianglePlus_distinguished hS) h₂ h₃

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
