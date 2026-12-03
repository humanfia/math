import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveFlatFunctor
import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveCoherence
import Submission.Obl.hs304_compactification_image_descent.Calculus

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compactification_image_descent
noncomputable section

local instance flatCoherenceChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance flatCoherenceTriangulated {X : TestSpace} (B : LocalCategoryData X) : B.objects.IsTriangulated := B.triangulated

variable {X : TestSpace} (B : LocalCategoryData X)
  (D : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory B))
  [D.reflexive.IsTriangulated]
  (hTest : ∀ A : TestCategory X.top, D.reflexive ((coreToLocal B).obj A))
  [D.functor.Additive] [D.functor.CommShift ℤ]

section Identity
variable (F : BidualityFunctor D D)
  [F.functor.Additive] [F.functor.CommShift ℤ] [F.functor.IsTriangulated]
  [NatTrans.CommShift F.comparison.hom ℤ]

/-- The given identity law descends to the actual ambient local category. -/
def flatIdentityComparison (e : DualityFunctor.IdentityComparison F.native) :
    DualityFunctor.IdentityComparison
      (flatExactFunctor B D hTest B D hTest F).toDualityFunctor := by
  apply CompatibleIso.toIdentityComparison
  apply CompatibleIso.cancelRight (flatToReflexiveNative B D hTest)
    (flatToReflexiveFullyFaithful B D hTest)
  exact CompatibleIso.trans (flatExactFunctorComparison B D hTest B D hTest F)
    (CompatibleIso.trans
      (CompatibleIso.whiskerLeft (flatToReflexiveNative B D hTest)
        (CompatibleIso.ofIdentityComparison e))
      (CompatibleIso.trans (CompatibleIso.compId (flatToReflexiveNative B D hTest))
        (CompatibleIso.symm (CompatibleIso.idComp (flatToReflexiveNative B D hTest)))))
end Identity

variable {Y : TestSpace} (B' : LocalCategoryData Y)
  (E : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory B'))
  [E.reflexive.IsTriangulated]
  (hTest' : ∀ A : TestCategory Y.top, E.reflexive ((coreToLocal B').obj A))
  [E.functor.Additive] [E.functor.CommShift ℤ]
  {Z : TestSpace} (B'' : LocalCategoryData Z)
  (H : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory B''))
  [H.reflexive.IsTriangulated]
  (hTest'' : ∀ A : TestCategory Z.top, H.reflexive ((coreToLocal B'').obj A))
  [H.functor.Additive] [H.functor.CommShift ℤ]
  (F : BidualityFunctor D E) (G : BidualityFunctor E H)
  [F.functor.Additive] [F.functor.CommShift ℤ] [F.functor.IsTriangulated]
  [NatTrans.CommShift F.comparison.hom ℤ]
  [G.functor.Additive] [G.functor.CommShift ℤ] [G.functor.IsTriangulated]
  [NatTrans.CommShift G.comparison.hom ℤ]

/-- Realizing a composite agrees with the composite of its two given realizations. -/
def flatCompositeToReflexive : DualityFunctor.CompatibleIso
    (((flatExactFunctor B D hTest B' E hTest' F).toDualityFunctor.comp
        (flatExactFunctor B' E hTest' B'' H hTest'' G).toDualityFunctor).comp
      (flatToReflexiveNative B'' H hTest''))
    ((flatToReflexiveNative B D hTest).comp (F.native.comp G.native)) := by
  let A := (flatExactFunctor B D hTest B' E hTest' F).toDualityFunctor
  let A' := (flatExactFunctor B' E hTest' B'' H hTest'' G).toDualityFunctor
  let R := flatToReflexiveNative B D hTest
  let R' := flatToReflexiveNative B' E hTest'
  let R'' := flatToReflexiveNative B'' H hTest''
  exact CompatibleIso.trans (CompatibleIso.assoc A A' R'')
    (CompatibleIso.trans
      (CompatibleIso.whiskerLeft A
        (flatExactFunctorComparison B' E hTest' B'' H hTest'' G))
      (CompatibleIso.trans (CompatibleIso.symm (CompatibleIso.assoc A R' G.native))
        (CompatibleIso.trans
          (CompatibleIso.whiskerRight
            (flatExactFunctorComparison B D hTest B' E hTest' F) G.native)
          (CompatibleIso.assoc R F.native G.native))))

section Composition
variable (K : BidualityFunctor D H)
  [K.functor.Additive] [K.functor.CommShift ℤ] [K.functor.IsTriangulated]
  [NatTrans.CommShift K.comparison.hom ℤ]

/-- Composition keeps the specified pairing-compatible comparison after flattening. -/
def flatCompositionComparison
    (e : DualityFunctor.CompatibleIso (F.native.comp G.native) K.native) :
    DualityFunctor.CompatibleIso
      ((flatExactFunctor B D hTest B' E hTest' F).toDualityFunctor.comp
        (flatExactFunctor B' E hTest' B'' H hTest'' G).toDualityFunctor)
      (flatExactFunctor B D hTest B'' H hTest'' K).toDualityFunctor := by
  apply CompatibleIso.cancelRight (flatToReflexiveNative B'' H hTest'')
    (flatToReflexiveFullyFaithful B'' H hTest'')
  exact CompatibleIso.trans (flatCompositeToReflexive B D hTest B' E hTest' B'' H hTest'' F G)
    (CompatibleIso.trans (CompatibleIso.whiskerLeft (flatToReflexiveNative B D hTest) e)
      (CompatibleIso.symm (flatExactFunctorComparison B D hTest B'' H hTest'' K)))

end Composition

variable {U : TestSpace} (B''' : LocalCategoryData U)
  (E' : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory B'''))
  [E'.reflexive.IsTriangulated]
  (hTest''' : ∀ A : TestCategory U.top, E'.reflexive ((coreToLocal B''').obj A))
  [E'.functor.Additive] [E'.functor.CommShift ℤ]
  (I : BidualityFunctor D E') (J : BidualityFunctor E' H)
  [I.functor.Additive] [I.functor.CommShift ℤ] [I.functor.IsTriangulated]
  [NatTrans.CommShift I.comparison.hom ℤ]
  [J.functor.Additive] [J.functor.CommShift ℤ] [J.functor.IsTriangulated]
  [NatTrans.CommShift J.comparison.hom ℤ]

/-- A proper/open pairing-compatible square descends with its original comparison. -/
def flatCoherenceSquare
    (e : DualityFunctor.CompatibleIso (F.native.comp G.native) (I.native.comp J.native)) :
    DualityFunctor.CompatibleIso
      ((flatExactFunctor B D hTest B' E hTest' F).toDualityFunctor.comp
        (flatExactFunctor B' E hTest' B'' H hTest'' G).toDualityFunctor)
      ((flatExactFunctor B D hTest B''' E' hTest''' I).toDualityFunctor.comp
        (flatExactFunctor B''' E' hTest''' B'' H hTest'' J).toDualityFunctor) := by
  apply CompatibleIso.cancelRight (flatToReflexiveNative B'' H hTest'')
    (flatToReflexiveFullyFaithful B'' H hTest'')
  exact CompatibleIso.trans (flatCompositeToReflexive B D hTest B' E hTest' B'' H hTest'' F G)
    (CompatibleIso.trans (CompatibleIso.whiskerLeft (flatToReflexiveNative B D hTest) e)
      (CompatibleIso.symm
        (flatCompositeToReflexive B D hTest B''' E' hTest''' B'' H hTest'' I J)))

end
end Submission.Obl.hs304_local_verdier_theory_exists
