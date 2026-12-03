-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/PairingPush.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_test_witt_localization.Surjectivity.SymmetricFractions

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

universe u v u' v'

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasShift A ℤ]
  {C : Type u'} [Category.{v'} C] [Preadditive C] [HasShift C ℤ]
  {D : Duality A} {E : Duality C}

/-- An ordinary compatible comparison identifies even singular pushed pairings. -/
theorem compatibleIso_pairing (F G : DualityFunctor D E)
    (c : F.CompatibleIso G) {X : A} (p : X ⟶ D.obj X) :
    F.functor.map p ≫ (F.compare X).hom =
      (c.iso.app X).hom ≫ (G.functor.map p ≫ (G.compare X).hom) ≫
        E.map (c.iso.app X).hom := by
  rw [← c.coherent X]
  change F.functor.map p ≫ c.iso.hom.app (D.obj X) ≫ (G.compare X).hom ≫
    E.map (c.iso.app X).hom = c.iso.hom.app X ≫
      (G.functor.map p ≫ (G.compare X).hom) ≫ E.map (c.iso.app X).hom
  simpa only [Category.assoc] using congrArg
    (fun f => f ≫ (G.compare X).hom ≫ E.map (c.iso.app X).hom)
    (c.iso.hom.naturality p)

variable [HasZeroObject A] [∀ m : ℤ, (shiftFunctor A m).Additive]
  [Pretriangulated A] [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C]

/-- Transport a pushed symmetric triangle along its specified duality comparison. -/
theorem push_symmetric_triangle (F : ExactDualityFunctor D E) {N X : A}
    (n : N ⟶ X) (p : X ⟶ D.obj X) (v : D.obj X ⟶ N⟦(1 : ℤ)⟧)
    (hT : Triangle.mk n p v ∈ distTriang A) :
    letI := F.commShift
    Triangle.mk (F.functor.map n) (F.functor.map p ≫ (F.compare X).hom)
      ((F.compare X).inv ≫ F.functor.map v ≫ (F.functor.commShiftIso (1 : ℤ)).hom.app N)
      ∈ distTriang C := by
  letI := F.commShift
  let T := Triangle.mk n p v
  let S := Triangle.mk (F.functor.map n) (F.functor.map p ≫ (F.compare X).hom)
    ((F.compare X).inv ≫ F.functor.map v ≫ (F.functor.commShiftIso (1 : ℤ)).hom.app N)
  let e : S ≅ F.functor.mapTriangle.obj T := Triangle.isoMk _ _
    (Iso.refl _) (Iso.refl _) (F.compare X).symm
    (by simp [S, T]) (by simp [S, T]) (by simp [S, T])
  exact isomorphic_distinguished _ (F.distinguished T hT) _ e

end Submission.Obl.hs304_test_witt_localization.Surjectivity
