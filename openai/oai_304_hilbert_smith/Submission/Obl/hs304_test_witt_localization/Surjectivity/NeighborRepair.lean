-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/NeighborRepair.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_test_witt_localization.Surjectivity.ConeComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304TranslatedDuality

universe u v u' v'

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ m : ℤ, (shiftFunctor A m).Additive]
  [Pretriangulated A] [IsTriangulated A] [HasBinaryBiproducts A] [Linear ℚ A]
  {C : Type u'} [Category.{v'} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C]
  {D : Duality A} {E : Duality C}

/-- A neighboring cone with a lagrangian killed by the localization supplies
an actual original-degree form lift. -/
theorem form_lift_of_killed_neighbor_lagrangian (hD : D.IsExact)
    (F : ExactDualityFunctor D E) {N X : A}
    (n : N ⟶ X) (p : X ⟶ D.obj X) (v : D.obj X ⟶ N⟦(1 : ℤ)⟧)
    (hp : p = (D.eta X).hom ≫ D.map p)
    (hT : Triangle.mk n p v ∈ distTriang A)
    (b : N⟦(1 : ℤ)⟧ ≅ (neighborDuality D hD).obj (N⟦(1 : ℤ)⟧))
    (hb : b.hom = ((neighborDuality D hD).eta (N⟦(1 : ℤ)⟧)).hom ≫
      (neighborDuality D hD).map b.hom)
    (hv : b.hom ≫ (neighborDuality D hD).map v =
      -(shiftFunctor A (1 : ℤ)).map n ≫ (shiftFunctor A (1 : ℤ)).map (D.eta X).hom)
    (L : (⟨N⟦(1 : ℤ)⟧, b, hb⟩ : (neighborDuality D hD).Form).Lagrangian)
    (hN : IsZero (F.functor.obj N)) (hL : IsZero (F.functor.obj L.obj))
    (B : E.Form) (s : F.functor.obj X ≅ B.obj)
    (hs : F.functor.map p ≫ (F.compare X).hom =
      s.hom ≫ B.pairing.hom ≫ E.map s.hom) :
    ∃ Q : D.Form, Nonempty (B.Isometry (F.toDualityFunctor.mapForm Q)) := by
  obtain ⟨n', p', hp', hT', hv'⟩ := repaired_cone_of_neighbor_lagrangian D hD b hb L
  have hDzero : IsZero (F.functor.obj (D.obj L.obj)) := by
    letI := E.additive
    have hzero : IsZero (E.obj (F.functor.obj L.obj)) := E.functor.map_isZero hL.op
    exact hzero.of_iso (F.compare L.obj)
  exact form_lift_of_common_killed_cone hD F n p v
    n' p' ((D.eta L.obj).inv ≫ L.inclusion) hp hp' hT hT'
    (neighborConeComparisonIso D hD b) (neighborConeComparison_square D hD n v b hb hv)
    hv' (neighborConeComparison_connecting D hD n p v b hv) hN hDzero B s hs

end Submission.Obl.hs304_test_witt_localization.Surjectivity
