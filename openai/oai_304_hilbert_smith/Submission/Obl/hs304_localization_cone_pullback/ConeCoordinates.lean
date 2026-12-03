import Submission.Obl.hs304_localization_cone_pullback.ConeSumLifts
import Submission.Lib.HS304LocalizationBoundary

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304LocalizationBoundary
open Submission.Obl.hs304_shift_dense_double_relation_reflection

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]

/-- A genuine change of coordinates carries the same positive cone pairing
to the congruent symmetric morphism. -/
theorem positiveCone_congruence (D : Duality K) (hD : D.IsExact)
    {V W : K} (e : W ≅ V) (s : V ⟶ D.obj V)
    (A : (neighborDuality D hD).Form)
    (u : D.obj V ⟶ A.obj) (v : A.obj ⟶ V⟦(1 : ℤ)⟧)
    (hT : Triangle.mk s u v ∈ distTriang K)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map u =
      v ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧') :
    Triangle.mk (e.hom ≫ s ≫ D.map e.hom) (D.map e.inv ≫ u)
      (v ≫ e.inv⟦(1 : ℤ)⟧') ∈ distTriang K ∧
      A.pairing.hom ≫ (neighborDuality D hD).map (D.map e.inv ≫ u) =
        (v ≫ e.inv⟦(1 : ℤ)⟧') ≫ ((D.eta W).hom)⟦(1 : ℤ)⟧' := by
  constructor
  · refine isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ e (Dual.mapIso D e.symm) (Iso.refl _) ?_ ?_ ?_)
    · simp [Dual.mapIso, Category.assoc, ← Duality.map_comp]
    · simp [Dual.mapIso]
    · simp [← Functor.map_comp]
  · rw [Duality.map_comp, ← Category.assoc, hA]
    change (v ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧') ≫
        (D.map (D.map e.inv))⟦(1 : ℤ)⟧' = _
    rw [Category.assoc, ← Functor.map_comp, ← Dual.bidual_naturality,
      Functor.map_comp, Category.assoc]

end Submission.Obl.hs304_localization_cone_pullback
