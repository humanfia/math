import Submission.Obl.hs304_compact_cylinder_neutral.DerivedCompositionUnits
import Submission.Obl.hs304_compact_cylinder_neutral.DerivedAdjunctionUnits
import Mathlib.CategoryTheory.Adjunction.Mates

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304DerivedSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  {L : A ⥤ B} {R : B ⥤ A} {M : C ⥤ D} {N : D ⥤ C}
  {F : A ⥤ C} {G : B ⥤ D}
  [L.Additive] [R.Additive] [M.Additive] [N.Additive] [F.Additive] [G.Additive]

/-- The induced homotopy square is the original square in each degree. -/
theorem homotopySquareIso_hom_app_quotient_obj
    (e : R ⋙ F ≅ G ⋙ N) (K : CochainComplex.Plus B) :
    ((homotopySquareIso e).hom.app ((HomotopyCategory.Plus.quotient B).obj K)).hom =
      (HomotopyCategory.quotient C (.up ℤ)).map
        ((e.hom.mapHomologicalComplex (.up ℤ)).app K.obj) := by
  simp [homotopySquareIso, homotopyPlusNatIso,
    Functor.mapHomotopyCategoryPlusCompIso, Functor.FullyFaithful.preimageIso,
    Functor.mapHomotopyCategoryCompIso]
  let Q := HomotopyCategory.quotient C (.up ℤ)
  change Q.map ((Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ F))
      (.up ℤ)).hom.app K.obj) ≫
      Q.map ((e.hom.mapHomologicalComplex (.up ℤ)).app K.obj) ≫
      Q.map ((Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ N))
        (.up ℤ)).inv.app K.obj) = _
  rw [← Q.map_comp, ← Q.map_comp]
  congr 1
  ext n
  simp

/-- An ordinary mate square remains a mate square on bounded-below
homotopy categories. -/
theorem homotopySquareIso_unit (a : L ⊣ R) (b : M ⊣ N)
    (e : R ⋙ F ≅ G ⋙ N) (m : F ⋙ M ≅ L ⋙ G)
    (hm : ∀ X : A, F.map (a.unit.app X) ≫ e.hom.app (L.obj X) =
      b.unit.app (F.obj X) ≫ N.map (m.hom.app X))
    (K : HomotopyCategory.Plus A) :
    F.mapHomotopyCategoryPlus.map ((homotopyPlusAdjunction a).unit.app K) ≫
        (homotopySquareIso e).hom.app (L.mapHomotopyCategoryPlus.obj K) =
      (homotopyPlusAdjunction b).unit.app (F.mapHomotopyCategoryPlus.obj K) ≫
        N.mapHomotopyCategoryPlus.map ((homotopySquareIso m).hom.app K) := by
  obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
  erw [homotopyPlusAdjunction_unit_quotient_obj a K,
    homotopyPlusAdjunction_unit_quotient_obj b (F.mapCochainComplexPlus.obj K)]
  apply (HomotopyCategory.Plus.ι C).map_injective
  change (HomotopyCategory.quotient C (.up ℤ)).map
        ((F.mapHomologicalComplex (.up ℤ)).map
          ((a.unit.mapHomologicalComplex (.up ℤ)).app K.obj)) ≫
      ((homotopySquareIso e).hom.app
        ((HomotopyCategory.Plus.quotient B).obj (L.mapCochainComplexPlus.obj K))).hom =
    (HomotopyCategory.quotient C (.up ℤ)).map
        ((b.unit.mapHomologicalComplex (.up ℤ)).app
          ((F.mapHomologicalComplex (.up ℤ)).obj K.obj)) ≫
      (N.mapHomotopyCategory (.up ℤ)).map
        (((homotopySquareIso m).hom.app ((HomotopyCategory.Plus.quotient A).obj K)).hom)
  rw [homotopySquareIso_hom_app_quotient_obj,
    homotopySquareIso_hom_app_quotient_obj]
  change (HomotopyCategory.quotient C (.up ℤ)).map _ ≫
      (HomotopyCategory.quotient C (.up ℤ)).map _ =
    (HomotopyCategory.quotient C (.up ℤ)).map _ ≫
      (HomotopyCategory.quotient C (.up ℤ)).map
        ((N.mapHomologicalComplex (.up ℤ)).map _)
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1
  ext n
  exact hm (K.obj.X n)

end
end Submission.Obl.hs304_compact_cylinder_neutral
