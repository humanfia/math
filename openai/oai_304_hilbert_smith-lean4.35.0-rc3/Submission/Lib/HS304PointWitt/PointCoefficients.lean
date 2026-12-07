-- Adapted from: here:o165
-- Actual point coefficient development by x0723 in this LOT tree.
import Submission.Lib.HS304PointWitt.PointRegular
import Submission.Lib.HS304MiddleDuality
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear

/-!
# Actual coefficient functors on pure point objects
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Triangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

section PureHomology

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Actual cohomology is fully faithful on objects concentrated in its degree. -/
theorem homology_map_bijective_of_pure (X Y : DerivedCategory C) (k : ℤ)
    [X.IsGE k] [X.IsLE k] [Y.IsGE k] [Y.IsLE k] :
    Function.Bijective ((DerivedCategory.homologyFunctor C k).map :
      (X ⟶ Y) → ((DerivedCategory.homologyFunctor C k).obj X ⟶
        (DerivedCategory.homologyFunctor C k).obj Y)) := by
  let H := DerivedCategory.homologyFunctor C k
  let S := DerivedCategory.singleFunctor C k
  let hHS : (S ⋙ H).FullyFaithful :=
    (Functor.FullyFaithful.id C).ofIso
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C k).symm
  letI : (S ⋙ H).Full := hHS.full
  letI : (S ⋙ H).Faithful := hHS.faithful
  change Function.Bijective (H.map : (X ⟶ Y) → (H.obj X ⟶ H.obj Y))
  have hpure (A B : C) : Function.Bijective (H.map : (S.obj A ⟶ S.obj B) →
      (H.obj (S.obj A) ⟶ H.obj (S.obj B))) := by
    constructor
    · intro f g hfg
      obtain ⟨f₀, rfl⟩ := S.map_surjective f
      obtain ⟨g₀, rfl⟩ := S.map_surjective g
      exact congrArg S.map ((S ⋙ H).map_injective hfg)
    · intro f
      obtain ⟨f₀, hf₀⟩ := (S ⋙ H).map_surjective f
      exact ⟨S.map f₀, hf₀⟩
  obtain ⟨A, ⟨eX⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X k
  obtain ⟨B, ⟨eY⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y k
  constructor
  · intro f g hfg
    have hh : eX.inv ≫ f ≫ eY.hom = eX.inv ≫ g ≫ eY.hom := by
      apply (hpure A B).1
      simp only [H.map_comp, hfg]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      using congrArg (fun f => eX.hom ≫ f ≫ eY.inv) hh
  · intro f
    obtain ⟨g, hg⟩ := (hpure A B).2 (H.map eX.inv ≫ f ≫ H.map eY.hom)
    refine ⟨eX.hom ≫ g ≫ eY.inv, ?_⟩
    simp only [H.map_comp, hg, ← Category.assoc]
    rw [← H.map_comp, eX.hom_inv_id, H.map_id, Category.id_comp]
    simp only [Category.assoc, ← H.map_comp, eY.hom_inv_id, H.map_id, Category.comp_id]

/-- Cohomology respects the actual scalar action on the derived category. -/
theorem derived_homology_linear [CategoryTheory.Linear ℝ C] (k : ℤ) :
    (DerivedCategory.homologyFunctor C k).Linear ℝ := by
  letI : (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) k).Linear ℝ :=
    { map_smul := by intro A B f r; ext <;> rfl }
  letI : (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) k).Linear ℝ :=
    Functor.linear_of_iso ℝ (HomologicalComplex.homologyFunctorIso C (ComplexShape.up ℤ) k).symm
  letI : (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C k).Linear ℝ :=
    Functor.linear_of_iso ℝ (DerivedCategory.homologyFunctorFactors C k).symm
  exact Submission.Lib.HS304CompactSourceFunctors.linear_of_essSurj_comp ℝ
    DerivedCategory.Q (DerivedCategory.homologyFunctor C k)

end PureHomology

local instance pcfDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pcfTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pcfSheafLinear (X : TopCat.{0}) : CategoryTheory.Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance pcfTestLinear (X : TopCat.{0}) : CategoryTheory.Linear ℝ (TestCategory X) :=
  testLinear X

/-- The coefficient module is actual degree-k cohomology evaluated at the top open. -/
def pointCoefficientFunctor (X : TopCat.{0}) (k : ℤ) : TestCategory X ⥤ ModuleCat.{0} ℝ :=
  testToDerived X ⋙ DerivedCategory.homologyFunctor (RealSheaf X) k ⋙
    (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)

local instance pcfSectionsAdditive (X : TopCat.{0}) :
    ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)).Additive where
  map_add := by intro A B f g; rfl

local instance pcfSectionsLinear (X : TopCat.{0}) :
    Functor.Linear ℝ ((sheafSections (Opens.grothendieckTopology X)
      (ModuleCat.{0} ℝ)).obj (op ⊤)) where
  map_smul := by intro A B f r; rfl

/-- The actual coefficient functor is linear. -/
theorem pointCoefficientFunctor_linear (X : TopCat.{0}) (k : ℤ) :
    (pointCoefficientFunctor X k).Linear ℝ := by
  letI := pcfSectionsAdditive X
  letI := pcfSectionsLinear X
  letI := derived_homology_linear (C := RealSheaf X) k
  unfold pointCoefficientFunctor
  infer_instance

/-- The actual coefficient functor is additive. -/
theorem pointCoefficientFunctor_additive (X : TopCat.{0}) (k : ℤ) :
    (pointCoefficientFunctor X k).Additive := by
  letI := pcfSectionsAdditive X
  unfold pointCoefficientFunctor
  infer_instance

/-- The pure-degree subcategory is defined in the actual point test category. -/
def pointPureObjects (X : TopCat.{0}) (k : ℤ) : ObjectProperty (TestCategory X) := fun A =>
  ((testToDerived X).obj A).IsGE k ∧ ((testToDerived X).obj A).IsLE k

variable {X : TopCat.{0}} [Subsingleton X]

/-- Actual point coefficients recover every hom between two pure objects. -/
theorem pointCoefficient_map_bijective (A B : TestCategory X) (k : ℤ)
    (hA : pointPureObjects X k A) (hB : pointPureObjects X k B) :
    Function.Bijective ((pointCoefficientFunctor X k).map : (A ⟶ B) →
      ((pointCoefficientFunctor X k).obj A ⟶ (pointCoefficientFunctor X k).obj B)) := by
  letI := hA.1
  letI := hA.2
  letI := hB.1
  letI := hB.2
  let S := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)
  let hS : S.FullyFaithful := pointSectionsFullyFaithful
  letI : S.Full := hS.full
  letI : S.Faithful := hS.faithful
  change Function.Bijective (fun f : A ⟶ B =>
    S.map ((DerivedCategory.homologyFunctor (RealSheaf X) k).map ((testToDerived X).map f)))
  exact Function.Bijective.comp ⟨S.map_injective, S.map_surjective⟩
    ((homology_map_bijective_of_pure ((testToDerived X).obj A)
      ((testToDerived X).obj B) k).comp
        ⟨(testToDerived X).map_injective, (testToDerived X).map_surjective⟩)

/-- The coefficient module of the actual shifted scalar line is the real line. -/
def pointCoefficient_lineIso (P : TestCategory X)
    (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (L : TestCategory X) (k : ℤ) (eL : L ≅ P⟦-k⟧) (x : X) :
    (pointCoefficientFunctor X k).obj L ≅ ModuleCat.of ℝ ℝ := by
  let S := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)
  exact (pointCoefficientFunctor X k).mapIso eL ≪≫
    S.mapIso ((DerivedCategory.homologyFunctor (RealSheaf X) k).mapIso
        (shiftSingleIso P eP (-k) k (by omega)) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf X) k).app (realConstant X)) ≪≫
    (pointConstantTopLinearEquiv x).toModuleIso

end
end Submission.Lib.HS304PointWitt
