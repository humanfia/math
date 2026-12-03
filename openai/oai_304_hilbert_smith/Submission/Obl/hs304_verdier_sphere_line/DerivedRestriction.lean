import Submission.Lib.HS304CompactSourceFunctors.OpenRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance derivedRestrictionDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance derivedRestrictionAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi
local instance derivedRestrictionPreservesHomology {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- Cohomology of a localized bounded-below complex. -/
def plusHomologyIso {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (K : CochainComplex.Plus C) (r : ℤ) :
    (DerivedCategory.Plus.homologyFunctor C r).obj (DerivedCategory.Plus.Q.obj K) ≅
      K.obj.homology r :=
  (DerivedCategory.homologyFunctor C r).mapIso
    ((DerivedCategory.Plus.QCompιIso C).app K) ≪≫
      (DerivedCategory.homologyFunctorFactors C r).app K.obj

/-- Exactness identifies homology before and after applying a functor termwise. -/
def exactComplexHomologyIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (K : CochainComplex C ℤ) (r : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology r ≅
      F.obj (K.homology r) :=
  (K.sc r).mapHomologyIso F

/-- The pinned cochain comparison forces the ordinary cohomology restriction. -/
def openRestrictionHomologyIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (R : OpenRestriction X U i hi)
    (A : Ambient X.top) (r : ℤ) :
    cohomologySheaf U.top (R.functor.obj A) r ≅
      (openSheafRestriction i hi).obj (cohomologySheaf X.top A r) := by
  letI : (DerivedCategory.Plus.Q (C := RealSheaf X.top)).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso (RealSheaf X.top))
  let K := DerivedCategory.Plus.Q.objPreimage A
  let a := DerivedCategory.Plus.Q.objObjPreimageIso A
  exact (DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) r).mapIso
      (R.functor.mapIso a.symm ≪≫ (R.comparison.app K).symm) ≪≫
    plusHomologyIso ((openSheafRestriction i hi).mapCochainComplexPlus.obj K) r ≪≫
    exactComplexHomologyIso (openSheafRestriction i hi) K.obj r ≪≫
    (openSheafRestriction i hi).mapIso
      ((plusHomologyIso K r).symm ≪≫
        (DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) r).mapIso a)

/-- A complex with just one cohomology sheaf has a presentation in that degree. -/
theorem singlePresentation {X : TopCat.{0}} (A : Ambient X) (n : ℤ)
    (h : ∀ r : ℤ, r ≠ n → IsZero (cohomologySheaf X A r)) :
    ∃ F : RealSheaf X, Nonempty (A ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) n).obj F) := by
  haveI : A.obj.IsGE n := (DerivedCategory.isGE_iff _ _).2 (fun r hr => h r (ne_of_lt hr))
  haveI : A.obj.IsLE n := (DerivedCategory.isLE_iff _ _).2 (fun r hr => h r (ne_of_gt hr))
  obtain ⟨F, ⟨a⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE A.obj n
  exact ⟨F, ⟨DerivedCategory.Plus.ι.preimageIso
    (a ≪≫ ((DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) n).app F).symm)⟩⟩

end

end Submission.Obl.hs304_verdier_sphere_line
