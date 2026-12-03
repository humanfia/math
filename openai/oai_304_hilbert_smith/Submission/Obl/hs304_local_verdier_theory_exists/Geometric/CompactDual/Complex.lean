-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Complex.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Biduality
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.CategoryTheory.Sites.Abelian

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

section General

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : Cᵒᵖ ⥤ D) [F.Additive]

def contravariantComplexFunctor : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex D ℤ :=
  (CochainComplex.opEquivalence C).functor ⋙ F.mapHomologicalComplex (.up ℤ)

theorem contravariantComplexFunctor_additive : (contravariantComplexFunctor F).Additive := by
  dsimp [contravariantComplexFunctor, CochainComplex.opEquivalence,
    ChainComplex.cochainComplexEquivalence]
  infer_instance

local instance contravariantComplexAdditive : (contravariantComplexFunctor F).Additive :=
  contravariantComplexFunctor_additive F

def contravariantHomotopyFunctorCovariant :
    HomotopyCategory C (.up ℤ) ⥤ (HomotopyCategory D (.up ℤ))ᵒᵖ :=
  CategoryTheory.Quotient.lift (homotopic C (.up ℤ))
    ((contravariantComplexFunctor F).rightOp ⋙ (HomotopyCategory.quotient D (.up ℤ)).op)
    (by
      intro A B f g h
      apply Quiver.Hom.unop_inj
      exact HomotopyCategory.eq_of_homotopy _ _
        (F.mapHomotopy (CochainComplex.homotopyOp h.some)))

local instance contravariantHomotopyCovariantAdditive :
    (contravariantHomotopyFunctorCovariant F).Additive where
  map_add := by
    rintro A B ⟨f⟩ ⟨g⟩
    exact ((contravariantComplexFunctor F).rightOp ⋙
      (HomotopyCategory.quotient D (.up ℤ)).op).map_add (f := f) (g := g)

def contravariantHomotopyFunctor :
    (HomotopyCategory C (.up ℤ))ᵒᵖ ⥤ HomotopyCategory D (.up ℤ) :=
  (contravariantHomotopyFunctorCovariant F).leftOp

theorem contravariantHomotopyFunctor_additive : (contravariantHomotopyFunctor F).Additive := by
  dsimp [contravariantHomotopyFunctor]
  infer_instance

end General

section Derived

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : Cᵒᵖ ⥤ D) [F.Additive]

local instance contravariantHomotopyDerivedAdditive : (contravariantHomotopyFunctor F).Additive :=
  contravariantHomotopyFunctor_additive F

def contravariantHomotopyToDerived :
    HomotopyCategory.Plus C ⥤ (DerivedCategory D)ᵒᵖ :=
  ((HomotopyCategory.Plus.ι C).op ⋙ contravariantHomotopyFunctor F ⋙ DerivedCategory.Qh).rightOp

local instance contravariantToDerivedAdditive : (contravariantHomotopyToDerived F).Additive := by
  dsimp [contravariantHomotopyToDerived]
  infer_instance

/-- Injective resolutions derive an additive contravariant operation into the full derived category. -/
def totalContravariantDerivedFunctor : (DerivedCategory.Plus C)ᵒᵖ ⥤ DerivedCategory D :=
  ((contravariantHomotopyToDerived F).totalRightDerived DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso C)).leftOp

def totalContravariantDerivedUnit :
    contravariantHomotopyToDerived F ⟶ DerivedCategory.Plus.Qh ⋙
      (contravariantHomotopyToDerived F).totalRightDerived DerivedCategory.Plus.Qh
        (HomotopyCategory.Plus.quasiIso C) :=
  (contravariantHomotopyToDerived F).totalRightDerivedUnit DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso C)

theorem totalContravariantDerivedUnit_injective_isIso
    (I : HomotopyCategory.Plus (InjectiveObject C)) :
    IsIso ((totalContravariantDerivedUnit F).app
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I)) := by
  dsimp [totalContravariantDerivedUnit]
  infer_instance

def totalContravariantDerivedOnInjectivesIso
    (I : HomotopyCategory.Plus (InjectiveObject C)) :
    (totalContravariantDerivedFunctor F).obj
        (op (DerivedCategory.Plus.Qh.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I))) ≅
      (contravariantHomotopyFunctor F ⋙ DerivedCategory.Qh).obj
        (op ((HomotopyCategory.Plus.ι C).obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I))) := by
  have := totalContravariantDerivedUnit_injective_isIso F I
  exact Iso.unop (asIso ((totalContravariantDerivedUnit F).app
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I)))

end Derived

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

local instance compactComplexPresheafAdditive :
    (compactDualPresheafFunctor (K := K) (X := X)).Additive := compactDualPresheafFunctor_additive

/-- Sheafification extends the actual compact dual to all sheaves before deriving it. -/
def rawCompactDualFunctor : (X.Sheaf (ModuleCat.{0} K))ᵒᵖ ⥤ X.Sheaf (ModuleCat.{0} K) :=
  compactDualPresheafFunctor ⋙ presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)

theorem rawCompactDualFunctor_additive : (rawCompactDualFunctor (K := K) (X := X)).Additive := by
  dsimp [rawCompactDualFunctor]
  letI : (compactDualPresheafFunctor (K := K) (X := X)).Additive := compactDualPresheafFunctor_additive
  letI : (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).Additive := by infer_instance
  infer_instance

def rawCompactDualFunctor_flabbyIso [LocallyCompactSpace X]
    (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    rawCompactDualFunctor.obj (op F) ≅ compactDualSheaf F :=
  asIso ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} K)).counit.app
    (compactDualSheaf F))

local instance rawCompactComplexAdditive :
    (rawCompactDualFunctor (K := K) (X := X)).Additive := rawCompactDualFunctor_additive

/-- Actual unshifted derived compact dual; boundedness and reflexivity are separate properties. -/
def rawDerivedCompactDual [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))] :
    (DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K)))ᵒᵖ ⥤
      DerivedCategory (X.Sheaf (ModuleCat.{0} K)) :=
  totalContravariantDerivedFunctor rawCompactDualFunctor

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
