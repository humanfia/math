-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/RawDualModels/NativeDerived.lean.
-- Adapted from this LOT tree, o164, session x0609, commit
-- d26ea03f58e5c0d6100ef0096b3420323e028436,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Complex.lean.
-- These are the same native total-derivation definitions.  Replace this
-- definition-only model by HS304CompactSections when that package lands.
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualModels.Complex
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

section General

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : Cᵒᵖ ⥤ D) [F.Additive]

theorem contravariantComplexFunctor_additive : (contravariantComplexFunctor F).Additive := by
  dsimp [contravariantComplexFunctor, CochainComplex.opEquivalence,
    ChainComplex.cochainComplexEquivalence]
  infer_instance

local instance nativeContravariantComplexAdditive : (contravariantComplexFunctor F).Additive :=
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

local instance nativeContravariantHomotopyCovariantAdditive :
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

local instance nativeContravariantHomotopyDerivedAdditive :
    (contravariantHomotopyFunctor F).Additive := contravariantHomotopyFunctor_additive F

def contravariantHomotopyToDerived :
    HomotopyCategory.Plus C ⥤ (DerivedCategory D)ᵒᵖ :=
  ((HomotopyCategory.Plus.ι C).op ⋙ contravariantHomotopyFunctor F ⋙ DerivedCategory.Qh).rightOp

local instance nativeContravariantToDerivedAdditive :
    (contravariantHomotopyToDerived F).Additive := by
  dsimp [contravariantHomotopyToDerived]
  infer_instance

def totalContravariantDerivedFunctor : (DerivedCategory.Plus C)ᵒᵖ ⥤ DerivedCategory D :=
  ((contravariantHomotopyToDerived F).totalRightDerived DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso C)).leftOp

def totalContravariantDerivedUnit :
    contravariantHomotopyToDerived F ⟶ DerivedCategory.Plus.Qh ⋙
      (contravariantHomotopyToDerived F).totalRightDerived DerivedCategory.Plus.Qh
        (HomotopyCategory.Plus.quasiIso C) :=
  (contravariantHomotopyToDerived F).totalRightDerivedUnit DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso C)

/-- The actual native derived unit computes the functor on a termwise
injective bounded-below complex. -/
def totalContravariantDerivedOnInjectiveComplexIso
    (I : CochainComplex.Plus C) [∀ n : ℤ, Injective (I.obj.X n)] :
    (totalContravariantDerivedFunctor F).obj (op (DerivedCategory.Plus.Q.obj I)) ≅
      DerivedCategory.Q.obj ((contravariantComplexFunctor F).obj (op I.obj)) := by
  let K := (HomotopyCategory.Plus.quotient C).obj I
  have hunit : IsIso ((totalContravariantDerivedUnit F).app K) := by
    dsimp [totalContravariantDerivedUnit]
    infer_instance
  exact (totalContravariantDerivedFunctor F).mapIso
      ((DerivedCategory.Plus.quotientCompQhIso C).app I).op ≪≫
    (asIso ((totalContravariantDerivedUnit F).app K)).unop ≪≫
    (DerivedCategory.quotientCompQhIso D).app
      ((contravariantComplexFunctor F).obj (op I.obj))

end Derived

variable {X : TopCat.{0}} [T2Space X] [HasDerivedCategory (RealSheaf X)]

local instance nativeRawCompactDualAdditive :
    (rawCompactDualFunctor (K := ℝ) (X := X)).Additive := rawCompactDualFunctor_additive

/-- The same native unshifted total derived compact dual as in the shared
construction; its boundedness is proved separately. -/
def rawDerivedCompactDual :
    (DerivedCategory.Plus (RealSheaf X))ᵒᵖ ⥤ DerivedCategory (RealSheaf X) :=
  totalContravariantDerivedFunctor rawCompactDualFunctor

end
end Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels
