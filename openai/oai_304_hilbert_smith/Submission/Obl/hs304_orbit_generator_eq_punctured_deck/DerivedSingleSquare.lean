-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit 6f312678 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedSingleSquare.lean.
-- Only the namespace was renamed into this obligation's namespace; the copied
-- CanonicalCoefficientNaturality was replaced by its accepted lib module (x1212).
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.OpenSquareUnits
import Submission.Lib.HS304OpenCoefficientTransport.CanonicalCoefficientNaturality
import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304OpenCoefficientTransport
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- The actual bounded-below single complex, before localization. -/
def squareSinglePlus (C : Type*) [Category* C] [Abelian C] (n : ℤ) :
    C ⥤ CochainComplex.Plus C :=
  ObjectProperty.lift _ (CochainComplex.singleFunctor C n) (fun _ => ⟨n, inferInstance⟩)

/-- The literal single-complex comparison for any additive functor. -/
def squareSingleComparison {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] (n : ℤ) (A : C) :
    F.mapCochainComplexPlus.obj ((squareSinglePlus C n).obj A) ≅
      (squareSinglePlus D n).obj (F.obj A) :=
  (CochainComplex.Plus.ι D).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app A)

/-- The canonical single-object map into the actual derived functor. -/
def squareSingleUnit {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (n : ℤ) (A : C) :
    (DerivedCategory.Plus.singleFunctor D n).obj (F.obj A) ⟶
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C n).obj A) :=
  DerivedCategory.Plus.Q.map (squareSingleComparison F n A).inv ≫
    F.rightDerivedFunctorPlusUnit.app ((squareSinglePlus C n).obj A)

theorem squareSingleUnit_naturality {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (n : ℤ) {A B : C} (f : A ⟶ B) :
    squareSingleUnit F n A ≫ F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.singleFunctor C n).map f) =
      (DerivedCategory.Plus.singleFunctor D n).map (F.map f) ≫ squareSingleUnit F n B := by
  let a := (squareSinglePlus C n).map f
  let b := (squareSinglePlus D n).map (F.map f)
  have he : (squareSingleComparison F n A).inv ≫ F.mapCochainComplexPlus.map a =
      b ≫ (squareSingleComparison F n B).inv := by
    apply (CochainComplex.Plus.ι D).map_injective
    simp only [squareSingleComparison, Functor.map_comp, Functor.preimageIso_inv,
      Functor.map_preimage]
    exact (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).inv.naturality f
      |>.symm
  have hu := F.rightDerivedFunctorPlusUnit.naturality a
  change DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map a) ≫
      F.rightDerivedFunctorPlusUnit.app ((squareSinglePlus C n).obj B) =
    F.rightDerivedFunctorPlusUnit.app ((squareSinglePlus C n).obj A) ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) at hu
  change (DerivedCategory.Plus.Q.map (squareSingleComparison F n A).inv ≫
      F.rightDerivedFunctorPlusUnit.app ((squareSinglePlus C n).obj A)) ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) =
    DerivedCategory.Plus.Q.map b ≫ (DerivedCategory.Plus.Q.map (squareSingleComparison F n B).inv ≫
      F.rightDerivedFunctorPlusUnit.app ((squareSinglePlus C n).obj B))
  rw [Category.assoc, ← hu, ← Category.assoc, ← Functor.map_comp, he,
    Functor.map_comp, Category.assoc]

theorem squareSingleComparison_comp_inv {C D E : Type*}
    [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (n : ℤ) (A : C) :
    (squareSingleComparison (F ⋙ G) n A).inv =
      (squareSingleComparison G n (F.obj A)).inv ≫
        G.mapCochainComplexPlus.map (squareSingleComparison F n A).inv := by
  apply (CochainComplex.Plus.ι E).map_injective
  simp only [squareSingleComparison, Functor.map_comp, Functor.preimageIso_inv,
    Functor.map_preimage]
  change _ = _ ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
    ((CochainComplex.Plus.ι D).map (squareSingleComparison F n A).inv)
  simp only [squareSingleComparison, Functor.preimageIso_inv, Functor.map_preimage]
  exact HomologicalComplex.singleMapHomologicalComplex_comp_inv_app
    F G (ComplexShape.up ℤ) n A

-- This generalizes the composition proof of o239/x0976, PushUnitComposition.lean.
theorem squareSingleUnit_comp {C D E : Type*}
    [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
    [EnoughInjectives C] [EnoughInjectives D]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesInjectiveObjects] (n : ℤ) (A : C) :
    squareSingleUnit (F ⋙ G) n A ≫
        (derivedCompositionIso F G).hom.app ((DerivedCategory.Plus.singleFunctor C n).obj A) =
      squareSingleUnit G n (F.obj A) ≫ G.rightDerivedFunctorPlus.map (squareSingleUnit F n A) := by
  let K := (squareSinglePlus C n).obj A
  let KD := (squareSinglePlus D n).obj (F.obj A)
  let eF := squareSingleComparison F n A
  let eG := squareSingleComparison G n (F.obj A)
  have hu := derivedCompositionIso_hom_fac_cochain F G K
  have hn := G.rightDerivedFunctorPlusUnit.naturality eF.inv
  change DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map eF.inv) ≫
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) =
    G.rightDerivedFunctorPlusUnit.app KD ≫
      G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map eF.inv) at hn
  simp only [squareSingleUnit, Category.assoc]
  change DerivedCategory.Plus.Q.map (squareSingleComparison (F ⋙ G) n A).inv ≫
      ((F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (derivedCompositionIso F G).hom.app (DerivedCategory.Plus.Q.obj K)) =
    DerivedCategory.Plus.Q.map eG.inv ≫ G.rightDerivedFunctorPlusUnit.app KD ≫
      G.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map eF.inv ≫ F.rightDerivedFunctorPlusUnit.app K)
  rw [hu, squareSingleComparison_comp_inv, Functor.map_comp]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hn]

theorem squareSingleUnit_natTrans {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (n : ℤ) (A : C) :
    squareSingleUnit F n A ≫ τ.rightDerivedFunctorPlus.app
        ((DerivedCategory.Plus.singleFunctor C n).obj A) =
      (DerivedCategory.Plus.singleFunctor D n).map (τ.app A) ≫ squareSingleUnit G n A := by
  let K := (squareSinglePlus C n).obj A
  have he : (squareSingleComparison F n A).inv ≫ τ.mapCochainComplexPlus.app K =
      (squareSinglePlus D n).map (τ.app A) ≫ (squareSingleComparison G n A).inv := by
    apply (CochainComplex.Plus.ι D).map_injective
    simp only [squareSingleComparison, Functor.map_comp, Functor.preimageIso_inv,
      Functor.map_preimage]
    change ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app A).inv ≫
        (τ.mapHomologicalComplex (ComplexShape.up ℤ)).app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A) =
      (HomologicalComplex.single D (ComplexShape.up ℤ) n).map (τ.app A) ≫
        ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) n).app A).inv
    rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj]
    simp only [Iso.app_inv, Iso.inv_hom_id_app_assoc]
  simp only [squareSingleUnit, Category.assoc]
  change DerivedCategory.Plus.Q.map (squareSingleComparison F n A).inv ≫
      (F.rightDerivedFunctorPlusUnit.app K ≫ τ.rightDerivedFunctorPlus.app
        (DerivedCategory.Plus.Q.obj K)) =
    DerivedCategory.Plus.Q.map ((squareSinglePlus D n).map (τ.app A)) ≫
      DerivedCategory.Plus.Q.map (squareSingleComparison G n A).inv ≫
        G.rightDerivedFunctorPlusUnit.app K
  rw [NatTrans.rightDerivedFunctorPlus_fac_app, ← Category.assoc,
    ← Functor.map_comp, he, Functor.map_comp, Category.assoc]

/-- The actual derived square intertwines the canonical single-object
maps on its two sides. -/
theorem squareSingleUnit_square {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    [Abelian A] [Abelian B] [Abelian C] [Abelian E]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    [HasDerivedCategory E] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
    (F : A ⥤ B) (G : B ⥤ E) (H : A ⥤ C) (J : C ⥤ E)
    [F.Additive] [G.Additive] [H.Additive] [J.Additive]
    [F.PreservesInjectiveObjects] [H.PreservesInjectiveObjects]
    (e : F ⋙ G ≅ H ⋙ J) (n : ℤ) (P : A) :
    squareSingleUnit G n (F.obj P) ≫ G.rightDerivedFunctorPlus.map (squareSingleUnit F n P) ≫
        ((derivedCompositionIso F G).symm ≪≫ derivedPlusNatIso e ≪≫
          derivedCompositionIso H J).hom.app ((DerivedCategory.Plus.singleFunctor A n).obj P) =
    (DerivedCategory.Plus.singleFunctor E n).map (e.hom.app P) ≫
      squareSingleUnit J n (H.obj P) ≫ J.rightDerivedFunctorPlus.map (squareSingleUnit H n P) := by
  rw [← Category.assoc, ← squareSingleUnit_comp F G n P]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc]
  change squareSingleUnit (F ⋙ G) n P ≫ e.hom.rightDerivedFunctorPlus.app
      ((DerivedCategory.Plus.singleFunctor A n).obj P) ≫
      (derivedCompositionIso H J).hom.app ((DerivedCategory.Plus.singleFunctor A n).obj P) = _
  rw [← Category.assoc, squareSingleUnit_natTrans, Category.assoc,
    squareSingleUnit_comp H J n P]

/-- For an exact functor this canonical map is the inverse of the accepted
single-object comparison, with its original normalization. -/
theorem exactDerivedSingleIso_inv_eq_squareSingleUnit {C D : Type*}
    [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (n : ℤ) (A : C) :
    (exactDerivedSingleIso F n A).inv = squareSingleUnit F n A := rfl

/-- Specializing the generic map gives the precise degree-zero unit used
by the frozen orbit and collapse comparisons. -/
theorem squareSingleUnit_push (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
    (f : X ⟶ Y) (A : CoeffSheaf R X) :
    squareSingleUnit (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f) 0 A =
      canonicalDegreeZeroPushUnit R f A := by
  simp only [canonicalDegreeZeroPushUnit, degreeZeroComparison_inv_eq_id,
    degreeZeroComparison_hom_eq_id, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [Category.comp_id]
  rfl

/-- An ordinary coefficient square passes to the derived square when its
two restriction functors are exact. The comparison keeps the actual
single-object units on the direct-image functors. -/
theorem squareSingleUnit_coefficients {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    [Abelian A] [Abelian B] [Abelian C] [Abelian E]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    [HasDerivedCategory E] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
    (F : A ⥤ B) (G : B ⥤ E) (H : A ⥤ C) (J : C ⥤ E)
    [F.Additive] [G.Additive] [H.Additive] [J.Additive]
    [F.PreservesInjectiveObjects] [H.PreservesInjectiveObjects]
    [G.PreservesHomology] [H.PreservesHomology]
    (e : F ⋙ G ≅ H ⋙ J) (n : ℤ) (P : A) (Q : B) (P' : C) (Q' : E)
    (a : Q ⟶ F.obj P) (b : Q' ⟶ J.obj P') (k : G.obj Q ≅ Q') (i : H.obj P ≅ P')
    (h : G.map a ≫ e.hom.app P ≫ J.map i.hom = k.hom ≫ b) :
    let cF := (DerivedCategory.Plus.singleFunctor B n).map a ≫ squareSingleUnit F n P
    let cJ := (DerivedCategory.Plus.singleFunctor E n).map b ≫ squareSingleUnit J n P'
    let εk := exactDerivedSingleIso G n Q ≪≫ (DerivedCategory.Plus.singleFunctor E n).mapIso k
    let εi := exactDerivedSingleIso H n P ≪≫ (DerivedCategory.Plus.singleFunctor C n).mapIso i
    G.rightDerivedFunctorPlus.map cF ≫
        ((derivedCompositionIso F G).symm ≪≫ derivedPlusNatIso e ≪≫
          derivedCompositionIso H J).hom.app ((DerivedCategory.Plus.singleFunctor A n).obj P) ≫
        J.rightDerivedFunctorPlus.map εi.hom = εk.hom ≫ cJ := by
  let β := ((derivedCompositionIso F G).symm ≪≫ derivedPlusNatIso e ≪≫
    derivedCompositionIso H J).hom.app ((DerivedCategory.Plus.singleFunctor A n).obj P)
  change G.rightDerivedFunctorPlus.map
      ((DerivedCategory.Plus.singleFunctor B n).map a ≫ squareSingleUnit F n P) ≫ β ≫
        J.rightDerivedFunctorPlus.map ((exactDerivedSingleIso H n P).hom ≫
          (DerivedCategory.Plus.singleFunctor C n).map i.hom) =
    ((exactDerivedSingleIso G n Q).hom ≫ (DerivedCategory.Plus.singleFunctor E n).map k.hom) ≫
      (DerivedCategory.Plus.singleFunctor E n).map b ≫ squareSingleUnit J n P'
  apply (cancel_epi (exactDerivedSingleIso G n Q).inv).1
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [exactDerivedSingleIso_inv_eq_squareSingleUnit]
  rw [reassoc_of% (squareSingleUnit_naturality G n a)]
  have hs : squareSingleUnit G n (F.obj P) ≫
      G.rightDerivedFunctorPlus.map (squareSingleUnit F n P) ≫ β =
    (DerivedCategory.Plus.singleFunctor E n).map (e.hom.app P) ≫
      squareSingleUnit J n (H.obj P) ≫
        J.rightDerivedFunctorPlus.map (squareSingleUnit H n P) :=
    squareSingleUnit_square F G H J e n P
  rw [reassoc_of% hs]
  have hh : J.rightDerivedFunctorPlus.map (squareSingleUnit H n P) ≫
      J.rightDerivedFunctorPlus.map (exactDerivedSingleIso H n P).hom = 𝟙 _ := by
    rw [← Functor.map_comp, ← exactDerivedSingleIso_inv_eq_squareSingleUnit,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hh]
  rw [squareSingleUnit_naturality J n i.hom]
  have hc := congrArg (fun z => (DerivedCategory.Plus.singleFunctor E n).map z ≫
    squareSingleUnit J n P') h
  simpa only [Functor.map_comp, Category.assoc] using hc

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
