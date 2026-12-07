-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/DerivedCochainSupport.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.CompactCochainSupport
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Derived
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Compact support of actual derived compact-section cohomology classes. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}} [T2Space X]
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (ModuleCat.{0} R)]

local instance derivedCochainAdditive (U : Opens X) :
    (compactSectionsFunctor (R := R) U).Additive := compactSectionsFunctor_additive U

/-- The actual derived corestriction, obtained by deriving actual compact extension. -/
def compactDerivedCorestrict {U V : Opens X} (hUV : U ≤ V) :
    compactDerivedSections (R := R) U ⟶ compactDerivedSections V :=
  (compactCorestrictNat hUV).rightDerivedFunctorPlus

/-- Native cohomology of actual derived compact corestriction. -/
def compactDerivedCohomologyCorestrict {U V : Opens X} (hUV : U ≤ V)
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} R))) (q : ℤ) :
    compactDerivedSectionCohomology U A q ⟶ compactDerivedSectionCohomology V A q :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} R) q).map
    ((compactDerivedCorestrict hUV).app A)

theorem compactDerivedCorestrict_id (U : Opens X) :
    compactDerivedCorestrict (R := R) (le_refl U) = 𝟙 (compactDerivedSections U) := by
  change NatTrans.rightDerivedFunctorPlus (compactCorestrictNat (le_refl U)) = _
  rw [compactCorestrictNat_id, NatTrans.rightDerivedFunctorPlus_id]
  rfl

theorem compactDerivedCorestrict_comp {U V W : Opens X} (hUV : U ≤ V) (hVW : V ≤ W) :
    compactDerivedCorestrict (R := R) hUV ≫ compactDerivedCorestrict hVW =
      compactDerivedCorestrict (hUV.trans hVW) := by
  change NatTrans.rightDerivedFunctorPlus (compactCorestrictNat hUV) ≫
    NatTrans.rightDerivedFunctorPlus (compactCorestrictNat hVW) = _
  rw [← NatTrans.rightDerivedFunctorPlus_comp, compactCorestrictNat_comp]
  rfl

/-- Native cohomology after Q is actual cochain homology, naturally in the complex. -/
def plusCochainHomologyFactors (q : ℤ) :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} R) q ≅
      CochainComplex.Plus.ι (ModuleCat.{0} R) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) q :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso (ModuleCat.{0} R))
      (DerivedCategory.homologyFunctor (ModuleCat.{0} R) q) ≪≫
    Functor.isoWhiskerLeft (CochainComplex.Plus.ι (ModuleCat.{0} R))
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) q)

/-- On an actual complex of injectives, the actual derived unit gives the
cohomology comparison with its literal compact-section cochain complex. -/
def compactInjectiveCochainCohomologyIso (U : Opens X)
    (I : CochainComplex.Plus (InjectiveObject (X.Sheaf (ModuleCat.{0} R)))) (q : ℤ) :
    (compactSectionComplex ((InjectiveObject.ι _).mapCochainComplexPlus.obj I).obj U).homology q ≅
      compactDerivedSectionCohomology U
        (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj I)) q := by
  let K := (InjectiveObject.ι (X.Sheaf (ModuleCat.{0} R))).mapCochainComplexPlus.obj I
  letI := compactDerivedSectionsUnit_injective_isIso U I
  exact ((plusCochainHomologyFactors q).app
      ((compactSectionsFunctor U).mapCochainComplexPlus.obj K)).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} R) q).mapIso
      (asIso ((compactDerivedSectionsUnit U).app K))

/-- The comparison intertwines the literal cochain corestriction and the
literal derived corestriction. -/
theorem compactInjectiveCochainCohomologyIso_corestrict {U V : Opens X} (hUV : U ≤ V)
    (I : CochainComplex.Plus (InjectiveObject (X.Sheaf (ModuleCat.{0} R)))) (q : ℤ) :
    (compactInjectiveCochainCohomologyIso U I q).hom ≫
        compactDerivedCohomologyCorestrict hUV
          (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj I)) q =
      HomologicalComplex.homologyMap
          (compactCorestrictComplex ((InjectiveObject.ι _).mapCochainComplexPlus.obj I).obj hUV) q ≫
        (compactInjectiveCochainCohomologyIso V I q).hom := by
  let K := (InjectiveObject.ι (X.Sheaf (ModuleCat.{0} R))).mapCochainComplexPlus.obj I
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} R) q
  let σU := (plusCochainHomologyFactors (R := R) q).app
    ((compactSectionsFunctor U).mapCochainComplexPlus.obj K)
  let σV := (plusCochainHomologyFactors (R := R) q).app
    ((compactSectionsFunctor V).mapCochainComplexPlus.obj K)
  have hf := NatTrans.rightDerivedFunctorPlus_fac_app (compactCorestrictNat hUV) K
  have hn := (plusCochainHomologyFactors (R := R) q).inv.naturality
    ((compactCorestrictNat hUV).mapCochainComplexPlus.app K)
  have hmap : (CochainComplex.Plus.ι (ModuleCat.{0} R)).map
      ((compactCorestrictNat hUV).mapCochainComplexPlus.app K) =
      compactCorestrictComplex K.obj hUV := rfl
  change HomologicalComplex.homologyMap
      ((CochainComplex.Plus.ι (ModuleCat.{0} R)).map
        ((compactCorestrictNat hUV).mapCochainComplexPlus.app K)) q ≫ σV.inv =
    σU.inv ≫ H.map (DerivedCategory.Plus.Q.map
      ((compactCorestrictNat hUV).mapCochainComplexPlus.app K)) at hn
  rw [hmap] at hn
  change _ ≫ H.map ((compactSectionsFunctor U).rightDerivedFunctorPlusUnit.app K) ≫
      H.map ((compactCorestrictNat hUV).rightDerivedFunctorPlus.app _) = _
  rw [← H.map_comp, hf, H.map_comp]
  change (σU.inv ≫ H.map (DerivedCategory.Plus.Q.map
      ((compactCorestrictNat hUV).mapCochainComplexPlus.app K))) ≫
      H.map ((compactSectionsFunctor V).rightDerivedFunctorPlusUnit.app K) =
    (HomologicalComplex.homologyMap (compactCorestrictComplex K.obj hUV) q ≫ σV.inv) ≫
      H.map ((compactSectionsFunctor V).rightDerivedFunctorPlusUnit.app K)
  exact congrArg (fun a => a ≫ H.map
    ((compactSectionsFunctor V).rightDerivedFunctorPlusUnit.app K)) hn.symm

/-- Every actual derived compact-support cohomology class comes from one
open in a family cofinal on compact subsets. The map is the actual derived
compact corestriction, and the coefficient complex is unchanged. -/
theorem compactDerivedClass_supported_in_open
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} R))) (a : ℤ) [A.IsGE a]
    (P : Opens X → Prop)
    (hP : ∀ C : Set X, IsCompact C → ∃ U : Opens X, P U ∧ C ⊆ U)
    (q : ℤ) (c : compactDerivedSectionCohomology (⊤ : Opens X) A q) :
    ∃ U : Opens X, P U ∧ ∃ b : compactDerivedSectionCohomology U A q,
      compactDerivedCohomologyCorestrict (show U ≤ ⊤ from le_top) A q b = c := by
  obtain ⟨I, hI, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso A a
  let K := (InjectiveObject.ι (X.Sheaf (ModuleCat.{0} R))).mapCochainComplexPlus.obj I
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} R) q
  let eU (U : Opens X) : (compactSectionComplex K.obj U).homology q ≅
      compactDerivedSectionCohomology U A q :=
    compactInjectiveCochainCohomologyIso U I q ≪≫
      H.mapIso ((compactDerivedSections U).mapIso e)
  obtain ⟨U, hPU, b, hb⟩ := compactCochainClass_supported_in_open K.obj P hP q ((eU ⊤).inv c)
  have hn : H.map ((compactDerivedSections U).map e.hom) ≫
        compactDerivedCohomologyCorestrict (show U ≤ ⊤ from le_top) A q =
      compactDerivedCohomologyCorestrict (show U ≤ ⊤ from le_top)
          (DerivedCategory.Plus.Q.obj K) q ≫ H.map ((compactDerivedSections ⊤).map e.hom) := by
    change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map
      ((compactDerivedCorestrict (show U ≤ ⊤ from le_top)).naturality e.hom)
  have hSquare : (eU U).hom ≫ compactDerivedCohomologyCorestrict (show U ≤ ⊤ from le_top) A q =
      HomologicalComplex.homologyMap (compactCorestrictComplex K.obj (show U ≤ ⊤ from le_top)) q ≫
        (eU ⊤).hom := by
    change ((compactInjectiveCochainCohomologyIso U I q).hom ≫
        H.map ((compactDerivedSections U).map e.hom)) ≫ _ = _
    rw [Category.assoc, hn, ← Category.assoc,
      compactInjectiveCochainCohomologyIso_corestrict (show U ≤ ⊤ from le_top) I q]
    rfl
  refine ⟨U, hPU, (eU U).hom b, ?_⟩
  have hc := ConcreteCategory.congr_hom hSquare b
  change compactDerivedCohomologyCorestrict (show U ≤ ⊤ from le_top) A q ((eU U).hom b) =
    (eU ⊤).hom (HomologicalComplex.homologyMap
      (compactCorestrictComplex K.obj (show U ≤ ⊤ from le_top)) q b) at hc
  rw [hb] at hc
  exact hc.trans (ConcreteCategory.congr_hom (eU ⊤).inv_hom_id c)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
