-- Adapted from: here:o181, session x0659, commit e2ea532.
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Lib.HS304CoefficientSheaf.ExactDirectImage
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Lib.HS304CompactSourceFunctors.TestTopology
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.ConstantCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_dual_stalk_costalk_zero

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Classical

noncomputable section

local instance pointPushDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Evaluation identifies locally constant functions on a nonempty one-point space with scalars. -/
def singletonLocallyConstantEquiv (Z : Type) [TopologicalSpace Z] [Subsingleton Z] (z : Z) :
    LocallyConstant Z ℝ ≃ₗ[ℝ] ℝ where
  toFun f := f z
  invFun r := LocallyConstant.const Z r
  left_inv f := by ext w; exact congrArg f (Subsingleton.elim z w)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The sectionwise identification of the constant image from a one-point source. -/
def singletonPushSectionIso (P X : TopCat.{0}) [Subsingleton P] (p : P) (z : X)
    (U : (Opens X)ᵒᵖ) :
    ((TopCat.Sheaf.pushforward (ModuleCat ℝ)
      (TopCat.ofHom (ContinuousMap.const P z))).obj
      (Submission.Lib.HS304SheafCharacters.locallyConstantModuleSheaf ℝ P)).obj.obj U ≅
      ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)).obj.obj U := by
  by_cases hz : z ∈ U.unop
  · exact (singletonLocallyConstantEquiv
      ((Opens.map (TopCat.ofHom (ContinuousMap.const P z))).obj U.unop)
      ⟨p, hz⟩).toModuleIso ≪≫ eqToIso (by
        change ModuleCat.of ℝ ℝ = if z ∈ U.unop then ModuleCat.of ℝ ℝ else _
        rw [ite_eq_left hz])
  · letI : IsEmpty ((Opens.map (TopCat.ofHom (ContinuousMap.const P z))).obj U.unop) :=
      ⟨fun t => hz t.property⟩
    have h : IsZero (ModuleCat.of ℝ (LocallyConstant
        ((Opens.map (TopCat.ofHom (ContinuousMap.const P z))).obj U.unop) ℝ)) :=
      ModuleCat.isZero_iff_subsingleton.mpr
        ⟨fun f g => by ext t; exact isEmptyElim t⟩
    exact h.isTerminal.uniqueUpToIso terminalIsTerminal ≪≫ eqToIso (by
      change terminal (ModuleCat ℝ) = if z ∈ U.unop then ModuleCat.of ℝ ℝ else _
      rw [ite_eq_right hz])

/-- Ordinary direct image of the actual constant on a one-point space is the actual skyscraper. -/
def singletonConstantPushIso (P X : TopCat.{0}) [Subsingleton P] (p : P) (z : X) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ)
      (TopCat.ofHom (ContinuousMap.const P z))).obj (realConstant P) ≅
      (skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ) := by
  apply Iso.trans ((TopCat.Sheaf.pushforward (ModuleCat ℝ)
    (TopCat.ofHom (ContinuousMap.const P z))).mapIso
      (Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ P))
  apply (TopCat.Sheaf.forget (ModuleCat ℝ) X).preimageIso
  refine NatIso.ofComponents (singletonPushSectionIso P X p z) ?_
  intro U V i
  change (Submission.Lib.HS304SheafCharacters.locallyConstantModulePresheaf ℝ P).map
      ((Opens.map (TopCat.ofHom (ContinuousMap.const P z))).map i.unop).op ≫
        (singletonPushSectionIso P X p z V).hom =
    (singletonPushSectionIso P X p z U).hom ≫ (skyscraperPresheaf z (ModuleCat.of ℝ ℝ)).map i
  by_cases hz : z ∈ V.unop
  · have hu : z ∈ U.unop := i.unop.le hz
    ext s
    simp [singletonPushSectionIso, hz, hu, singletonLocallyConstantEquiv,
      skyscraperSheafFunctor, skyscraperSheaf, skyscraperPresheaf,
      Submission.Lib.HS304SheafCharacters.locallyConstantModuleSheaf,
      Submission.Lib.HS304SheafCharacters.locallyConstantModulePresheaf]
  · exact (isTerminalSkyscraperSheafObjObjOfNotMem (p₀ := z)
      (A := ModuleCat.of ℝ ℝ) hz).hom_ext _ _

/-- The same identification after the actual derived direct image, in any cochain degree. -/
def singletonDerivedConstantPushIso (P X : TopCat.{0}) [Subsingleton P]
    [T2Space P] [CompactSpace P] [T2Space X] (p : P) (z : X) (q : ℤ) :
    (derivedPush (TopCat.ofHom (ContinuousMap.const P z))).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf P) q).obj (realConstant P)) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj
        ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)) := by
  let f : P ⟶ X := TopCat.ofHom (ContinuousMap.const P z)
  let F : RealSheaf P ⥤ RealSheaf X := TopCat.Sheaf.pushforward (ModuleCat ℝ) f
  have hf : IsProperMap f := (ContinuousMap.const P z).continuous.isProperMap
  letI : F.Additive := ⟨by intros; rfl⟩
  letI : F.PreservesHomology :=
    Submission.Lib.HS304CoefficientSheaf.closed_zeroDimensional_pushforward_exact ℝ f
      hf.isClosedMap (fun y => hf.isCompact_preimage isCompact_singleton)
      (fun _ => inferInstance)
  exact Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso F q (realConstant P) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).mapIso
      (singletonConstantPushIso P X p z)

local instance pointPushPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

local instance pointPushPointCompact : CompactSpace TestSpace.point.top := by
  change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  exact isCompact_iff_compactSpace.mp isCompact_singleton

local instance pointPushTestT2 (X : TestSpace) : T2Space X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X

/-- The literal point constant has the expected actual skyscraper image in every degree. -/
def pointDerivedConstantSkyscraperIso (X : TestSpace) (z : X.top) (q : ℤ) :
    (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        ((realConstantComplex TestSpace.point.top)⟦-q⟧) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) q).obj
        ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)) :=
  (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).mapIso
      (shiftedConstantSingleIso TestSpace.point.top q) ≪≫
    singletonDerivedConstantPushIso TestSpace.point.top X.top ⟨0, rfl⟩ z q

end

end Submission.Obl.hs304_local_dual_stalk_costalk_zero
