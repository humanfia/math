-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenDerived.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenGlobal
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenExtensionSoft
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.DerivedUnitTransport
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.CompactSectionsComparison
import Submission.Lib.HS304DerivedSheaves.DerivedAcyclicComposition
import Submission.Lib.HS304SheafCharacters.ProperCompactDerived

/-! The actual derived compact-support / compact-ambient extension-by-zero comparison. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
open scoped Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

/-- The accepted functor with the source and target written in the
topological-sheaf model used by the fixed derived categories. -/
abbrev compactOpenExtension {Z : TopCat.{0}} (U : Opens Z) :
    RealSheaf (TopCat.of U) ⥤ RealSheaf Z :=
  openExtensionByZero ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

local instance openDerivedChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z

local instance openDerivedCompactAdditive {Z : TopCat.{0}} (V : Opens Z) :
    (compactSectionsFunctor (R := ℝ) V).Additive := compactSectionsFunctor_additive V

local instance openDerivedExtensionAdditive {Z : TopCat.{0}} (U : Opens Z) :
    (compactOpenExtension U).Additive := by
  letI : PreservesFiniteLimits (compactOpenExtension U) :=
    openExtensionByZero_preservesFiniteLimits ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)
  exact Functor.additive_of_preserves_binary_products _

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]
    [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The actual compact-global unit can be computed on compact-extending
complexes, through ordinary proper direct image to the point. -/
theorem compactGlobalUnit_compactExtension_isIso (L : CochainComplex.Plus (RealSheaf X))
    (hL : ∀ n : ℤ, HasCompactSectionExtension (L.obj.X n)) :
    IsIso ((compactSectionsFunctor (R := ℝ) (⊤ : Opens X)).rightDerivedFunctorPlusUnit.app L) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (toPt X)
  have hcl : IsClosedMap (toPt X) := (toPt X).hom.continuous.isClosedMap
  have hfib : ∀ y : pt, IsCompact ((toPt X) ⁻¹' {y}) := fun y =>
    isCompact_univ.of_isClosed_subset
      (isClosed_singleton.preimage (toPt X).hom.continuous) (Set.subset_univ _)
  have hP : IsIso (P.rightDerivedFunctorPlusUnit.app L) :=
    closed_compact_rightDerivedFunctorPlusUnit_isIso (toPt X) hcl hfib L hL
  have hPG : IsIso ((P ⋙ ptStalk).rightDerivedFunctorPlusUnit.app L) :=
    rightDerivedUnit_comp_isIso P ptStalk L hP inferInstance
  exact rightDerivedUnit_isIso_of_natIso (compactGlobalPointNatIso X) L hPG

/-- Actual derived compact sections on U agree with actual derived
compact-global sections after actual extension by zero into the compact X. -/
def compactDerivedOpenExtensionIso (U : Opens X)
    [HasDerivedCategory (RealSheaf (TopCat.of U))] :
    compactDerivedSections (R := ℝ) (⊤ : Opens (TopCat.of U)) ≅
      (compactOpenExtension U).rightDerivedFunctorPlus ⋙
        compactDerivedSections (⊤ : Opens X) := by
  let E : RealSheaf (TopCat.of U) ⥤ RealSheaf X := compactOpenExtension U
  letI : E.Additive := openDerivedExtensionAdditive U
  letI : (compactSectionsFunctor (R := ℝ) (⊤ : Opens X)).Additive :=
    compactSectionsFunctor_additive _
  let e : E ⋙ compactSectionsFunctor (R := ℝ) (⊤ : Opens X) ≅
      compactSectionsFunctor (R := ℝ) (⊤ : Opens (TopCat.of U)) :=
    Functor.isoWhiskerLeft E (compactOpenSectionsNatIso ⊤ isCompact_univ) ≪≫
      openExtensionGlobalCompactNatIso U
  have hacyclic (K : CochainComplex.Plus (InjectiveObject (RealSheaf (TopCat.of U)))) :
      IsIso ((compactSectionsFunctor (R := ℝ) (⊤ : Opens X)).rightDerivedFunctorPlusUnit.app
        (E.mapCochainComplexPlus.obj
          ((InjectiveObject.ι (RealSheaf (TopCat.of U))).mapCochainComplexPlus.obj K))) := by
    apply compactGlobalUnit_compactExtension_isIso
    intro n
    change HasCompactSectionExtension (E.obj (K.obj.X n).obj)
    letI := Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque
      (K.obj.X n).obj
    exact openExtensionByZero_hasCompactSectionExtension U (K.obj.X n).obj
  exact derivedPlusNatIso e.symm ≪≫
    derivedCompositionIsoOfAcyclic E (compactSectionsFunctor (⊤ : Opens X)) hacyclic

/-- On a degree-zero sheaf the exact extension functor gives the actual
extension-by-zero sheaf, with no replacement carrier. -/
def compactDerivedOpenExtensionSingleIso (U : Opens X)
    [HasDerivedCategory (RealSheaf (TopCat.of U))] (G : RealSheaf (TopCat.of U)) :
    (compactDerivedSections (R := ℝ) (⊤ : Opens (TopCat.of U))).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).obj G) ≅
      (compactDerivedSections (⊤ : Opens X)).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
          ((openExtensionByZero ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)).obj G)) := by
  let E : RealSheaf (TopCat.of U) ⥤ RealSheaf X := compactOpenExtension U
  letI : E.PreservesHomology :=
    openExtensionByZero_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)
  exact (compactDerivedOpenExtensionIso U).app _ ≪≫
    (compactDerivedSections (⊤ : Opens X)).mapIso (exactDerivedSingleIso E 0 G)

/-- This identifies the actual compact-support cohomology with the ordinary
compact-ambient cohomology used for relative constant sheaf calculations. -/
def compactOpenCohomologyIso (U : Opens X)
    [HasDerivedCategory (RealSheaf (TopCat.of U))] (G : RealSheaf (TopCat.of U)) (q : ℤ) :
    compactDerivedSectionCohomology (⊤ : Opens (TopCat.of U))
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).obj G) q ≅
      (H q X).obj
        ((openExtensionByZero ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)).obj G) :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) q).mapIso
      (compactDerivedOpenExtensionSingleIso U G) ≪≫
    compactGlobalCohomologyIso X _ q

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
