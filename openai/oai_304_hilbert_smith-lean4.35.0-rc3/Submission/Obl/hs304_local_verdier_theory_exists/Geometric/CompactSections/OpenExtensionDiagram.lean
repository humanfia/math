-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenExtensionDiagram.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenExtensionComparison
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.SoftDiagram
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology

noncomputable section

attribute [local instance] openDerivedExtensionAdditive

variable {Y : TopCat.{0}} [T2Space Y]

/-- Actual compact-section complexes of open extension by zero are the
actual compact-section complexes on preimage opens, with all corestrictions. -/
def openExtensionCompactSectionComplexIso (U : Opens Y)
    (I : CochainComplex (RealSheaf (TopCat.of U)) ℤ) :
    (Opens.map (openInclusion U)) ⋙ compactSectionComplexDiagram I ≅
      compactSectionComplexDiagram
        (((compactOpenExtension U).mapHomologicalComplex (.up ℤ)).obj I) :=
  NatIso.ofComponents (fun V => HomologicalComplex.Hom.isoOfComponents
    (fun n => (openExtensionCompactSectionDiagramIso (openInclusion U)
      (openInclusion_isOpenEmbedding U) (I.X n)).app V) (by
        intro p q hpq
        exact (NatTrans.congr_app (openExtensionCompactSectionDiagramIso_naturality
          (openInclusion U) (openInclusion_isOpenEmbedding U) (I.d p q)) V).symm)) (by
    intro V W i
    apply HomologicalComplex.Hom.ext
    funext n
    exact (openExtensionCompactSectionDiagramIso (openInclusion U)
      (openInclusion_isOpenEmbedding U) (I.X n)).hom.naturality i)

variable [LocallyCompactSpace Y] [HasDerivedCategory (RealSheaf Y)]
    [HasDerivedCategory (ModuleCat.{0} ℝ)]

local instance openExtensionDiagramSourceLocallyCompact (U : Opens Y) :
    LocallyCompactSpace (TopCat.of U) := U.isOpen.locallyCompactSpace

/-- On a flabby source representative, the native compact cohomology
comparison for open extension by zero is natural on the entire open diagram. -/
def openExtensionCompactDerivedCohomologyOnFlabbyIso (U : Opens Y)
    [HasDerivedCategory (RealSheaf (TopCat.of U))]
    (L : CochainComplex.Plus (RealSheaf (TopCat.of U)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) (q : ℤ) :
    (Opens.map (openInclusion U)) ⋙
        compactDerivedCohomologyDiagram (DerivedCategory.Plus.Q.obj L) q ≅
      compactDerivedCohomologyDiagram (DerivedCategory.Plus.Q.obj
        ((compactOpenExtension U).mapCochainComplexPlus.obj L)) q := by
  let M := (compactOpenExtension U).mapCochainComplexPlus.obj L
  have hM (n : ℤ) : HasCompactSectionExtension (M.obj.X n) := by
    have := hL n
    exact openExtensionByZero_hasCompactSectionExtension U (L.obj.X n)
  exact Functor.isoWhiskerLeft (Opens.map (openInclusion U))
      (compactDerivedCohomologyDiagramOnFlabbyIso L hL q) ≪≫
    Functor.isoWhiskerRight (openExtensionCompactSectionComplexIso U L.obj)
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (.up ℤ) q) ≪≫
    (compactDerivedCohomologyDiagramOnCompactExtensionIso M hM q).symm

/-- Actual native compact-support cohomology commutes with actual derived
open extension by zero, NATURALLY in all opens and their actual derived
corestriction maps. The coefficient object may be any bounded-below object. -/
def openExtensionCompactDerivedCohomologyIso (U : Opens Y)
    [HasDerivedCategory (RealSheaf (TopCat.of U))]
    (A : DerivedCategory.Plus (RealSheaf (TopCat.of U))) (q : ℤ) :
    (Opens.map (openInclusion U)) ⋙ compactDerivedCohomologyDiagram A q ≅
      compactDerivedCohomologyDiagram ((compactOpenExtension U).rightDerivedFunctorPlus.obj A) q := by
  apply Classical.choice
  obtain ⟨b, hb⟩ := A.property
  have : A.IsGE b := (A.isGE_ι_obj_iff b).mp hb
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso A b
  let L := (InjectiveObject.ι (RealSheaf (TopCat.of U))).mapCochainComplexPlus.obj I
  have hL (n : ℤ) : TopCat.Sheaf.IsFlasque (L.obj.X n) := by
    have : Injective (L.obj.X n) :=
      inferInstanceAs (Injective ((InjectiveObject.ι _).obj (I.obj.X n)))
    exact injectiveSheaf_isFlasque (L.obj.X n)
  have he : IsIso ((compactOpenExtension U).rightDerivedFunctorPlusUnit.app L) := by
    dsimp [L]
    infer_instance
  let eM := asIso ((compactOpenExtension U).rightDerivedFunctorPlusUnit.app L) ≪≫
    (compactOpenExtension U).rightDerivedFunctorPlus.mapIso e
  exact ⟨Functor.isoWhiskerLeft (Opens.map (openInclusion U))
      ((compactDerivedCohomologyDiagramFunctor q).mapIso e.symm) ≪≫
    openExtensionCompactDerivedCohomologyOnFlabbyIso U L hL q ≪≫
    (compactDerivedCohomologyDiagramFunctor q).mapIso eM⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
