-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/ConstantOpenHomology.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.NativeOpenHomology
import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf
import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance constantOpenHomologyChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    (i : X ⟶ Y) (hi : IsOpenEmbedding i)

local instance constantOpenHomologyRestrictionAdditive :
    (hi.sheafPullback (ModuleCat.{0} ℝ)).Additive := ⟨rfl⟩

/-- Actual sectionwise restriction of the literal real constant sheaf,
through the accepted canonical locally constant comparison. -/
def realConstantOpenSheafIso :
    (hi.sheafPullback (ModuleCat.{0} ℝ)).obj (realConstant Y) ≅ realConstant X :=
  (hi.sheafPullback (ModuleCat.{0} ℝ)).mapIso (constantSheafLocallyConstantIso ℝ Y) ≪≫
    Submission.Obl.hs304_verdier_sphere_line.pullbackLC hi ≪≫
    (constantSheafLocallyConstantIso ℝ X).symm

/-- The native derived restriction of the literal real constant complex
is the literal real constant complex on the source. -/
def realConstantOpenDerivedIso :
    (hi.sheafPullback (ModuleCat.{0} ℝ)).rightDerivedFunctorPlus.obj (realConstantComplex Y) ≅
      realConstantComplex X := by
  let R : RealSheaf Y ⥤ RealSheaf X := hi.sheafPullback (ModuleCat.{0} ℝ)
  letI := openRestriction_exact ℝ i hi
  exact exactDerivedSingleIso R 0 (realConstant Y) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso (realConstantOpenSheafIso i hi)

variable [LocallyCompactSpace X] [LocallyCompactSpace Y]

/-- Native compact-dual cohomology of the actual real constant complex
commutes with ordinary open restriction before any strong duality theory. -/
def rawDerivedRealConstantOpenHomologyIso (r : ℤ) :
    (hi.sheafPullback (ModuleCat.{0} ℝ)).obj
        ((DerivedCategory.homologyFunctor (RealSheaf Y) r).obj
          (rawDerivedCompactDual.obj (op (realConstantComplex Y)))) ≅
      (DerivedCategory.homologyFunctor (RealSheaf X) r).obj
        (rawDerivedCompactDual.obj (op (realConstantComplex X))) :=
  rawDerivedCompactDualOpenHomologyIso i hi (realConstantComplex Y) r ≪≫
    (DerivedCategory.homologyFunctor (RealSheaf X) r).mapIso
      (rawDerivedCompactDual.mapIso (realConstantOpenDerivedIso i hi).op).symm

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
