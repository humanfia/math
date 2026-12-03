-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/RelativeCompactSupport.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenDerived
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenConstant
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.RelativeConstant

/-! Actual compactly supported constant cohomology as relative constant cohomology. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_verdier_core_stability
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

local instance relativeCompactChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]
    [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The full actual-to-relative bridge for a constant sheaf on an open
subset of a compact Hausdorff ambient space. -/
def compactConstantRelativeCohomologyIso (U : Opens X)
    [HasDerivedCategory (RealSheaf (TopCat.of U))] (q : ℤ) :
    compactDerivedSectionCohomology (⊤ : Opens (TopCat.of U))
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).obj
          (locallyConstantModuleSheaf ℝ (TopCat.of U))) q ≅
      (H q X).obj (vanishingSheaf (U : Set X)ᶜ) :=
  compactOpenCohomologyIso U _ q ≪≫ (H q X).mapIso (openConstantVanishingIso U)

/-- A nonempty acyclic closed complement in an acyclic preconnected
compact ambient space forces actual compact-support cohomology to vanish. -/
theorem compactConstant_cohomology_isZero (U : Opens X)
    [HasDerivedCategory (RealSheaf (TopCat.of U))]
    (hX : _root_.IsPreconnected (Set.univ : Set X))
    (hZ : _root_.IsPreconnected (U : Set X)ᶜ) (z : ↥((U : Set X)ᶜ))
    (hXacy : ∀ q : ℤ, 0 < q →
      IsZero ((H q X).obj (locallyConstantModuleSheaf ℝ X)))
    (hZacy : ∀ q : ℤ, 0 < q → IsZero ((H q X).obj (L (U : Set X)ᶜ))) (q : ℤ) :
    IsZero (compactDerivedSectionCohomology (⊤ : Opens (TopCat.of U))
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).obj
        (locallyConstantModuleSheaf ℝ (TopCat.of U))) q) :=
  (vanishingSheaf_cohomology_isZero U.isOpen.isClosed_compl hX hZ z hXacy hZacy q).of_iso
    (compactConstantRelativeCohomologyIso U q)

/-- The connecting isomorphism reduces actual compact-support cohomology
to the preceding cohomology of the closed complement. It is the literal
connecting map of the accepted relative sheaf short exact sequence. -/
def compactConstantConnectingIso (U : Opens X)
    [HasDerivedCategory (RealSheaf (TopCat.of U))] (q q' : ℤ) (h : q + 1 = q')
    (hz : IsZero ((H q X).obj (locallyConstantModuleSheaf ℝ X)))
    (hz' : IsZero ((H q' X).obj (locallyConstantModuleSheaf ℝ X))) :
    compactDerivedSectionCohomology (⊤ : Opens (TopCat.of U))
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).obj
          (locallyConstantModuleSheaf ℝ (TopCat.of U))) q' ≅
      (H q X).obj (L (U : Set X)ᶜ) := by
  let hS := vanishingShortComplex_shortExact U.isOpen.isClosed_compl
  let eδ := (LinearEquiv.ofBijective (Hδ hS q q' h).hom
    (Hδ_bijective_of_middle_isZero hS q q' h hz hz')).toModuleIso
  exact compactConstantRelativeCohomologyIso U q' ≪≫ eδ.symm

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
