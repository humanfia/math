-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ConstantCompactComparison.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.CompactCohomologyHomeomorph
import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison

/-! Actual constant coefficients and actual open restriction in compact cohomology. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology

noncomputable section

local instance constantCompactChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The actual sheafification constant complex is identified with the
actual locally constant coefficient model through the canonical comparison. -/
def realConstantComplexLocallyConstantIso (X : TopCat.{0}) :
    realConstantComplex X ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (locallyConstantModuleSheaf ℝ X) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso (constantSheafLocallyConstantIso ℝ X)

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The same canonical coefficient comparison on any ambient open. -/
def realConstantCompactCohomologyIsoOnOpen {X : TopCat.{0}} (U : Opens X) (q : ℤ) :
    compactDerivedSectionCohomology U (realConstantComplex X) q ≅
      compactDerivedSectionCohomology U
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (locallyConstantModuleSheaf ℝ X)) q :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) q).mapIso
    ((compactDerivedSections U).mapIso (realConstantComplexLocallyConstantIso X))

/-- The frozen actual constant coefficients have exactly the compact-support
cohomology computed with the locally constant coefficient model. -/
def realConstantCompactCohomologyIso (X : TopCat.{0}) (q : ℤ) :
    compactDerivedSectionCohomology (⊤ : Opens X) (realConstantComplex X) q ≅
      constantCompactCohomology X q :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) q).mapIso
    ((compactDerivedSections (⊤ : Opens X)).mapIso (realConstantComplexLocallyConstantIso X))

/-- Ambient compact sections over U of the actual constant complex compute
actual compact cohomology of the actual constant sheaf on the open subspace. -/
def ambientConstantCompactCohomologyIso {X : TopCat.{0}} (U : Opens X) (q : ℤ) :
    compactDerivedSectionCohomology U
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (locallyConstantModuleSheaf ℝ X)) q ≅
      constantCompactCohomology (TopCat.of U) q := by
  let i := openInclusion U
  let hi := openInclusion_isOpenEmbedding U
  have he : hi.functor.obj ⊤ = U := by
    ext x
    change (∃ u : U, u ∈ (⊤ : Opens (TopCat.of U)) ∧ i u = x) ↔ x ∈ U
    constructor
    · rintro ⟨u, _, rfl⟩
      exact u.property
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
  let e := compactDerivedOpenSingleIso i hi (⊤ : Opens (TopCat.of U)) (locallyConstantModuleSheaf ℝ X)
  rw [he] at e
  let c := Submission.Obl.hs304_verdier_sphere_line.pullbackLC (ι := i) hi
  exact (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) q).mapIso
    (e ≪≫ (compactDerivedSections (⊤ : Opens (TopCat.of U))).mapIso
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).mapIso c))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
