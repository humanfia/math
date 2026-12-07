-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/ActualSemialgebraicCofinality.lean.
-- Earlier source attribution is preserved below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicCofinality
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.GeneratorCutoffs
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.SemialgebraicCutoffPieces

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance actualSemiDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance actualSemiTriangulated (d : ℕ) : (semialgebraicObjects d).IsTriangulated :=
  semiCoverTriangulated d
local instance actualSemiSupport (d : ℕ) (U : Set (TestSpace.sphere d).top) :
    (nativeSupport (semialgebraicObjects d) U).IsTriangulated :=
  nativeSupportTriangulated _ _

/-- The actual semialgebraic generator cutoffs, assembled from the
same-tree source-cell models and actual coefficient-kernel construction. -/
theorem semialgebraic_generator_cutoffs (d : ℕ) : SemialgebraicGeneratorCutoffs d := by
  intro N K hK f hf
  apply SemialgebraicSource.PolyCutoff.generator_hasCutoffsIn_of_sourcePieces K hK f
  intro F V hF hFK hV hFV
  exact SemialgebraicSource.SourceModels.exists_semialgebraic_source_cutoff_pieces
    K hK f hf F V hF hFK hV hFV

/-- Actual semialgebraic open-cover quotients are fully faithful and
retract-dense. No geometric duality or localization premise is needed. -/
theorem semialgebraic_cover_cofinal (d : ℕ)
    (U V : Opens (TestSpace.sphere d).top) (hcover : U ⊔ V = ⊤)
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (L₁ : (nativeSupport (semialgebraicObjects d) V).FullSubcategory ⥤ D₁)
    (L₂ : (semialgebraicObjects d).FullSubcategory ⥤ D₂)
    [L₁.IsLocalization ((nativeSupport (semialgebraicObjects d) U).inverseImage
      (nativeSupport (semialgebraicObjects d) V).ι).trW]
    [L₂.IsLocalization (nativeSupport (semialgebraicObjects d) U).trW]
    (F : D₁ ⥤ D₂)
    (e : L₁ ⋙ F ≅ (nativeSupport (semialgebraicObjects d) V).ι ⋙ L₂) :
    F.Full ∧ F.Faithful ∧ ∀ Y : D₂, ∃ A : D₁, Nonempty (Retract Y (F.obj A)) := by
  exact semialgebraic_cover_cofinal_of_generator_cutoffs d (semialgebraic_generator_cutoffs d)
    U V hcover L₁ L₂ F e

end
end Submission.Obl.hs304_native_cover_cofinality
