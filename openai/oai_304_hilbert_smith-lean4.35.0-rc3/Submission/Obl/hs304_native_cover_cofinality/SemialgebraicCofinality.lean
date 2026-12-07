-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicCofinality.lean.
-- Earlier source attribution is preserved below.
import Submission.Obl.hs304_native_cover_cofinality.NativeCutoffClosure
import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped ZeroObject

noncomputable section

local instance semiCoverDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance semiCoverNonempty (d : ℕ) : (semialgebraicGenerators d).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance semiCoverTriangulated (d : ℕ) : (semialgebraicObjects d).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance semiCoverIso (d : ℕ) :
    (semialgebraicObjects d).IsClosedUnderIsomorphisms := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance semiCoverSupport (d : ℕ) (U : Set (TestSpace.sphere d).top) :
    (nativeSupport (semialgebraicObjects d) U).IsTriangulated :=
  nativeSupportTriangulated _ _
local instance semiCoverCompact (d : ℕ) : CompactSpace (TestSpace.sphere d).top := by
  change CompactSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
  exact isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-- The remaining geometric assertion concerns the literal direct-image
generators, with their actual Boolean-polynomial graphs. -/
def SemialgebraicGeneratorCutoffs (d : ℕ) : Prop :=
  ∀ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (_hK : K.faces.Finite) (f : C(↥K.space, (TestSpace.sphere d).top)),
    PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f) →
      HasNativeCutoffs (semialgebraicObjects d)
        ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space)))

/-- Literal generator cutoffs supply all stabilized native cutoffs in the
fixed semialgebraic category, including isomorphic generators and zero. -/
theorem semialgebraic_stabilized_cutoffs_of_generators (d : ℕ)
    (h : SemialgebraicGeneratorCutoffs d) :
    StabilizedNativeCutoffs (semialgebraicObjects d) := by
  apply stabilizedNativeCutoffs_of_generators
    (semialgebraicObjects d) (semialgebraicGenerators d) rfl
  intro A hA
  rcases hA with rfl | ⟨N, K, hK, f, hf, ⟨e⟩⟩
  · exact zero_hasNativeCutoffs _
  · exact HasNativeCutoffs.of_iso _ (h N K hK f hf) e.symm

/-- The actual semialgebraic cover quotient has the required cofinality
once the explicit geometric cutoff construction on its generators is given. -/
theorem semialgebraic_cover_cofinal_of_generator_cutoffs (d : ℕ)
    (h : SemialgebraicGeneratorCutoffs d)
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
  exact native_cover_cofinal (TestSpace.sphere d) (semialgebraicObjects d)
    (semialgebraic_stabilized_cutoffs_of_generators d h) U V hcover L₁ L₂ F e

end
end Submission.Obl.hs304_native_cover_cofinality
