-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CarrierConstants.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CompactCarriers
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubspaceConstants
import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteComplex
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance carrierConstantDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance carrierConstantCore (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance carrierConstantRetracts (Z : TopCat.{0}) :
    (testObjects Z).IsStableUnderRetracts := by dsimp [testObjects]; infer_instance

namespace CompactChartCarrier

variable {n : ℕ} {W : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : W}
    (R : CompactChartCarrier W x₀)

/-- The constant object on the compact carrier is a test object by its
finite convex cover, rather than an assumption about a noncompact chart. -/
theorem constant_mem_test : testObjects R.space.top (realConstantComplex R.space.top) := by
  have h := Poly.subsetConstant_mem_test_of_finite_convex_cover_on_subspace
    (EuclideanSpace ℝ (Fin n)) R.carrier R.carrier (subset_refl _) R.finiteCover
  have heq : (Subtype.val : R.carrier → EuclideanSpace ℝ (Fin n)) ⁻¹' R.carrier = univ := by
    ext x
    simp only [mem_preimage, x.property, mem_univ]
  rw [heq] at h
  let e : Poly.subsetCoefficientComplex R.space.top univ ≅
      realConstantComplex R.space.top :=
    (DerivedCategory.Plus.singleFunctor (RealSheaf R.space.top) 0).mapIso
      (Submission.Obl.hs304_semialgebraic_sphere_duality.subsetCoefficientSheafUnivIso
          R.space.top ≪≫ (Poly.realConstantLocallyConstantIso R.space.top).symm)
  exact (testObjects R.space.top).prop_of_iso e h

def constant : TestCategory R.space.top := ⟨realConstantComplex R.space.top, R.constant_mem_test⟩

/-- The same native constant in any chosen cochain degree. -/
def shiftedConstant (q : ℤ) : TestCategory R.space.top := R.constant⟦-q⟧

def shiftedConstantIso (q : ℤ) :
    (testInclusion R.space.top).obj (R.shiftedConstant q) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf R.space.top) q).obj
        (realConstant R.space.top) :=
  ((testInclusion R.space.top).commShiftIso (-q)).app R.constant ≪≫
    Submission.Obl.hs304_local_dual_stalk_costalk_zero.shiftedConstantSingleIso R.space.top q

end CompactChartCarrier

end
end Submission.hs304_concrete_character_measures.Descent
