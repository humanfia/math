-- Adapted from this LOT tree, o242, sessions x1195/x1292 (branch x1085),
-- commit 9a5e51bf81cab29a005b012373d94b049f599952,
-- Submission/Obl/hs304_translated_pole_localization_data/Enriched/Ambient.lean. Earlier source credits follow.
-- Written for o242 by session x1195 (branch x1085).
import Submission.Obl.hs304_localization_cone_pullback.Enriched.Derived
import Submission.Lib.HS304SheafWitt.Basic

/-!
# Enriched octahedra for the actual sheaf categories

The actual derived sheaf categories `Ambient X` have enriched octahedra (TR4+),
and so has every category with a fully faithful triangulated functor into one of
them, e.g. the categories `J` and `K` of `HS304PoleRowInputs.LocalizationRows`.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_localization_cone_pullback.Enriched

open CategoryTheory Category Limits Pretriangulated Triangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance enrichedAmbientDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- **TR4+ for the actual derived sheaf categories.** -/
theorem ambient_enrichedOctahedra (X : TopCat.{0}) : EnrichedOctahedra (Ambient X) :=
  derivedCategoryPlus_enrichedOctahedra (RealSheaf X)

/-- **TR4+ for categories embedded in an actual derived sheaf category.** -/
theorem enrichedOctahedra_of_ambient_embedding {K : Type*} [Category* K] [HasShift K ℤ]
    [HasZeroObject K] [Preadditive K] [∀ (n : ℤ), (shiftFunctor K n).Additive]
    [Pretriangulated K] (X : TopCat.{0}) (E : K ⥤ Ambient X) [E.CommShift ℤ]
    [E.IsTriangulated] [E.Full] [E.Faithful] : EnrichedOctahedra K :=
  enrichedOctahedra_of_fully_faithful E (ambient_enrichedOctahedra X)

/-- **TR4+ with both squares for the actual derived sheaf categories.** -/
theorem ambient_biEnrichedOctahedra (X : TopCat.{0}) : BiEnrichedOctahedra (Ambient X) :=
  derivedCategoryPlus_biEnrichedOctahedra (RealSheaf X)

/-- **TR4+ with both squares for categories embedded in an actual derived sheaf
category.** -/
theorem biEnrichedOctahedra_of_ambient_embedding {K : Type*} [Category* K] [HasShift K ℤ]
    [HasZeroObject K] [Preadditive K] [∀ (n : ℤ), (shiftFunctor K n).Additive]
    [Pretriangulated K] (X : TopCat.{0}) (E : K ⥤ Ambient X) [E.CommShift ℤ]
    [E.IsTriangulated] [E.Full] [E.Faithful] : BiEnrichedOctahedra K :=
  biEnrichedOctahedra_of_fully_faithful E (ambient_biEnrichedOctahedra X)

end

end Submission.Obl.hs304_localization_cone_pullback.Enriched
