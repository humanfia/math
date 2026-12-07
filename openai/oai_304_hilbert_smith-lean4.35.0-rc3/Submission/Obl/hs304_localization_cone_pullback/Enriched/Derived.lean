-- Adapted from this LOT tree, o242, sessions x1195/x1292 (branch x1085),
-- commit 9a5e51bf81cab29a005b012373d94b049f599952,
-- Submission/Obl/hs304_translated_pole_localization_data/Enriched/Derived.lean. Earlier source credits follow.
-- Written for o242 by session x1195 (branch x1085).
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.ComposableArrows
import Submission.Obl.hs304_localization_cone_pullback.Enriched.Homotopy
import Submission.Obl.hs304_localization_cone_pullback.Enriched.HomotopyLower

/-!
# Enriched octahedra in bounded below derived categories

The bounded below homotopy category is a full triangulated subcategory of the
homotopy category, so it has enriched octahedra. The bounded below derived
category is its localization at the quasi-isomorphisms, which have a calculus of
fractions; composable pairs therefore lift, and enriched octahedra pass to the
derived category. The same holds for every category with a fully faithful
triangulated functor into a bounded below derived category.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_localization_cone_pullback.Enriched

open CategoryTheory Category Limits Pretriangulated Triangulated

variable (C : Type*) [Category C] [Abelian C]

/-- TR4+ for the bounded below homotopy category. -/
theorem homotopyCategoryPlus_enrichedOctahedra :
    EnrichedOctahedra (HomotopyCategory.Plus C) :=
  enrichedOctahedra_of_fully_faithful (HomotopyCategory.Plus.ι C)
    (homotopyCategory_enrichedOctahedra (C := C))

/-- TR4+ with both squares for the bounded below homotopy category. -/
theorem homotopyCategoryPlus_biEnrichedOctahedra :
    BiEnrichedOctahedra (HomotopyCategory.Plus C) :=
  biEnrichedOctahedra_of_fully_faithful (HomotopyCategory.Plus.ι C)
    (homotopyCategory_biEnrichedOctahedra (C := C))

variable [HasDerivedCategory C]

/-- **TR4+ for the bounded below derived category.** -/
theorem derivedCategoryPlus_enrichedOctahedra :
    EnrichedOctahedra (DerivedCategory.Plus C) := by
  have : ((DerivedCategory.Plus.Qh (C := C)).mapComposableArrows 2).EssSurj :=
    Localization.essSurj_mapComposableArrows (DerivedCategory.Plus.Qh (C := C))
      (HomotopyCategory.Plus.subcategoryAcyclic C).trW 2
  exact enrichedOctahedra_of_essSurj_mapComposableArrows_two
    (DerivedCategory.Plus.Qh (C := C)) (homotopyCategoryPlus_enrichedOctahedra C)

/-- **TR4+ with both squares for the bounded below derived category.** -/
theorem derivedCategoryPlus_biEnrichedOctahedra :
    BiEnrichedOctahedra (DerivedCategory.Plus C) := by
  have : ((DerivedCategory.Plus.Qh (C := C)).mapComposableArrows 2).EssSurj :=
    Localization.essSurj_mapComposableArrows (DerivedCategory.Plus.Qh (C := C))
      (HomotopyCategory.Plus.subcategoryAcyclic C).trW 2
  exact biEnrichedOctahedra_of_essSurj_mapComposableArrows_two
    (DerivedCategory.Plus.Qh (C := C)) (homotopyCategoryPlus_biEnrichedOctahedra C)

end Submission.Obl.hs304_localization_cone_pullback.Enriched
