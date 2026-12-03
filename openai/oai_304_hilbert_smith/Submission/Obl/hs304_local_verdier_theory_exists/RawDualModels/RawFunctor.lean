-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/RawDualModels/RawFunctor.lean.
-- Inlined from this LOT tree, o164, session x0609, commit 2692212b37a38a5c41f13602de59b5ab5d4a3fd7;
-- Submission/Lib/HS304CompactSections/CompactDual/Functor.lean (presheaf functor) and CompactDual/Complex.lean (raw functor).
-- Only the shared definitions needed for the lower-bound proof are retained.
-- Adapted from: here:o164
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualModels.DualPresheaf
import Mathlib.CategoryTheory.Sites.Abelian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

def compactDualPresheafMap {F G : X.Sheaf (ModuleCat.{0} K)} (a : F ⟶ G) :
    compactDualPresheaf G ⟶ compactDualPresheaf F :=
  Functor.whiskerRight (NatTrans.op (compactSectionDiagramMap a))
    (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K)

theorem compactDualPresheafMap_id (F : X.Sheaf (ModuleCat.{0} K)) :
    compactDualPresheafMap (𝟙 F) = 𝟙 (compactDualPresheaf F) := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro s
  rfl

theorem compactDualPresheafMap_comp {F G H : X.Sheaf (ModuleCat.{0} K)}
    (a : F ⟶ G) (b : G ⟶ H) :
    compactDualPresheafMap (a ≫ b) = compactDualPresheafMap b ≫ compactDualPresheafMap a := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro s
  rfl

theorem compactDualPresheafMap_add {F G : X.Sheaf (ModuleCat.{0} K)} (a b : F ⟶ G) :
    compactDualPresheafMap (a + b) = compactDualPresheafMap a + compactDualPresheafMap b := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change Module.Dual K (compactSections G U.unop) at φ
  apply LinearMap.ext
  intro s
  change φ (compactSectionsMap (a + b) U.unop s) =
    φ (compactSectionsMap a U.unop s) + φ (compactSectionsMap b U.unop s)
  have he : compactSectionsMap (a + b) U.unop s =
      compactSectionsMap a U.unop s + compactSectionsMap b U.unop s := Subtype.ext rfl
  rw [he, map_add]

def compactDualPresheafFunctor : (X.Sheaf (ModuleCat.{0} K))ᵒᵖ ⥤
    ((Opens X)ᵒᵖ ⥤ ModuleCat.{0} K) where
  obj F := compactDualPresheaf F.unop
  map a := compactDualPresheafMap a.unop
  map_id F := compactDualPresheafMap_id F.unop
  map_comp a b := compactDualPresheafMap_comp b.unop a.unop

theorem compactDualPresheafFunctor_additive :
    (compactDualPresheafFunctor (K := K) (X := X)).Additive where
  map_add := by
    intro F G a b
    exact compactDualPresheafMap_add a.unop b.unop

/-- Sheafification of the actual compact-section dual presheaf. -/
def rawCompactDualFunctor : (X.Sheaf (ModuleCat.{0} K))ᵒᵖ ⥤ X.Sheaf (ModuleCat.{0} K) :=
  compactDualPresheafFunctor ⋙ presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)

theorem rawCompactDualFunctor_additive : (rawCompactDualFunctor (K := K) (X := X)).Additive := by
  dsimp [rawCompactDualFunctor]
  letI : (compactDualPresheafFunctor (K := K) (X := X)).Additive := compactDualPresheafFunctor_additive
  letI : (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).Additive := by infer_instance
  infer_instance

end
end Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels
