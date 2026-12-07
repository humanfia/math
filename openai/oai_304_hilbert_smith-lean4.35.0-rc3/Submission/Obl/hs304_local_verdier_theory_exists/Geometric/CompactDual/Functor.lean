-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Functor.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Sheaf
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Flasque

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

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

variable [LocallyCompactSpace X]

def flasqueSheaves (K : Type) [Field K] (X : TopCat.{0}) :
    ObjectProperty (X.Sheaf (ModuleCat.{0} K)) := fun F => TopCat.Sheaf.IsFlasque F

abbrev FlasqueSheaf (K : Type) [Field K] (X : TopCat.{0}) := (flasqueSheaves K X).FullSubcategory

/-- The actual compact-dual sheaf, contravariantly functorial on flabby sheaves. -/
def flasqueCompactDualFunctor : (FlasqueSheaf K X)ᵒᵖ ⥤ X.Sheaf (ModuleCat.{0} K) where
  obj F := by
    letI : TopCat.Sheaf.IsFlasque F.unop.obj := F.unop.property
    exact compactDualSheaf F.unop.obj
  map a := ObjectProperty.homMk (compactDualPresheafMap a.unop.hom)
  map_id F := by
    apply ObjectProperty.hom_ext
    exact compactDualPresheafMap_id F.unop.obj
  map_comp a b := by
    apply ObjectProperty.hom_ext
    exact compactDualPresheafMap_comp b.unop.hom a.unop.hom

theorem flasqueCompactDualFunctor_additive :
    (flasqueCompactDualFunctor (K := K) (X := X)).Additive where
  map_add := by
    intro F G a b
    apply ObjectProperty.hom_ext
    exact compactDualPresheafMap_add a.unop.hom b.unop.hom

/-- The compact-dual functor on injectives uses their actual flabby sheaves. -/
def injectiveCompactDualFunctor :
    (InjectiveObject (X.Sheaf (ModuleCat.{0} K)))ᵒᵖ ⥤ X.Sheaf (ModuleCat.{0} K) where
  obj F := by
    letI : TopCat.Sheaf.IsFlasque F.unop.obj := injectiveSheaf_isFlasque F.unop.obj
    exact compactDualSheaf F.unop.obj
  map a := ObjectProperty.homMk (compactDualPresheafMap a.unop.hom)
  map_id F := by
    apply ObjectProperty.hom_ext
    exact compactDualPresheafMap_id F.unop.obj
  map_comp a b := by
    apply ObjectProperty.hom_ext
    exact compactDualPresheafMap_comp b.unop.hom a.unop.hom

theorem injectiveCompactDualFunctor_additive :
    (injectiveCompactDualFunctor (K := K) (X := X)).Additive where
  map_add := by
    intro F G a b
    apply ObjectProperty.hom_ext
    exact compactDualPresheafMap_add a.unop.hom b.unop.hom

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
