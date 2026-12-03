-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/ProperCorestriction.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedCochainSupport
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedComparisons
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.DerivedCompositionNaturality

/-! The actual proper compact-section comparison respects actual compact corestriction. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {R : Type} [Ring R] {X Y : TopCat.{0}} [T2Space X] [T2Space Y]

local instance properCorestrictionAdditive {Z : TopCat.{0}} (U : Opens Z) :
    (compactSectionsFunctor (R := R) U).Additive := compactSectionsFunctor_additive U

/-- The ordinary proper comparison commutes with the literal compact
extension maps, naturally in every coefficient sheaf. -/
theorem properCompactSectionsNatIso_corestrict (f : X ⟶ Y) (hf : IsProperMap f)
    {U V : Opens Y} (hUV : U ≤ V) :
    (properCompactSectionsNatIso (R := R) f hf U).hom ≫
        compactCorestrictNat (show (Opens.map f).obj U ≤ (Opens.map f).obj V from fun x hx => hUV hx) =
      Functor.whiskerLeft (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f) (compactCorestrictNat hUV) ≫
        (properCompactSectionsNatIso f hf V).hom := by
  apply NatTrans.ext
  funext F
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact (properCompactSections_corestrict F f hf hUV s).symm

/-- The same actual square with the inverse proper comparisons. -/
theorem properCompactSectionsNatIso_inv_corestrict (f : X ⟶ Y) (hf : IsProperMap f)
    {U V : Opens Y} (hUV : U ≤ V) :
    (properCompactSectionsNatIso (R := R) f hf U).inv ≫
        Functor.whiskerLeft (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f) (compactCorestrictNat hUV) =
      compactCorestrictNat (show (Opens.map f).obj U ≤ (Opens.map f).obj V from fun x hx => hUV hx) ≫
        (properCompactSectionsNatIso f hf V).inv := by
  apply (cancel_mono (properCompactSectionsNatIso (R := R) f hf V).hom).mp
  apply (cancel_epi (properCompactSectionsNatIso (R := R) f hf U).hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (properCompactSectionsNatIso_corestrict f hf hUV).symm

variable [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (ModuleCat.{0} R)]

/-- The canonical actual derived proper comparison commutes with the
canonical actual derived compact corestriction maps. -/
theorem compactDerivedProperIso_corestrict (f : X ⟶ Y) (hf : IsProperMap f)
    {U V : Opens Y} (hUV : U ≤ V) :
    (compactDerivedProperIso (R := R) f hf U).hom ≫
        Functor.whiskerLeft (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlus
          (compactDerivedCorestrict hUV) =
      compactDerivedCorestrict
          (show (Opens.map f).obj U ≤ (Opens.map f).obj V from fun x hx => hUV hx) ≫
        (compactDerivedProperIso f hf V).hom := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} R) f
  let η := compactCorestrictNat (R := R) hUV
  let eU := properCompactSectionsNatIso (R := R) f hf U
  let eV := properCompactSectionsNatIso (R := R) f hf V
  have hd := derivedCompositionIso_naturality_second P (compactSectionsFunctor U) (compactSectionsFunctor V) η
  have he := properCompactSectionsNatIso_inv_corestrict (R := R) f hf hUV
  change (eU.inv.rightDerivedFunctorPlus ≫ (derivedCompositionIso P (compactSectionsFunctor U)).hom) ≫
      Functor.whiskerLeft P.rightDerivedFunctorPlus η.rightDerivedFunctorPlus =
    (compactCorestrictNat
      (show (Opens.map f).obj U ≤ (Opens.map f).obj V from fun x hx => hUV hx)).rightDerivedFunctorPlus ≫
        (eV.inv.rightDerivedFunctorPlus ≫ (derivedCompositionIso P (compactSectionsFunctor V)).hom)
  rw [Category.assoc, ← hd, ← Category.assoc, ← NatTrans.rightDerivedFunctorPlus_comp,
    he, NatTrans.rightDerivedFunctorPlus_comp, Category.assoc]

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
