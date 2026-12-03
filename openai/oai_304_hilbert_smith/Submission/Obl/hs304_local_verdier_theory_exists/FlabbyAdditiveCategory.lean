import Submission.Lib.HS304SheafWitt.Basic
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Functor
import Submission.Obl.hs304_compact_source_bounded.LocalExactness
import Submission.Lib.HS304SheafCharacters.SheafProductSections
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! The actual flabby coefficient category contains zero and binary biproducts.
The geometric inputs use the accepted injective/retract/product results. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
open Submission.Lib.HS304SheafWitt
noncomputable section

/-- Flabbiness is closed under actual sheaf isomorphisms. -/
theorem actualFlabby_closedIsomorphisms (X : TopCat.{0}) :
    (Geometric.flasqueSheaves ℝ X).IsClosedUnderIsomorphisms where
  of_iso {F G} e hF := by
    letI : F.IsFlasque := hF
    exact Submission.Obl.hs304_compact_source_bounded.moduleSheaf_isFlasque_of_retract
      ⟨e.inv, e.hom, e.inv_hom_id⟩

local instance flabbyAdditiveIsoClosed (X : TopCat.{0}) :
    (Geometric.flasqueSheaves ℝ X).IsClosedUnderIsomorphisms := actualFlabby_closedIsomorphisms X

/-- The zero sheaf is flabby, using the accepted injective-flabby theorem. -/
theorem actualFlabby_containsZero (X : TopCat.{0}) :
    (Geometric.flasqueSheaves ℝ X).ContainsZero where
  exists_zero := ⟨0, isZero_zero _,
    Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque _⟩

/-- Products of actual flabby sheaves remain flabby. -/
theorem actualFlabby_closedDiscreteLimits (X : TopCat.{0}) (J : Type) :
    (Geometric.flasqueSheaves ℝ X).IsClosedUnderLimitsOfShape (Discrete J) := by
  apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨F, hF⟩
  let G : J → RealSheaf X := F.obj ∘ Discrete.mk
  have hG : TopCat.Sheaf.IsFlasque (∏ᶜ G) :=
    Submission.Lib.HS304SheafCharacters.sheafProduct_isFlasque G (fun j => hF ⟨j⟩)
  exact (Geometric.flasqueSheaves ℝ X).prop_of_iso
    (HasLimit.isoOfNatIso (Discrete.natIsoFunctor (F := F))).symm hG

/-- The concrete coefficient category has an actual zero object. -/
theorem actualFlabby_hasZeroObject (X : TopCat.{0}) : HasZeroObject (Geometric.FlasqueSheaf ℝ X) := by
  have := actualFlabby_containsZero X
  infer_instance

/-- Binary products, inherited through the literal full inclusion, supply
actual binary biproducts in the preadditive coefficient category. -/
theorem actualFlabby_hasBinaryBiproducts (X : TopCat.{0}) :
    HasBinaryBiproducts (Geometric.FlasqueSheaf ℝ X) := by
  have := actualFlabby_closedDiscreteLimits X WalkingPair
  have : HasBinaryProducts (Geometric.FlasqueSheaf ℝ X) := inferInstance
  exact HasBinaryBiproducts.of_hasBinaryProducts

end
end Submission.Obl.hs304_local_verdier_theory_exists
