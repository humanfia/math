-- Adapted from this LOT tree, o168, session x0894, commit
-- 53c63a566d0223a1d46dc30d44fe7edb6d4e2282,
-- Submission/Obl/hs304_normalized_reflexive_verdier/CoefficientDualComparisonShift.lean.
-- Original source credits are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.CoefficientDualComparison
import Submission.Obl.hs304_local_verdier_theory_exists.ComplexBidualShift
import Submission.Obl.hs304_open_core_image_duality.OpenRestrictionUniqueness

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory Category Functor Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Contravariant

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C]
    (P : ObjectProperty C) (D : Biduality P.FullSubcategory) [D.functor.Additive]
    (F : Cᵒᵖ ⥤ C) [F.Additive]
    (e : D.functor ⋙ P.ι ≅ P.ι.op ⋙ F)

/-- A comparison of coefficient functors commutes with the native reversed
cochain shifts. -/
theorem coefficientComplexDualComparison_commShift :
    letI := cochainDualCommShift D
    NatTrans.CommShift (coefficientComplexDualComparison P D F e).hom ℤ := by
  letI := cochainDualCommShift D
  constructor
  intro n
  ext K i
  simp [Functor.commShiftIso_comp_hom_app,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    cochainDualCommShift_hom_f,
    Contravariant.commShiftIso_eq, Contravariant.shiftNatIso_hom_app_f,
    Functor.op_commShiftIso_hom_app _ _ n (-n) (by omega),
    coefficientComplexDualComparison]
  simp only [shiftFunctorOpIso, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  erw [unop_id, HomologicalComplex.id_f]
  change _ = _ ≫ F.map (𝟙 _) ≫ _
  rw [F.map_id, id_comp]
  have hmap {a b : ℤ} (h : a = b) :
      (((P.ι.mapHomologicalComplex (.up ℤ)).obj K.unop).XIsoOfEq h).hom =
        P.ι.map (K.unop.XIsoOfEq h).hom := by
    subst h
    simp
  rw [hmap]
  exact e.hom.naturality (K.unop.XIsoOfEq
    (by omega : -(i + n) = -i + -n)).hom.op

end

end Submission.Obl.hs304_local_verdier_theory_exists
