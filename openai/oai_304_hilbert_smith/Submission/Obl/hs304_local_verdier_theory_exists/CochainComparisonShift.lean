import Submission.Obl.hs304_local_verdier_theory_exists.CochainComparison
import Submission.Obl.hs304_local_verdier_theory_exists.ComplexBidualShift

/-! The degreewise proper/open comparison respects the actual unscaled shifts
on the two opposite-degree dual operations. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  [D.functor.Additive] [E.functor.Additive]
  (F : BidualityFunctor D E) [F.functor.Additive]

/-- The canonical map on complexes has the identity opposite-shift comparison
in every coefficient degree. -/
theorem cochainMap_opCommShift_hom_f (G : C ⥤ B) [G.Additive]
    (n : ℤ) (K : (CochainComplex C ℤ)ᵒᵖ) (i : ℤ) :
    (((G.mapHomologicalComplex (.up ℤ)).op.commShiftIso n).hom.app K).unop.f i =
      𝟙 (G.obj (K.unop.X (i + -n))) := by
  rw [Functor.op_commShiftIso_hom_app _ K n (-n) (by omega)]
  simp [shiftFunctorOpIso]
  change 𝟙 _ ≫ G.map (𝟙 (K.unop.X (i + -n))) = 𝟙 _
  rw [G.map_id, Category.id_comp]


theorem cochainComparison_commShift :
    letI := cochainDualCommShift D
    letI := cochainDualCommShift E
    NatTrans.CommShift (cochainComparison F).hom ℤ := by
  letI := cochainDualCommShift D
  letI := cochainDualCommShift E
  constructor
  intro n
  ext K i
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app,
    HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    cochainDualCommShift_hom_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
  have hn := F.naturality
    (K.unop.XIsoOfEq (by omega : -(i + n) = -i + -n)).hom
  simp [cochainComparison, cochainComparisonApp,
    cochainMap_opCommShift_hom_f, cochainDual_map_f,
    HomologicalComplex.XIsoOfEq, eqToHom_map]
  change _ = (F.compare (K.unop.X (-i + -n))).hom ≫
    E.functor.map (𝟙 (op (F.functor.obj (K.unop.X (-i + -n))))) ≫ _
  rw [E.functor.map_id, Category.id_comp]
  simpa [HomologicalComplex.XIsoOfEq, eqToHom_map,
    BidualityFunctor.compare, Submission.Lib.HS304CategoricalForms.Biduality.map] using hn

end
end Submission.Obl.hs304_local_verdier_theory_exists
