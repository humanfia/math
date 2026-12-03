import Submission.Obl.hs304_local_verdier_theory_exists.MirrorComparison
import Submission.Obl.hs304_local_verdier_theory_exists.MirrorBidualShift
import Submission.Obl.hs304_local_verdier_theory_exists.CochainComparisonShift

/-! The normalized proper/open comparison preserves either coherent shift sign. -/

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

/-- The same integer-unit sign character on both normalized duals preserves
the original coefficientwise comparison. -/
theorem mirrorCochainComparison_commShift (m : ℤ) (ε : ℤˣ) :
    letI := mirrorCochainCommShift D m ε
    letI := mirrorCochainCommShift E m ε
    NatTrans.CommShift (mirrorCochainComparison F m).hom ℤ := by
  letI := mirrorCochainCommShift D m ε
  letI := mirrorCochainCommShift E m ε
  constructor
  intro n
  ext K i
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, mirrorCochainCommShift_hom_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
  have hn := F.naturality
    (K.unop.XIsoOfEq (by omega : m - (i + n) = (m - i) + -n)).hom
  simp [mirrorCochainComparison, mirrorCochainComparisonApp,
    cochainMap_opCommShift_hom_f, mirrorCochain_map_f,
    HomologicalComplex.XIsoOfEq, eqToHom_map, Units.smul_def,
    F.functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  congr 1
  change _ = (F.compare (K.unop.X ((m - i) + -n))).hom ≫
    E.functor.map (𝟙 (op (F.functor.obj (K.unop.X ((m - i) + -n))))) ≫ _
  rw [E.functor.map_id, Category.id_comp]
  simpa [HomologicalComplex.XIsoOfEq, eqToHom_map,
    BidualityFunctor.compare, Submission.Lib.HS304CategoricalForms.Biduality.map] using hn

end
end Submission.Obl.hs304_local_verdier_theory_exists
