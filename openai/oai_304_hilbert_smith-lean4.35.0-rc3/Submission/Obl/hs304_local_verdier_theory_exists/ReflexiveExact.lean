import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveClosure
import Submission.Obl.hs304_local_verdier_theory_exists.NativeBidualExact
import Submission.Obl.hs304_local_verdier_theory_exists.BidualEvaluationReflection

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (D : Biduality C) [D.functor.Additive] [D.functor.CommShift ℤ]
    [D.reflexive.IsTriangulated] [D.functor.IsTriangulated]

/-- Both native exactness fields hold for the restricted duality with its actual
ambient evaluation, including the full bidual connecting square. -/
theorem reflexiveDuality_isExact
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ) : (reflexiveDuality D).IsExact := by
  refine ⟨reflexiveDuality_distinguished D, ?_⟩
  let d := reflexiveDuality D
  let R : Biduality D.reflexive.FullSubcategory :=
    { functor := d.functor
      evaluation := d.bidual.hom
      coherence := d.coherence }
  letI : R.functor.CommShift ℤ := d.commShift
  let e : R.functor ⋙ D.reflexive.ι ≅ D.reflexive.ι.op ⋙ D.functor :=
    D.reflexive.liftCompιIso (D.reflexive.ι.op ⋙ D.functor) _
  letI : NatTrans.CommShift e.hom ℤ :=
    ObjectProperty.commShift_liftCompιIso_hom D.reflexive
      (D.reflexive.ι.op ⋙ D.functor) _
  have hR : letI := rightOpShiftData R.functor
      NatTrans.CommShift R.evaluation ℤ := by
    apply bidualEvaluation_commShift_of_comparison R D D.reflexive.ι e hD
    intro X
    change D.evaluation.app X.obj ≫ 𝟙 _ =
      D.evaluation.app X.obj ≫ D.functor.map (𝟙 _)
    simp
  intro T
  exact duality_exact_square_of_commShift d hR T

end
end Submission.Obl.hs304_local_verdier_theory_exists
