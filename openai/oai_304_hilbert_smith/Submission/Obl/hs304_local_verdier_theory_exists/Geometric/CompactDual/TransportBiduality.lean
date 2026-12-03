-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/TransportBiduality.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.FlabbyFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite

noncomputable section

section General

variable {C : Type*} [Category* C]
    (D : Submission.Lib.HS304CategoricalForms.Biduality C) (F : Cᵒᵖ ⥤ C)
    (e : F ≅ D.functor)

def bidualEvaluationOfIso : 𝟭 C ⟶ F.rightOp ⋙ F :=
  D.evaluation ≫ Functor.whiskerRight (NatTrans.rightOp e.hom) D.functor ≫
    Functor.whiskerLeft F.rightOp e.inv

theorem bidualEvaluationOfIso_coherence (X : C) :
    (bidualEvaluationOfIso D F e).app (F.obj (op X)) ≫
        F.map ((bidualEvaluationOfIso D F e).app X).op = 𝟙 _ := by
  change (D.evaluation.app (F.obj (op X)) ≫
      D.functor.map (e.hom.app (op (F.obj (op X)))).op ≫
        e.inv.app (op (F.obj (op (F.obj (op X)))))) ≫
    F.map ((D.evaluation.app X ≫ D.functor.map (e.hom.app (op X)).op ≫
      e.inv.app (op (F.obj (op X))))).op = 𝟙 _
  simp only [op_comp, Functor.map_comp, Category.assoc]
  rw [← e.inv.naturality_assoc ((e.inv.app (op (F.obj (op X)))).op)]
  rw [← D.functor.map_comp_assoc, ← op_comp, e.inv_hom_id_app, op_id]
  erw [D.functor.map_id (op (D.functor.obj (op (F.obj (op X))))), Category.id_comp]
  rw [← e.inv.naturality_assoc ((D.functor.map (e.hom.app (op X)).op).op)]
  erw [← D.evaluation.naturality_assoc (e.hom.app (op X))]
  erw [← e.inv.naturality (D.evaluation.app X).op]
  erw [← Category.assoc (D.evaluation.app (D.functor.obj (op X)))
    (D.functor.map (D.evaluation.app X).op) _, D.coherence X,
    Category.id_comp, e.hom_inv_id_app]
  rfl

def bidualityOfIso : Submission.Lib.HS304CategoricalForms.Biduality C where
  functor := F
  evaluation := bidualEvaluationOfIso D F e
  coherence := bidualEvaluationOfIso_coherence D F e

end General

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

/-- The actual sheafification-based compact dual has the transported coherent
cutoff evaluation on all flabby sheaves, without asserting reflexivity. -/
def rawFlasqueCompactBiduality :
    Submission.Lib.HS304CategoricalForms.Biduality (FlasqueSheaf K X) :=
  bidualityOfIso flasqueCompactBiduality rawFlasqueCompactDualEndofunctor rawFlasqueCompactDualIso

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
