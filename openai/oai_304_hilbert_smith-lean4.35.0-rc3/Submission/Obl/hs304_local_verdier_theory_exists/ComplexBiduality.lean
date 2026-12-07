import Submission.Lib.HS304CategoricalForms.ReflexiveDuality
import Mathlib.Algebra.Homology.CochainComplexOpposite

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
 (D : Submission.Lib.HS304CategoricalForms.Biduality C) [D.functor.Additive]

-- This is the same ordinary opposite-degree operation as x0609/c17ef93,
-- o164, HS304CompactSections/CompactDual/Complex.lean.
def cochainDual : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex C ℤ :=
 (CochainComplex.opEquivalence C).functor ⋙ D.functor.mapHomologicalComplex (.up ℤ)

def cochainEvaluationApp (K : CochainComplex C ℤ) :
 K ⟶ (cochainDual D).obj (op ((cochainDual D).obj (op K))) where
 f n := (K.XIsoOfEq (show n = - -n by omega)).hom ≫ D.evaluation.app _
 comm' p q hpq := by
  dsimp [cochainDual, CochainComplex.opEquivalence, ChainComplex.cochainComplexEquivalence]
  rw [← Category.assoc, HomologicalComplex.d_comp_XIsoOfEq_hom,
   Category.assoc]
  have h := D.evaluation.naturality (K.d (- -p) (- -q))
  dsimp at h
  rw [← h, ← Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]

def cochainEvaluation :
 𝟭 (CochainComplex C ℤ) ⟶ (cochainDual D).rightOp ⋙ cochainDual D where
 app := cochainEvaluationApp D
 naturality K L f := by
  ext n
  dsimp [cochainEvaluationApp, cochainDual, CochainComplex.opEquivalence,
   ChainComplex.cochainComplexEquivalence]
  rw [← Category.assoc, HomologicalComplex.XIsoOfEq_hom_naturality,
   Category.assoc]
  have h := D.evaluation.naturality (f.f (- -n))
  dsimp at h
  rw [h, Category.assoc]


def cochainBiduality : Submission.Lib.HS304CategoricalForms.Biduality
    (CochainComplex C ℤ) where
  functor := cochainDual D
  evaluation := cochainEvaluation D
  coherence K := by
    ext n
    dsimp [cochainEvaluation, cochainEvaluationApp, cochainDual,
      CochainComplex.opEquivalence, ChainComplex.cochainComplexEquivalence,
      HomologicalComplex.XIsoOfEq]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc
      (D.evaluation.app _) (D.functor.map _) (D.functor.map _), D.coherence]
    rw [← eqToHom_map]
    · simp
    · congr 2; omega

end
end Submission.Obl.hs304_local_verdier_theory_exists
