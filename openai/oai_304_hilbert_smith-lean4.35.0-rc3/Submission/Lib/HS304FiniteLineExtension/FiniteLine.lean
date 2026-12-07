-- Adapted from: here:o208
-- Session x0748, commit d72a096; original proof developed in this LOT tree.
import Submission.Lib.HS304FiniteLineExtension.FiniteExtension

/-! A symmetric real constant line determines normalized duality on every finite coefficient. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304FiniteLineExtension

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C]

local instance finiteLineOppositeLinear : Linear ℝ Cᵒᵖ := oppositeLinear ℝ
local instance finiteLineCoefficientOppositeLinear : Linear ℝ (FGModuleCat.{0} ℝ)ᵒᵖ := oppositeLinear ℝ
local instance finiteLineDualAdditive : finiteVectorDual.Additive := finiteVectorDual_additive
local instance finiteLineDualLinear : finiteVectorDual.Linear ℝ := finiteVectorDual_linear

variable (D : Submission.Lib.HS304CategoricalForms.Duality C)
  [D.functor.Additive] [D.functor.Linear ℝ]
  (F : FGModuleCat.{0} ℝ ⥤ C) [F.Additive] [F.Linear ℝ]

local instance coefficientOpLinear : F.op.Linear ℝ where
  map_smul f r := by
    apply Quiver.Hom.unop_inj
    change F.map (r • f.unop) = r • F.map f.unop
    exact F.map_smul r f.unop

local instance dualityRightOpLinear : D.functor.rightOp.Linear ℝ where
  map_smul f r := by
    apply Quiver.Hom.unop_inj
    change D.functor.map (r • f.op) = r • D.functor.map f.op
    exact D.functor.map_smul r f.op

/-- Extend the specified line identification by finite real linearity. -/
def finiteComparisonOfLine (q : F.obj realLine ≅ D.obj (F.obj realLine)) :
    finiteVectorDual ⋙ F ≅ F.op ⋙ D.functor :=
  finiteOppositeIsoExtension _ _ ((F.mapIso realLinePairingIso).symm ≪≫ q)

theorem finiteComparisonOfLine_line (q : F.obj realLine ≅ D.obj (F.obj realLine)) :
    F.map realLinePairing ≫ ((finiteComparisonOfLine D F q).app (op realLine)).hom = q.hom := by
  rw [show (finiteComparisonOfLine D F q).app (op realLine) =
    (F.mapIso realLinePairingIso).symm ≪≫ q from
      finiteOppositeIsoExtension_app_realLine _ _ _]
  change F.map realLinePairingIso.hom ≫ (F.map realLinePairingIso.inv ≫ q.hom) = q.hom
  rw [← Category.assoc, ← F.map_comp, realLinePairingIso.hom_inv_id, F.map_id,
    Category.id_comp]

/-- Symmetry on the actual real line forces the coefficient biduality square there. -/
theorem finiteComparisonOfLine_coherent_line
    (q : F.obj realLine ≅ D.obj (F.obj realLine))
    (hq : q.hom = (D.eta (F.obj realLine)).hom ≫ D.map q.hom) :
    F.map (finiteVectorBidual.app realLine).hom ≫
        ((finiteComparisonOfLine D F q).app (op (finiteVectorDual.obj (op realLine)))).hom =
      (D.eta (F.obj realLine)).hom ≫
        D.map ((finiteComparisonOfLine D F q).app (op realLine)).hom := by
  let a := finiteComparisonOfLine D F q
  let p := realLinePairingIso
  have hp : p.hom = (finiteVectorBidual.app realLine).hom ≫ finiteVectorDual.map p.hom.op :=
    coefficientPositiveLine.symmetric
  have ha := a.hom.naturality p.hom.op
  change F.map (finiteVectorDual.map p.hom.op) ≫ (a.app (op realLine)).hom =
    (a.app (op (finiteVectorDual.obj (op realLine)))).hom ≫ D.map (F.map p.hom) at ha
  change F.map (finiteVectorBidual.app realLine).hom ≫
      (a.app (op (finiteVectorDual.obj (op realLine)))).hom =
    (D.eta (F.obj realLine)).hom ≫ D.map (a.app (op realLine)).hom
  apply (cancel_mono (D.map (F.map p.hom))).mp
  calc
    _ = F.map ((finiteVectorBidual.app realLine).hom ≫ finiteVectorDual.map p.hom.op) ≫
        (a.app (op realLine)).hom := by
      rw [Category.assoc, ← ha, ← Category.assoc, ← F.map_comp]
    _ = F.map p.hom ≫ (a.app (op realLine)).hom := by rw [← hp]
    _ = q.hom := finiteComparisonOfLine_line D F q
    _ = (D.eta (F.obj realLine)).hom ≫ D.map q.hom := hq
    _ = _ := by
      rw [← finiteComparisonOfLine_line D F q, D.map_comp, Category.assoc]
      rfl

-- Adapted from the same LOT tree, o168, session x0621, commit b321ba4,
-- Submission/Obl/hs304_normalized_reflexive_verdier/LocalizedBiduality.lean:
-- comparisonBidualEvaluation. Only its generic naturality calculation is used.
/-- The coefficient evaluation transported across the actual dual comparison. -/
def finiteComparisonEvaluation (a : finiteVectorDual ⋙ F ≅ F.op ⋙ D.functor) :
    F ⟶ F ⋙ D.functor.rightOp ⋙ D.functor where
  app V := F.map (finiteVectorBidual.app V).hom ≫
    (a.app (op (finiteVectorDual.obj (op V)))).hom ≫ D.map (a.app (op V)).inv
  naturality V W f := by
    dsimp
    have hn := finiteVectorBidual.hom.naturality f
    dsimp at hn
    have he := a.hom.naturality (finiteVectorDual.map f.op).op
    dsimp at he
    have hi := a.inv.naturality f.op
    dsimp at hi
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, hn, F.map_comp, Category.assoc]
    rw [← Category.assoc _ (a.hom.app (op (finiteVectorDual.obj (op W)))), he]
    simp only [Category.assoc]
    rw [← D.functor.map_comp, ← op_comp, ← hi, op_comp, D.functor.map_comp]

/-- The full canonical coefficient evaluation is fixed by symmetry on the line. -/
theorem finiteComparisonOfLine_evaluation
    (q : F.obj realLine ≅ D.obj (F.obj realLine))
    (hq : q.hom = (D.eta (F.obj realLine)).hom ≫ D.map q.hom) :
    finiteComparisonEvaluation D F (finiteComparisonOfLine D F q) =
      Functor.whiskerLeft F D.bidual.hom := by
  apply finiteNatTrans_ext F (F ⋙ D.functor.rightOp ⋙ D.functor)
  change F.map (finiteVectorBidual.app realLine).hom ≫
      ((finiteComparisonOfLine D F q).app (op (finiteVectorDual.obj (op realLine)))).hom ≫
        D.map ((finiteComparisonOfLine D F q).app (op realLine)).inv =
    (D.eta (F.obj realLine)).hom
  rw [← Category.assoc, finiteComparisonOfLine_coherent_line D F q hq]
  simp only [Category.assoc, ← D.map_comp, Iso.inv_hom_id, D.map_id, Category.comp_id]

/-- All finite coefficient biduality equations follow from the one real symmetric line. -/
theorem finiteComparisonOfLine_coherent
    (q : F.obj realLine ≅ D.obj (F.obj realLine))
    (hq : q.hom = (D.eta (F.obj realLine)).hom ≫ D.map q.hom)
    (V : FGModuleCat.{0} ℝ) :
    F.map (finiteVectorBidual.app V).hom ≫
        ((finiteComparisonOfLine D F q).app (op (finiteVectorDual.obj (op V)))).hom =
      (D.eta (F.obj V)).hom ≫ D.map ((finiteComparisonOfLine D F q).app (op V)).hom := by
  have h := congr_app (finiteComparisonOfLine_evaluation D F q hq) V
  have h' := congrArg
    (fun f => f ≫ D.map ((finiteComparisonOfLine D F q).app (op V)).hom) h
  dsimp only [finiteComparisonEvaluation, Functor.whiskerLeft_app] at h'
  rw [Category.assoc, Category.assoc, ← D.map_comp, Iso.hom_inv_id, D.map_id] at h'
  erw [Category.comp_id] at h'
  exact h'

/-- The normalized finite coefficient functor, retaining the specified constant line. -/
def finiteDualityFunctorOfLine
    (q : F.obj realLine ≅ D.obj (F.obj realLine))
    (hq : q.hom = (D.eta (F.obj realLine)).hom ≫ D.map q.hom) :
    Submission.Lib.HS304CategoricalForms.DualityFunctor finiteCoefficientDuality D where
  functor := F
  comparison := finiteComparisonOfLine D F q
  coherent := finiteComparisonOfLine_coherent D F q hq

end

end Submission.Lib.HS304FiniteLineExtension
