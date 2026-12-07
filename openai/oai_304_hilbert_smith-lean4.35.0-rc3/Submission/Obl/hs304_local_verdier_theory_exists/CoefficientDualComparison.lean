-- Adapted from this LOT tree, o168, session x0894, commit
-- 53c63a566d0223a1d46dc30d44fe7edb6d4e2282,
-- Submission/Obl/hs304_normalized_reflexive_verdier/CoefficientDualComparison.lean.
-- Original source credits are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.HomotopyBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.Contravariant.Homotopy
import Mathlib.Algebra.Homology.FullSubcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory Category Functor Opposite
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C]
    (P : ObjectProperty C) (D : Biduality P.FullSubcategory) [D.functor.Additive]
    (F : Cᵒᵖ ⥤ C) [F.Additive]
    (e : D.functor ⋙ P.ι ≅ P.ι.op ⋙ F)

/-- The coefficient-level comparison induces the actual degree-reversed
cochain comparison after including the coefficient category. -/
def coefficientComplexDualComparison :
    cochainDual D ⋙ P.ι.mapHomologicalComplex (.up ℤ) ≅
      (P.ι.mapHomologicalComplex (.up ℤ)).op ⋙ Contravariant.complexFunctor F :=
  NatIso.ofComponents (fun K => HomologicalComplex.Hom.isoOfComponents
    (fun n => e.app (op (K.unop.X (-n)))) (by
      intro i j _
      exact (e.hom.naturality (K.unop.d (-j) (-i)).op).symm)) (by
        intro K L f
        ext n
        exact e.hom.naturality (f.unop.f (-n)).op)

/-- The same comparison holds for the actual homotopy quotient. -/
def coefficientHomotopyDualComparison :
    (homotopyBiduality D).functor ⋙ P.ι.mapHomotopyCategory (.up ℤ) ≅
      (P.ι.mapHomotopyCategory (.up ℤ)).op ⋙ (Contravariant.homotopyFunctorCov F).leftOp :=
  NatIso.ofComponents (fun K =>
    (HomotopyCategory.quotient C (.up ℤ)).mapIso
      ((coefficientComplexDualComparison P D F e).app (op K.unop.as))) (by
        intro K L f
        change (P.ι.mapHomotopyCategory (.up ℤ)).map
            ((bidualHomotopyFunctor D).map f) ≫ _ = _
        obtain ⟨f, hf⟩ := (HomotopyCategory.quotient P.FullSubcategory (.up ℤ)).map_surjective f.unop
        have hf' := congrArg Quiver.Hom.op hf
        dsimp only [Quiver.Hom.op_unop] at hf'
        rw [← hf']
        have h := (HomotopyCategory.quotient C (.up ℤ)).congr_map
          ((coefficientComplexDualComparison P D F e).hom.naturality f.op)
        simpa [bidualHomotopyFunctor, bidualHomotopyFunctorCovariant,
          Functor.mapHomotopyCategory, Contravariant.homotopyFunctorCov,
          Contravariant.complexToHomotopyOp, Contravariant.complexFunctorCov,
          CategoryTheory.Quotient.lift, CategoryTheory.Quotient.functor,
          HomotopyCategory.quotient,
          Functor.map_comp] using h)

end

end Submission.Obl.hs304_local_verdier_theory_exists
