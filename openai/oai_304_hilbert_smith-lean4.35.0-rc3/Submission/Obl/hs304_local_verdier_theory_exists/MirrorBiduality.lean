-- Adapted from this LOT tree, o168, session x0621;
-- source: Submission/Lib/HS304ExactDualityRestriction/MirrorBiduality.lean.
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.ComplexBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.HomotopyBiduality
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Preadditive Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C]
    (D : Biduality C) [D.functor.Additive] (m : ℤ)

/-- The signed reflection about degree `m`: degree `i` is `D(K^(m-i))`.
For odd `m` this is the actual unsigned cochain dual shifted by `-m`. -/
def mirrorComplex (K : CochainComplex C ℤ) : CochainComplex C ℤ where
  X i := D.obj (K.X (m - i))
  d i j := -D.map (K.d (m - j) (m - i))
  shape i j hij := by
    rw [K.shape _ _ (by dsimp at hij ⊢; omega)]
    simp [Biduality.map]
  d_comp_d' i j k _ _ := by
    simp only [neg_comp, comp_neg, neg_neg, Biduality.map, ← D.functor.map_comp, ← op_comp]
    rw [K.d_comp_d]
    simp

/-- The reflected cochain map uses the actual coefficient dual in each degree. -/
def mirrorComplexMap {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    mirrorComplex D m L ⟶ mirrorComplex D m K where
  f i := D.map (f.f (m - i))
  comm' i j _ := by
    dsimp [mirrorComplex]
    rw [comp_neg, neg_comp]
    congr 1
    simp only [Biduality.map, ← D.functor.map_comp, ← op_comp]
    rw [f.comm]

def mirrorCochainFunctor : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex C ℤ where
  obj K := mirrorComplex D m K.unop
  map f := mirrorComplexMap D m f.unop
  map_id K := by ext i; exact D.functor.map_id _
  map_comp f g := by ext i; exact D.functor.map_comp _ _

/-- Reflection twice has its original, degreewise coherent evaluation. -/
def mirrorBidualEvaluationApp (K : CochainComplex C ℤ) :
    K ⟶ (mirrorCochainFunctor D m).obj (op ((mirrorCochainFunctor D m).obj (op K))) where
  f i := (K.XIsoOfEq (show i = m - (m - i) by omega)).hom ≫
    D.evaluation.app (K.X (m - (m - i)))
  comm' i j _ := by
    dsimp [mirrorCochainFunctor, mirrorComplex, Biduality.map]
    simp only [D.functor.map_neg, neg_neg]
    have h := D.evaluation.naturality (K.d (m - (m - i)) (m - (m - j)))
    dsimp at h
    rw [Category.assoc, ← h]
    simp

def mirrorBidualEvaluation :
    𝟭 (CochainComplex C ℤ) ⟶ (mirrorCochainFunctor D m).rightOp ⋙ mirrorCochainFunctor D m where
  app := mirrorBidualEvaluationApp D m
  naturality K L f := by
    ext i
    dsimp [mirrorBidualEvaluationApp, mirrorCochainFunctor, mirrorComplexMap]
    have h := D.evaluation.naturality (f.f (m - (m - i)))
    dsimp at h
    rw [Category.assoc, ← h, ← Category.assoc,
      HomologicalComplex.XIsoOfEq_hom_naturality]
    simp only [Category.assoc]

theorem mirrorBidualEvaluation_coherence (K : CochainComplex C ℤ) :
    (mirrorBidualEvaluation D m).app ((mirrorCochainFunctor D m).obj (op K)) ≫
      (mirrorCochainFunctor D m).map ((mirrorBidualEvaluation D m).app K).op = 𝟙 _ := by
  ext i
  dsimp [mirrorBidualEvaluation, mirrorBidualEvaluationApp, mirrorCochainFunctor,
    mirrorComplexMap, mirrorComplex, Biduality.map]
  simp only [D.functor.map_comp, Category.assoc]
  rw [← Category.assoc (D.evaluation.app _) (D.functor.map _), D.coherence]
  simp [HomologicalComplex.XIsoOfEq, ← eqToHom_map]

def mirrorBiduality : Biduality (CochainComplex C ℤ) where
  functor := mirrorCochainFunctor D m
  evaluation := mirrorBidualEvaluation D m
  coherence := mirrorBidualEvaluation_coherence D m
/-- In odd center degree, the signed mirror is the actual normalized shifted dual. -/
def mirrorComplexShiftIso (hm : Odd m) (K : CochainComplex C ℤ) :
    mirrorComplex D m K ≅ ((cochainDual D).obj (op K))⟦-m⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => D.functor.mapIso (K.XIsoOfEq (show -(i + -m) = m - i by omega)).op) (by
      intro i j _
      dsimp [mirrorComplex, cochainDual, CochainComplex.opEquivalence,
        ChainComplex.cochainComplexEquivalence, Biduality.map]
      simp only [Int.negOnePow_neg, Int.negOnePow_odd m hm, Units.smul_def,
        Units.coe_neg_one, neg_one_zsmul, comp_neg, neg_comp,
        ← D.functor.map_comp, ← op_comp, HomologicalComplex.XIsoOfEq_hom_comp_d,
        HomologicalComplex.d_comp_XIsoOfEq_hom])

/-- The normalization comparison is natural on the actual cochain maps. -/
def mirrorCochainShiftComparison (hm : Odd m) :
    mirrorCochainFunctor D m ≅
      cochainDual D ⋙ shiftFunctor (CochainComplex C ℤ) (-m) :=
  NatIso.ofComponents (fun K => mirrorComplexShiftIso D m hm K.unop) (by
    intro K L f
    ext i
    dsimp [mirrorComplexShiftIso, mirrorCochainFunctor, mirrorComplexMap,
      cochainDual, CochainComplex.opEquivalence,
      ChainComplex.cochainComplexEquivalence, Biduality.map]
    simp only [← D.functor.map_comp, ← op_comp]
    rw [HomologicalComplex.XIsoOfEq_hom_naturality])

/-- The native odd-degree normalization on homotopy classes. -/
def mirrorHomotopyFunctor : (HomotopyCategory C (.up ℤ))ᵒᵖ ⥤ HomotopyCategory C (.up ℤ) :=
  bidualHomotopyFunctor D ⋙ shiftFunctor (HomotopyCategory C (.up ℤ)) (-m)

/-- The actual shifted quotient comparison, including the native quotient shift iso. -/
def mirrorHomotopyComparison (hm : Odd m) :
    (mirrorBiduality D m).functor ⋙ HomotopyCategory.quotient C (.up ℤ) ≅
      (HomotopyCategory.quotient C (.up ℤ)).op ⋙ mirrorHomotopyFunctor D m :=
  Functor.isoWhiskerRight (mirrorCochainShiftComparison D m hm)
      (HomotopyCategory.quotient C (.up ℤ)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (cochainDual D)
      ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso (-m)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (bidualHomotopyComparison D)
      (shiftFunctor (HomotopyCategory C (.up ℤ)) (-m)) ≪≫
    Functor.associator _ _ _

/-- The odd-degree normalized homotopy dual has the actual, coherent mirror evaluation. -/
def mirrorHomotopyBiduality (hm : Odd m) : Biduality (HomotopyCategory C (.up ℤ)) :=
  descendedBiduality (mirrorBiduality D m) (HomotopyCategory.quotient C (.up ℤ))
    (mirrorHomotopyFunctor D m) (mirrorHomotopyComparison D m hm)
    (Functor.FullyFaithful.ofFullyFaithful _)

theorem mirrorHomotopyFunctor_additive : (mirrorHomotopyFunctor D m).Additive := by
  have : (bidualHomotopyFunctor D).Additive := bidualHomotopyFunctor_additive D
  dsimp [mirrorHomotopyFunctor]
  infer_instance

/-- The normalization needed for dimension `2j+3`, with its actual coherent evaluation. -/
def oddNormalizedHomotopyBiduality (j : ℕ) : Biduality (HomotopyCategory C (.up ℤ)) :=
  mirrorHomotopyBiduality D (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩

theorem mirrorCochainFunctor_additive : (mirrorCochainFunctor D m).Additive where
  map_add {K L} {f g} := by
    ext i
    change D.functor.map (f.unop.f (m - i) + g.unop.f (m - i)).op =
      D.functor.map (f.unop.f (m - i)).op + D.functor.map (g.unop.f (m - i)).op
    simp only [op_add, D.functor.map_add]

end
end Submission.Obl.hs304_local_verdier_theory_exists
