import Submission.Obl.hs304_local_verdier_theory_exists.OppositePrecomposition
import Submission.Obl.hs304_local_verdier_theory_exists.CochainComparison
import Submission.Obl.hs304_local_verdier_theory_exists.MirrorBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.HomotopyComparison

/-! Proper/open comparisons for the actual odd-dimensional normalized dual. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  [D.functor.Additive] [E.functor.Additive]
  (F : BidualityFunctor D E) [F.functor.Additive]

/-- The original coefficient comparison in the reflected degree. -/
def mirrorCochainComparisonApp (m : ℤ) (K : CochainComplex C ℤ) :
    (F.functor.mapHomologicalComplex (.up ℤ)).obj (mirrorComplex D m K) ≅
      mirrorComplex E m ((F.functor.mapHomologicalComplex (.up ℤ)).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => F.compare (K.X (m - i))) (by
    intro i j hij
    change (F.compare (K.X (m - i))).hom ≫ (-E.map (F.functor.map (K.d (m - j) (m - i)))) =
      F.functor.map (-D.map (K.d (m - j) (m - i))) ≫ (F.compare (K.X (m - j))).hom
    rw [F.functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp]
    exact congrArg Neg.neg (F.naturality (K.d (m - j) (m - i))).symm)

def mirrorCochainComparison (m : ℤ) :
    mirrorCochainFunctor D m ⋙ F.functor.mapHomologicalComplex (.up ℤ) ≅
      (F.functor.mapHomologicalComplex (.up ℤ)).op ⋙ mirrorCochainFunctor E m :=
  NatIso.ofComponents (fun K => mirrorCochainComparisonApp F m K.unop) (by
    intro K L f
    ext i
    exact F.naturality (f.unop.f (m - i)))

/-- The normalized comparison preserves the same coefficientwise mirror
bidual evaluation, including its actual degree transport. -/
def mirrorCochainBidualityFunctor (m : ℤ) :
    BidualityFunctor (mirrorBiduality D m) (mirrorBiduality E m) where
  functor := F.functor.mapHomologicalComplex (.up ℤ)
  comparison := mirrorCochainComparison F m
  coherent K := by
    ext i
    change F.functor.map ((K.XIsoOfEq (show i = m - (m - i) by omega)).hom ≫
        D.evaluation.app (K.X (m - (m - i)))) ≫
        (F.compare (D.obj (K.X (m - (m - i))))).hom =
      ((((F.functor.mapHomologicalComplex (.up ℤ)).obj K).XIsoOfEq
          (show i = m - (m - i) by omega)).hom ≫
        E.evaluation.app (F.functor.obj (K.X (m - (m - i))))) ≫
        E.map (F.compare (K.X (m - (m - i)))).hom
    rw [F.functor.map_comp, Category.assoc, F.coherent]
    have ht : F.functor.map (K.XIsoOfEq (show i = m - (m - i) by omega)).hom =
        (((F.functor.mapHomologicalComplex (.up ℤ)).obj K).XIsoOfEq
          (show i = m - (m - i) by omega)).hom := by
      simp [HomologicalComplex.XIsoOfEq, eqToHom_map]
    rw [ht, Category.assoc]

/-- The specified normalized quotient comparison preserves mirror evaluation. -/
def mirrorToHomotopyBidualityFunctor
    (D : Submission.Lib.HS304CategoricalForms.Biduality C) [D.functor.Additive]
    (m : ℤ) (hm : Odd m) :
    BidualityFunctor (mirrorBiduality D m) (mirrorHomotopyBiduality D m hm) where
  functor := HomotopyCategory.quotient C (.up ℤ)
  comparison := mirrorHomotopyComparison D m hm
  coherent K := descendedBidualEvaluation_compatible
    (mirrorBiduality D m) (HomotopyCategory.quotient C (.up ℤ))
    (mirrorHomotopyFunctor D m) (mirrorHomotopyComparison D m hm)
    (Functor.FullyFaithful.ofFullyFaithful _) K

/-- Ordinary proper/open functors preserve the actual normalized native
homotopy biduality with its original evaluation. -/
def mirrorHomotopyBidualityFunctor (m : ℤ) (hm : Odd m) :
    BidualityFunctor (mirrorHomotopyBiduality D m hm) (mirrorHomotopyBiduality E m hm) := by
  letI : (mirrorToHomotopyBidualityFunctor D m hm).functor.Full :=
    inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).Full
  letI : (mirrorToHomotopyBidualityFunctor D m hm).functor.EssSurj :=
    inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).EssSurj
  exact descendedBidualityFunctor (mirrorToHomotopyBidualityFunctor D m hm)
    ((mirrorCochainBidualityFunctor F m).comp (mirrorToHomotopyBidualityFunctor E m hm))
    (F.functor.mapHomotopyCategory (.up ℤ))
    (F.functor.mapHomotopyCategoryFactors (.up ℤ)).symm
    (fullyFaithfulPrecompositionOp (HomotopyCategory.quotient C (.up ℤ))
      (Functor.FullyFaithful.ofFullyFaithful _))

/-- The normalization for the dimension appearing in `LocalTheory`. -/
def oddNormalizedHomotopyBidualityFunctor (j : ℕ) :
    BidualityFunctor (oddNormalizedHomotopyBiduality D j) (oddNormalizedHomotopyBiduality E j) :=
  mirrorHomotopyBidualityFunctor F (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩

end
end Submission.Obl.hs304_local_verdier_theory_exists
