import Submission.Obl.hs304_local_verdier_theory_exists.Descent
import Submission.Obl.hs304_local_verdier_theory_exists.ComplexBiduality

/-! Lift the same proper/open comparison and its evaluation square to cochains. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory Opposite

noncomputable section

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  [D.functor.Additive] [E.functor.Additive]
  (F : BidualityFunctor D E) [F.functor.Additive]

/-- Degreewise lift of the original duality comparison for the ordinary
opposite-degree cochain convention. -/
def cochainComparisonApp (K : CochainComplex C ℤ) :
    (F.functor.mapHomologicalComplex (.up ℤ)).obj ((cochainDual D).obj (op K)) ≅
      (cochainDual E).obj (op ((F.functor.mapHomologicalComplex (.up ℤ)).obj K)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => F.compare (K.X (-n))) (by
    intro p q hpq
    exact (F.naturality (K.d (-q) (-p))).symm)

/-- The degreewise comparison is natural in every cochain map. -/
def cochainComparison :
    cochainDual D ⋙ F.functor.mapHomologicalComplex (.up ℤ) ≅
      (F.functor.mapHomologicalComplex (.up ℤ)).op ⋙ cochainDual E :=
  NatIso.ofComponents (fun K => cochainComparisonApp F K.unop) (by
    intro K L f
    ext n
    exact F.naturality (f.unop.f (-n)))

/-- Cochain lifting retains the original evaluation compatibility, including
the transport from double degree reversal. -/
def cochainBidualityFunctor : BidualityFunctor (cochainBiduality D) (cochainBiduality E) where
  functor := F.functor.mapHomologicalComplex (.up ℤ)
  comparison := cochainComparison F
  coherent K := by
    ext n
    change F.functor.map ((K.XIsoOfEq (show n = - -n by omega)).hom ≫
        D.evaluation.app (K.X (- -n))) ≫ (F.compare (D.obj (K.X (- -n)))).hom =
      ((((F.functor.mapHomologicalComplex (.up ℤ)).obj K).XIsoOfEq
          (show n = - -n by omega)).hom ≫ E.evaluation.app (F.functor.obj (K.X (- -n)))) ≫
        E.map (F.compare (K.X (- -n))).hom
    rw [F.functor.map_comp, Category.assoc, F.coherent]
    have ht : F.functor.map (K.XIsoOfEq (show n = - -n by omega)).hom =
        (((F.functor.mapHomologicalComplex (.up ℤ)).obj K).XIsoOfEq
          (show n = - -n by omega)).hom := by
      simp [HomologicalComplex.XIsoOfEq, eqToHom_map]
    rw [ht, Category.assoc]


/-- A compatible natural isomorphism lifts degreewise with its original pairing
square, including the proper/open composition and base-change isomorphisms. -/
def cochainCompatibleIso {G : BidualityFunctor D E} [G.functor.Additive]
    (a : BidualityFunctor.CompatibleIso F G) :
    BidualityFunctor.CompatibleIso (cochainBidualityFunctor F) (cochainBidualityFunctor G) where
  iso := NatIso.mapHomologicalComplex a.iso (.up ℤ)
  coherent K := by
    ext n
    exact a.coherent (K.X (-n))

/-- The identity law lifts using the standard map-of-complexes identity iso. -/
def cochainIdentityComparison
    (F : BidualityFunctor D D) [F.functor.Additive]
    (a : BidualityFunctor.IdentityComparison F) :
    BidualityFunctor.IdentityComparison (cochainBidualityFunctor F) where
  iso := NatIso.mapHomologicalComplex a.iso (.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso C (.up ℤ)
  coherent K := by
    ext n
    simpa [cochainBidualityFunctor, cochainComparison, cochainComparisonApp,
      cochainBiduality, cochainDual,
      Submission.Lib.HS304CategoricalForms.Biduality.map,
      Submission.Lib.HS304CategoricalForms.Biduality.obj,
      CochainComplex.opEquivalence, ChainComplex.cochainComplexEquivalence]
      using a.coherent (K.X (-n))

end
end Submission.Obl.hs304_local_verdier_theory_exists
