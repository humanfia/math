import Submission.Obl.hs304_local_verdier_theory_exists.MirrorComparison
import Submission.Obl.hs304_local_verdier_theory_exists.DescentComposition

/-! The original coefficient pairing laws survive the same signed mirror
and actual native homotopy quotients. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
noncomputable section
variable {C B A : Type*} [Category* C] [Category* B] [Category* A]
    [Preadditive C] [Preadditive B] [Preadditive A]
    {D : Submission.Lib.HS304CategoricalForms.Biduality C}
    {E : Submission.Lib.HS304CategoricalForms.Biduality B}
    {T : Submission.Lib.HS304CategoricalForms.Biduality A}
    [D.functor.Additive] [E.functor.Additive] [T.functor.Additive]

/-- Keep the specified coefficient pairing square in every reflected degree. -/
def mirrorCochainCompatibleIso {F G : BidualityFunctor D E}
    [F.functor.Additive] [G.functor.Additive]
    (a : BidualityFunctor.CompatibleIso F G) (m : ℤ) :
    BidualityFunctor.CompatibleIso (mirrorCochainBidualityFunctor F m)
      (mirrorCochainBidualityFunctor G m) where
  iso := NatIso.mapHomologicalComplex a.iso (.up ℤ)
  coherent K := by
    ext i
    exact a.coherent (K.X (m - i))

/-- The standard map-of-complexes composition iso preserves the mirror pairing. -/
def mirrorCochainCompositionCompatibleIso (F : BidualityFunctor D E)
    (G : BidualityFunctor E T) [F.functor.Additive] [G.functor.Additive] (m : ℤ) :
    letI : (F.comp G).functor.Additive := inferInstanceAs (F.functor ⋙ G.functor).Additive
    BidualityFunctor.CompatibleIso
      ((mirrorCochainBidualityFunctor F m).comp (mirrorCochainBidualityFunctor G m))
      (mirrorCochainBidualityFunctor (F.comp G) m) := by
  letI : (F.comp G).functor.Additive := inferInstanceAs (F.functor ⋙ G.functor).Additive
  refine
    { iso := Functor.mapHomologicalComplexCompIso (Iso.refl (F.functor ⋙ G.functor)) (.up ℤ)
      coherent := ?_ }
  intro K
  ext i
  simp [mirrorCochainBidualityFunctor, mirrorCochainComparison, mirrorCochainComparisonApp,
    BidualityFunctor.comp, BidualityFunctor.compare,
    Submission.Lib.HS304CategoricalForms.Biduality.map,
    CategoryTheory.Functor.map_id]
  change G.functor.map (F.compare (K.X (m - i))).hom ≫
    (G.compare (F.functor.obj (K.X (m - i)))).hom ≫
    T.functor.map (𝟙 (op (G.functor.obj (F.functor.obj (K.X (m - i)))))) = _
  rw [T.functor.map_id, Category.comp_id]
  rfl

/-- The actual identity comparison lifts with the native map-of-complexes unit. -/
def mirrorCochainIdentityComparison (F : BidualityFunctor D D) [F.functor.Additive]
    (a : BidualityFunctor.IdentityComparison F) (m : ℤ) :
    BidualityFunctor.IdentityComparison (mirrorCochainBidualityFunctor F m) where
  iso := NatIso.mapHomologicalComplex a.iso (.up ℤ) ≪≫ Functor.mapHomologicalComplexIdIso C (.up ℤ)
  coherent K := by
    ext i
    simpa [mirrorCochainBidualityFunctor, mirrorCochainComparison, mirrorCochainComparisonApp,
      mirrorBiduality, mirrorCochainFunctor, mirrorComplex, mirrorComplexMap,
      CategoryTheory.Functor.map_id,
      Submission.Lib.HS304CategoricalForms.Biduality.map,
      Submission.Lib.HS304CategoricalForms.Biduality.obj]
      using a.coherent (K.X (m - i))

/-- The specified pairing iso descends to the actual native homotopy functors. -/
def mirrorHomotopyCompatibleIso {F G : BidualityFunctor D E}
    [F.functor.Additive] [G.functor.Additive]
    (a : BidualityFunctor.CompatibleIso F G) (m : ℤ) (hm : Odd m) :
    BidualityFunctor.CompatibleIso (mirrorHomotopyBidualityFunctor F m hm)
      (mirrorHomotopyBidualityFunctor G m hm) := by
  let Q := mirrorToHomotopyBidualityFunctor D m hm
  let R := mirrorToHomotopyBidualityFunctor E m hm
  letI : Q.functor.EssSurj := inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).EssSurj
  exact descendedCompatibleIsoOfModels Q
    ((mirrorCochainBidualityFunctor F m).comp R) ((mirrorCochainBidualityFunctor G m).comp R)
    (F.functor.mapHomotopyCategory (.up ℤ)) (G.functor.mapHomotopyCategory (.up ℤ))
    (F.functor.mapHomotopyCategoryFactors (.up ℤ)).symm
    (G.functor.mapHomotopyCategoryFactors (.up ℤ)).symm
    ((mirrorCochainCompatibleIso a m).whiskerRight R)
    (fullyFaithfulPrecompositionOp (HomotopyCategory.quotient C (.up ℤ))
      (Functor.FullyFaithful.ofFullyFaithful _))
    (Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft _ _ _).obj (HomotopyCategory.quotient C (.up ℤ))))

/-- Identity descends to the literal native identity, with the original pairing. -/
def mirrorHomotopyIdentityComparison (F : BidualityFunctor D D) [F.functor.Additive]
    (a : BidualityFunctor.IdentityComparison F) (m : ℤ) (hm : Odd m) :
    BidualityFunctor.IdentityComparison (mirrorHomotopyBidualityFunctor F m hm) := by
  let Q := mirrorToHomotopyBidualityFunctor D m hm
  let K := mirrorCochainBidualityFunctor F m
  letI : Q.functor.EssSurj := inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).EssSurj
  let e := ((mirrorCochainIdentityComparison F a m).compatible.whiskerRight Q).trans
    (BidualityFunctor.CompatibleIso.leftUnitor Q)
  exact descendedIdentityComparisonOfModels Q (K.comp Q)
    (F.functor.mapHomotopyCategory (.up ℤ))
    (F.functor.mapHomotopyCategoryFactors (.up ℤ)).symm e
    (fullyFaithfulPrecompositionOp (HomotopyCategory.quotient C (.up ℤ))
      (Functor.FullyFaithful.ofFullyFaithful _))
    (Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft _ _ _).obj (HomotopyCategory.quotient C (.up ℤ))))

/-- Native quotient precomposition is fully faithful with any target category. -/
def homotopyQuotientPrecompositionFullyFaithful
    (C₀ : Type*) [Category* C₀] [Preadditive C₀] (R : Type*) [Category* R] :
    ((Functor.whiskeringLeft (CochainComplex C₀ ℤ) (HomotopyCategory C₀ (.up ℤ)) R).obj
      (HomotopyCategory.quotient C₀ (.up ℤ))).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

/-- The composite homotopy functors retain precisely the descended coefficient
composition square, through the native model factorization isomorphisms. -/
def mirrorHomotopyCompositionCompatibleIso (F : BidualityFunctor D E)
    (G : BidualityFunctor E T) [F.functor.Additive] [G.functor.Additive]
    (m : ℤ) (hm : Odd m) :
    letI : (F.comp G).functor.Additive := inferInstanceAs (F.functor ⋙ G.functor).Additive
    BidualityFunctor.CompatibleIso
      ((mirrorHomotopyBidualityFunctor F m hm).comp (mirrorHomotopyBidualityFunctor G m hm))
      (mirrorHomotopyBidualityFunctor (F.comp G) m hm) := by
  letI : (F.comp G).functor.Additive := inferInstanceAs (F.functor ⋙ G.functor).Additive
  let Q₀ := mirrorToHomotopyBidualityFunctor D m hm
  let Q₁ := mirrorToHomotopyBidualityFunctor E m hm
  let Q₂ := mirrorToHomotopyBidualityFunctor T m hm
  let K := mirrorCochainBidualityFunctor F m
  let L := mirrorCochainBidualityFunctor G m
  let H := F.functor.mapHomotopyCategory (.up ℤ)
  let I := G.functor.mapHomotopyCategory (.up ℤ)
  let p := (F.functor.mapHomotopyCategoryFactors (.up ℤ)).symm
  let q := (G.functor.mapHomotopyCategoryFactors (.up ℤ)).symm
  letI : Q₀.functor.EssSurj := inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).EssSurj
  letI : Q₁.functor.EssSurj := inferInstanceAs (HomotopyCategory.quotient B (.up ℤ)).EssSurj
  let h₀ := fullyFaithfulPrecompositionOp (HomotopyCategory.quotient C (.up ℤ))
    (homotopyQuotientPrecompositionFullyFaithful C (HomotopyCategory B (.up ℤ))ᵒᵖ)
  let h₁ := fullyFaithfulPrecompositionOp (HomotopyCategory.quotient B (.up ℤ))
    (homotopyQuotientPrecompositionFullyFaithful B (HomotopyCategory A (.up ℤ))ᵒᵖ)
  let h₂ := fullyFaithfulPrecompositionOp (HomotopyCategory.quotient C (.up ℤ))
    (homotopyQuotientPrecompositionFullyFaithful C (HomotopyCategory A (.up ℤ))ᵒᵖ)
  let h₃ := homotopyQuotientPrecompositionFullyFaithful C (HomotopyCategory A (.up ℤ))
  let a := descendedCompositionCompatibleIso Q₀ Q₁ Q₂ K L H I p q h₀ h₁ h₂ h₃
  let s := composeModelFactorization Q₀.functor Q₁.functor Q₂.functor K.functor L.functor H I p q
  let b := descendedCompatibleIsoOfModels Q₀ ((K.comp L).comp Q₂)
    ((mirrorCochainBidualityFunctor (F.comp G) m).comp Q₂)
    (H ⋙ I) ((F.comp G).functor.mapHomotopyCategory (.up ℤ)) s
    ((F.comp G).functor.mapHomotopyCategoryFactors (.up ℤ)).symm
    ((mirrorCochainCompositionCompatibleIso F G m).whiskerRight Q₂) h₂ h₃
  exact a.trans b

end
end Submission.Obl.hs304_local_verdier_theory_exists
