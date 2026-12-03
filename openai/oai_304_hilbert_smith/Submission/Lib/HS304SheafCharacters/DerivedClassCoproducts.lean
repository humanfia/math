-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.DerivedExtensionClass
import Submission.Lib.HS304SheafCharacters.DerivedLocalizationCoproducts
import Submission.Lib.HS304SheafCharacters.BoundedFunctorCoproducts
import Submission.Lib.HS304SheafCharacters.CoproductComparisonTransport
import Submission.Lib.HS304SheafCharacters.UniformDerivedModels

/-!
# Derived coproduct preservation through an extension class

A coproduct-preserving additive functor has a coproduct-preserving total
right-derived functor on uniformly bounded complexes in an extension class
whose coproducts stay in that class.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D]
    [HasCoproducts.{0} C] [HasCoproducts.{0} D] {ι : Type}

/-- On a uniformly bounded family of extension-class complexes, the
actual total derived functor preserves the coproduct. -/
theorem rightDerivedFunctorPlus_preserves_extensionCoproduct
    (P : C ⥤ D) [P.Additive] [PreservesColimitsOfShape (Discrete ι) P]
    (S : C → Prop)
    (hiso : ∀ {A B : C}, (A ≅ B) → S A → S B)
    (hinj : ∀ A : C, Injective A → S A)
    (hbiprod : ∀ A B : C, S A → S B → S (A ⊞ B))
    (hquot : ∀ T : ShortComplex C, T.ShortExact → S T.X₁ → S T.X₂ → S T.X₃)
    (hmap : ∀ T : ShortComplex C, T.ShortExact → S T.X₁ → (T.map P).ShortExact)
    (hsum : ∀ F : ι → C, (∀ i, S (F i)) → S (∐ F))
    (K : ι → CochainComplex.Plus C) (b : ℤ)
    (hK : ∀ i, (K i).obj.IsStrictlyGE b) (hterms : ∀ i n, S ((K i).obj.X n)) :
    PreservesColimit (Discrete.functor (fun i => DerivedCategory.Plus.Q.obj (K i)))
      P.rightDerivedFunctorPlus := by
  let Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C := DerivedCategory.Plus.Q
  let R := P.rightDerivedFunctorPlus
  let H := P.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q
  let G := Q ⋙ R
  let η : H ⟶ G := P.rightDerivedFunctorPlusUnit
  have : HasCoproduct K := boundedPlus_hasCoproduct K b hK
  have : PreservesColimit (Discrete.functor K) Q := derivedPlus_Q_preservesCoproduct K b hK
  have : PreservesColimit (Discrete.functor K) P.mapCochainComplexPlus :=
    mapCochainPlus_preservesBoundedCoproduct P K b hK
  have hKP (i : ι) : (P.mapCochainComplexPlus.obj (K i)).obj.IsStrictlyGE b := by
    have : (K i).obj.IsStrictlyGE b := hK i
    change CochainComplex.IsStrictlyGE ((P.mapHomologicalComplex (.up ℤ)).obj (K i).obj) b
    infer_instance
  have : PreservesColimit (Discrete.functor (P.mapCochainComplexPlus.obj ∘ K))
      DerivedCategory.Plus.Q := derivedPlus_Q_preservesCoproduct _ b hKP
  have : PreservesColimit (Discrete.functor K ⋙ P.mapCochainComplexPlus)
      DerivedCategory.Plus.Q :=
    preservesColimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete K P.mapCochainComplexPlus).symm
  have : PreservesColimit (Discrete.functor K) H := comp_preservesColimit _ _
  have : HasCoproduct (fun i => H.obj (K i)) := hasCoproduct_of_preservesCoproduct H K
  have hη (i : ι) : IsIso (η.app (K i)) :=
    rightDerivedFunctorPlusUnit_isIso_of_extensionClass P S hiso hinj hbiprod hquot hmap
      (K i) (hterms i)
  have : IsIso (η.app (∐ K)) :=
    rightDerivedFunctorPlusUnit_isIso_of_extensionClass P S hiso hinj hbiprod hquot hmap _
      (boundedPlus_coproduct_terms_property K b hK S hiso hsum hterms)
  have : HasCoproduct (fun i => G.obj (K i)) :=
    hasCoproduct_of_equiv_of_iso (fun i => H.obj (K i)) (fun i => G.obj (K i))
      (Equiv.refl ι) (fun i => (asIso (η.app (K i))).symm)
  have : PreservesColimit (Discrete.functor K) G := preservesCoproduct_of_comparison H G η K
  have : PreservesColimit (Discrete.functor K ⋙ Q) R := preservesCoproduct_of_composite Q R K
  exact preservesColimit_of_iso_diagram R (Discrete.compNatIsoDiscrete K Q)

/-- A coproduct-stable extension class computes the actual derived
functor on coproducts of arbitrary objects with a common lower bound. -/
theorem rightDerivedFunctorPlus_preserves_uniformCoproduct
    (P : C ⥤ D) [P.Additive] [PreservesColimitsOfShape (Discrete ι) P]
    (S : C → Prop)
    (hiso : ∀ {A B : C}, (A ≅ B) → S A → S B)
    (hinj : ∀ A : C, Injective A → S A)
    (hbiprod : ∀ A B : C, S A → S B → S (A ⊞ B))
    (hquot : ∀ T : ShortComplex C, T.ShortExact → S T.X₁ → S T.X₂ → S T.X₃)
    (hmap : ∀ T : ShortComplex C, T.ShortExact → S T.X₁ → (T.map P).ShortExact)
    (hsum : ∀ F : ι → C, (∀ i, S (F i)) → S (∐ F))
    (A : ι → DerivedCategory.Plus C) (b : ℤ) (hA : ∀ i, (A i).IsGE b) :
    PreservesColimit (Discrete.functor A) P.rightDerivedFunctorPlus := by
  let M := uniformDerivedInjectiveModel A b hA
  have : PreservesColimit (Discrete.functor (fun i => DerivedCategory.Plus.Q.obj (M.family i)))
      P.rightDerivedFunctorPlus :=
    rightDerivedFunctorPlus_preserves_extensionCoproduct P S hiso hinj hbiprod hquot hmap hsum
      M.family b M.family_bound (fun i n => hinj _ (M.family_injective i n))
  let e : Discrete.functor (fun i => DerivedCategory.Plus.Q.obj (M.family i)) ≅
      Discrete.functor A := Discrete.natIso (fun i => M.iso i.as)
  exact preservesColimit_of_iso_diagram P.rightDerivedFunctorPlus e

end

end Submission.Lib.HS304SheafCharacters
