-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.HomotopyCoproducts
import Mathlib.Algebra.Homology.CochainComplexPlus
import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-!
# Uniformly bounded below coproducts

A uniform lower bound permits a degreewise coproduct to be viewed as a
bounded below complex. Its universal property is inherited by the full
subcategory, and by the bounded below homotopy category.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type*} [Category* C] [Preadditive C]
    [HasCoproducts.{0} C] {ι : Type} (F : ι → CochainComplex.Plus C)
    (b : ℤ) (hF : ∀ i, (F i).obj.IsStrictlyGE b)

include hF

/-- The degreewise coproduct retains a common lower bound. -/
theorem bounded_coproduct_isStrictlyGE :
    CochainComplex.IsStrictlyGE (∐ (fun i => (F i).obj)) b := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  apply (isColimitOfHasCoproductOfPreservesColimit
    (HomologicalComplex.eval C (.up ℤ) n) (fun i => (F i).obj)).hom_ext
  intro ⟨i⟩
  have : (F i).obj.IsStrictlyGE b := hF i
  exact ((F i).obj.isZero_of_isStrictlyGE b n hn).eq_of_src _ _

/-- The coproduct object with its uniform lower bound. -/
def boundedCoproduct : CochainComplex.Plus C :=
  ⟨∐ (fun i => (F i).obj), ⟨b, bounded_coproduct_isStrictlyGE F b hF⟩⟩

/-- The bounded coproduct cocone. -/
def boundedCoproductCofan : Cofan F :=
  Cofan.mk (boundedCoproduct F b hF)
    (fun i => ObjectProperty.homMk (Sigma.ι (fun j => (F j).obj) i))

/-- The constructed bounded coproduct has the universal property. -/
def boundedCoproductCofan_isColimit : IsColimit (boundedCoproductCofan F b hF) := by
  refine Cofan.IsColimit.mk _
    (fun s => ObjectProperty.homMk (Sigma.desc (fun i => (s.inj i).hom))) ?_ ?_
  · intro s i
    apply ObjectProperty.hom_ext
    exact Sigma.ι_comp_desc _ i
  · intro s m hm
    apply ObjectProperty.hom_ext
    apply Sigma.hom_ext
    intro i
    have hi := congrArg (fun f => f.hom) (hm i)
    change Sigma.ι (fun j => (F j).obj) i ≫ m.hom =
      Sigma.ι (fun j => (F j).obj) i ≫ Sigma.desc (fun j => (s.inj j).hom)
    rw [Sigma.ι_comp_desc]
    exact hi

/-- A uniformly bounded below family has a coproduct in the bounded
below complex category. -/
theorem boundedPlus_hasCoproduct : HasCoproduct F :=
  ⟨⟨⟨boundedCoproductCofan F b hF, boundedCoproductCofan_isColimit F b hF⟩⟩⟩

/-- Inclusion of bounded below complexes preserves a uniformly bounded coproduct. -/
theorem boundedPlus_inclusion_preservesCoproduct :
    PreservesColimit (Discrete.functor F) (CochainComplex.Plus.ι C) := by
  apply preservesColimit_of_preserves_colimit_cocone (boundedCoproductCofan_isColimit F b hF)
  exact (isColimitMapCoconeCofanMkEquiv _ F
    (fun i => (boundedCoproductCofan F b hF).inj i)).symm (coproductIsCoproduct _)

/-- Bounded below passage to homotopy classes preserves uniformly
bounded coproducts. -/
theorem boundedPlus_quotient_preservesCoproduct :
    PreservesColimit (Discrete.functor F) (HomotopyCategory.Plus.quotient C) := by
  let I := CochainComplex.Plus.ι C
  let Q := HomotopyCategory.quotient C (.up ℤ)
  let P := HomotopyCategory.Plus.quotient C
  let J := HomotopyCategory.Plus.ι C
  have : PreservesColimit (Discrete.functor F) I :=
    boundedPlus_inclusion_preservesCoproduct F b hF
  have : PreservesColimit (Discrete.functor (I.obj ∘ F)) Q :=
    homotopy_quotient_preservesCoproduct (I.obj ∘ F)
  have : PreservesColimit (Discrete.functor F ⋙ I) Q :=
    preservesColimit_of_iso_diagram Q (Discrete.compNatIsoDiscrete F I).symm
  have : PreservesColimit (Discrete.functor F) (I ⋙ Q) := comp_preservesColimit _ _
  have : PreservesColimit (Discrete.functor F) (P ⋙ J) :=
    preservesColimit_of_natIso _ (HomotopyCategory.Plus.quotientCompιIso C).symm
  exact preservesColimit_of_reflects_of_preserves P J

/-- A termwise coproduct-stable isomorphism-invariant property passes to
the terms of a uniformly bounded below coproduct. -/
theorem boundedPlus_coproduct_terms_property [HasCoproduct F]
    (P : C → Prop) (hiso : ∀ {A B : C}, (A ≅ B) → P A → P B)
    (hsum : ∀ G : ι → C, (∀ i, P (G i)) → P (∐ G))
    (hterms : ∀ i n, P ((F i).obj.X n)) : ∀ n, P ((∐ F).obj.X n) := by
  have : PreservesColimit (Discrete.functor F) (CochainComplex.Plus.ι C) :=
    boundedPlus_inclusion_preservesCoproduct F b hF
  intro n
  let E := HomologicalComplex.eval C (.up ℤ) n
  let e : (∐ F).obj.X n ≅ ∐ (fun i => (F i).obj.X n) :=
    E.mapIso (PreservesCoproduct.iso (CochainComplex.Plus.ι C) F) ≪≫
      PreservesCoproduct.iso E (fun i => (F i).obj)
  exact hiso e.symm (hsum _ (fun i => hterms i n))

end

end Submission.Lib.HS304SheafCharacters
