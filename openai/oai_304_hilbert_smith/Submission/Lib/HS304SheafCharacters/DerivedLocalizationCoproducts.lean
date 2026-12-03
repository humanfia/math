-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.LocalModelsCoproducts
import Submission.Lib.HS304SheafCharacters.BoundedCoproducts
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# Bounded below derived localization preserves existing coproducts

Bounded below injective complexes provide local target models. Their
mapping property proves preservation by derived localization without
assuming a coproduct in the target in advance.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [EnoughInjectives C]

/-- Every bounded below derived object has a K-injective homotopy model. -/
theorem derivedPlus_exists_local_model (Y : DerivedCategory.Plus C) :
    ∃ Z : HomotopyCategory.Plus C, CochainComplex.IsKInjective Z.obj.as ∧
      Nonempty (DerivedCategory.Plus.Qh.obj Z ≅ Y) := by
  obtain ⟨b, hb⟩ := Y.property
  have : Y.IsGE b := (Y.isGE_ι_obj_iff b).mp hb
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Y b
  let M := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  refine ⟨(HomotopyCategory.Plus.quotient C).obj M, ?_, ?_⟩
  · change CochainComplex.IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L.obj)
    infer_instance
  · exact ⟨(DerivedCategory.Plus.quotientCompQhIso C).app M ≪≫ e⟩

/-- Localization of bounded below homotopy complexes preserves every
existing coproduct. -/
theorem derivedPlus_Qh_preservesCoproduct {ι : Type*}
    (F : ι → HomotopyCategory.Plus C) [HasCoproduct F] :
    PreservesColimit (Discrete.functor F) DerivedCategory.Plus.Qh :=
  preservesCoproduct_of_localModels DerivedCategory.Plus.Qh
    (fun Z => CochainComplex.IsKInjective Z.obj.as)
    derivedPlus_exists_local_model
    (fun A Z hZ => DerivedCategory.Plus.Qh_map_bijective_of_isKInjective A Z hZ) F

/-- Bounded below derived localization preserves every uniformly bounded
below coproduct of complexes. -/
theorem derivedPlus_Q_preservesCoproduct [HasCoproducts.{0} C] {ι : Type}
    (F : ι → CochainComplex.Plus C) (b : ℤ)
    (hF : ∀ i, (F i).obj.IsStrictlyGE b) :
    PreservesColimit (Discrete.functor F) DerivedCategory.Plus.Q := by
  let P := HomotopyCategory.Plus.quotient C
  have : HasCoproduct F := boundedPlus_hasCoproduct F b hF
  have : PreservesColimit (Discrete.functor F) P :=
    boundedPlus_quotient_preservesCoproduct F b hF
  have : HasColimit (Discrete.functor F ⋙ P) :=
    ⟨⟨⟨_, isColimitOfPreserves P (coproductIsCoproduct F)⟩⟩⟩
  have : HasCoproduct (P.obj ∘ F) := hasColimit_of_iso (Discrete.compNatIsoDiscrete F P).symm
  have : PreservesColimit (Discrete.functor (P.obj ∘ F)) DerivedCategory.Plus.Qh :=
    derivedPlus_Qh_preservesCoproduct _
  have : PreservesColimit (Discrete.functor F ⋙ P) DerivedCategory.Plus.Qh :=
    preservesColimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete F P).symm
  have : PreservesColimit (Discrete.functor F) (P ⋙ DerivedCategory.Plus.Qh) :=
    comp_preservesColimit _ _
  exact preservesColimit_of_natIso _ (DerivedCategory.Plus.quotientCompQhIso C)

end

end Submission.Lib.HS304SheafCharacters
