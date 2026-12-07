-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.DerivedLocalizationCoproducts

/-!
# Coproducts of canonical single-degree derived objects

The canonical single functor preserves algebraic coproducts. This
identifies the single of a character sheaf sum with the derived coproduct
of its separate single-character objects.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [EnoughInjectives C]
    [HasCoproducts.{0} C] {ι : Type}

/-- The canonical single complex with its lower bound. -/
def boundedSingleFunctor (n : ℤ) : C ⥤ CochainComplex.Plus C :=
  ObjectProperty.lift _ (CochainComplex.singleFunctor C n)
    (fun _X => ⟨n, inferInstance⟩)

omit [HasDerivedCategory C] [EnoughInjectives C] [HasCoproducts C] in
/-- A single-degree complex functor preserves coproducts in the bounded
below complex category. -/
theorem boundedSingleFunctor_preservesCoproduct (F : ι → C) (n : ℤ) :
    PreservesColimit (Discrete.functor F) (boundedSingleFunctor (C := C) n) := by
  let H := boundedSingleFunctor (C := C) n
  let I := CochainComplex.Plus.ι C
  have : PreservesColimit (Discrete.functor F) (H ⋙ I) := by
    change PreservesColimit (Discrete.functor F) (CochainComplex.singleFunctor C n)
    infer_instance
  exact preservesColimit_of_reflects_of_preserves H I

/-- The canonical single functor preserves arbitrary algebraic
coproducts, with existence provided by a uniform degree bound. -/
theorem derivedPlus_singleFunctor_preservesCoproduct (F : ι → C) (n : ℤ) :
    PreservesColimit (Discrete.functor F) (DerivedCategory.Plus.singleFunctor C n) := by
  let H := boundedSingleFunctor (C := C) n
  have : PreservesColimit (Discrete.functor F) H := boundedSingleFunctor_preservesCoproduct F n
  have hbound (i : ι) : (H.obj (F i)).obj.IsStrictlyGE n := by
    change ((CochainComplex.singleFunctor C n).obj (F i)).IsStrictlyGE n
    infer_instance
  have : PreservesColimit (Discrete.functor (H.obj ∘ F)) DerivedCategory.Plus.Q :=
    derivedPlus_Q_preservesCoproduct _ n hbound
  have : PreservesColimit (Discrete.functor F ⋙ H) DerivedCategory.Plus.Q :=
    preservesColimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete F H).symm
  change PreservesColimit (Discrete.functor F) (H ⋙ DerivedCategory.Plus.Q)
  exact comp_preservesColimit _ _

/-- Coproducts of the canonical single objects exist. -/
theorem derivedPlus_singleFunctor_hasCoproduct (F : ι → C) (n : ℤ) :
    HasCoproduct (fun i => (DerivedCategory.Plus.singleFunctor C n).obj (F i)) := by
  have := derivedPlus_singleFunctor_preservesCoproduct F n
  exact hasCoproduct_of_preservesCoproduct _ F

end

end Submission.Lib.HS304SheafCharacters
