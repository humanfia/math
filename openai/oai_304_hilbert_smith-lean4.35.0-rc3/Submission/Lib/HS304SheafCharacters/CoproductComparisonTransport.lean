-- Adapted from: here:o004
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Transporting coproduct preservation through a comparison

Isomorphisms on the objects of a selected family and on its coproduct
suffice to transfer preservation. The comparison need not be invertible
on other objects.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]

/-- A natural comparison's invertibility only on a family and its
coproduct suffices to transfer coproduct preservation. -/
theorem preservesCoproduct_of_comparison (H G : A ⥤ C) (η : H ⟶ G)
    {ι : Type*} (F : ι → A) [HasCoproduct F]
    [HasCoproduct (fun i => H.obj (F i))] [HasCoproduct (fun i => G.obj (F i))]
    [PreservesColimit (Discrete.functor F) H]
    [∀ i, IsIso (η.app (F i))] [IsIso (η.app (∐ F))] :
    PreservesColimit (Discrete.functor F) G := by
  have : IsIso (CategoryTheory.Limits.Sigma.map (fun i => η.app (F i))) := by
    refine ⟨⟨CategoryTheory.Limits.Sigma.map (fun i => inv (η.app (F i))), ?_, ?_⟩⟩
    all_goals
      apply Sigma.hom_ext
      intro i
      simp
  have heq : sigmaComparison H F ≫ η.app (∐ F) =
      CategoryTheory.Limits.Sigma.map (fun i => η.app (F i)) ≫ sigmaComparison G F := by
    apply Sigma.hom_ext
    intro i
    change Sigma.ι (fun i => H.obj (F i)) i ≫ (sigmaComparison H F ≫ η.app (∐ F)) =
      Sigma.ι (fun i => H.obj (F i)) i ≫
        (CategoryTheory.Limits.Sigma.map (fun i => η.app (F i)) ≫ sigmaComparison G F)
    rw [← Category.assoc, ι_comp_sigmaComparison, ← Category.assoc,
      Sigma.ι_map, Category.assoc, ι_comp_sigmaComparison]
    exact η.naturality (Sigma.ι F i)
  have : IsIso (CategoryTheory.Limits.Sigma.map (fun i => η.app (F i)) ≫ sigmaComparison G F) := by
    rw [← heq]
    infer_instance
  have : IsIso (sigmaComparison G F) := (isIso_comp_left_iff
    (CategoryTheory.Limits.Sigma.map (fun i => η.app (F i))) (sigmaComparison G F)).mp
      inferInstance
  exact PreservesCoproduct.of_iso_comparison G F

/-- Preservation by a composite descends to the second functor on the
image of a coproduct preserved by the first. -/
theorem preservesCoproduct_of_composite (Q : A ⥤ B) (R : B ⥤ C)
    {ι : Type*} (F : ι → A) [HasCoproduct F]
    [PreservesColimit (Discrete.functor F) Q]
    [PreservesColimit (Discrete.functor F) (Q ⋙ R)] :
    PreservesColimit (Discrete.functor F ⋙ Q) R := by
  apply preservesColimit_of_preserves_colimit_cocone
    (isColimitOfPreserves Q (coproductIsCoproduct F))
  exact isColimitOfPreserves (Q ⋙ R) (coproductIsCoproduct F)

end

end Submission.Lib.HS304SheafCharacters
