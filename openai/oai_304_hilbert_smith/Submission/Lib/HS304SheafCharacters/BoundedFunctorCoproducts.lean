-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.BoundedCoproducts
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Coproduct-preserving functors on bounded below complexes
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasCoproducts.{0} C] {ι : Type}

/-- A coproduct-preserving additive functor preserves a uniformly
bounded below coproduct after passing to complexes. -/
theorem mapCochainPlus_preservesBoundedCoproduct (P : C ⥤ D) [P.Additive]
    [PreservesColimitsOfShape (Discrete ι) P]
    (F : ι → CochainComplex.Plus C) (b : ℤ)
    (hF : ∀ i, (F i).obj.IsStrictlyGE b) :
    PreservesColimit (Discrete.functor F) P.mapCochainComplexPlus := by
  let I := CochainComplex.Plus.ι C
  let J := CochainComplex.Plus.ι D
  have : PreservesColimit (Discrete.functor F) I :=
    boundedPlus_inclusion_preservesCoproduct F b hF
  have : PreservesColimit (Discrete.functor F) (I ⋙ P.mapHomologicalComplex (.up ℤ)) :=
    comp_preservesColimit _ _
  have : PreservesColimit (Discrete.functor F) (P.mapCochainComplexPlus ⋙ J) :=
    preservesColimit_of_natIso _ P.mapCochainComplexPlusCompι.symm
  exact preservesColimit_of_reflects_of_preserves P.mapCochainComplexPlus J

end

end Submission.Lib.HS304SheafCharacters
