-- Continued from this LOT tree, o166/x1296, revision f22088e6f6e90a4b1c6e85c8d00b480922632269
-- Source: Submission/Obl/hs304_concrete_character_measures/CochainHomologyCoproducts.lean; earlier source credits retained.
import Submission.Obl.hs304_concrete_character_measures.ShortComplexCoproducts
import Submission.Lib.HS304SheafCharacters.BoundedCoproducts
import Mathlib.Algebra.Homology.HomologicalComplexLimits

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] {ι : Type}
    [HasColimitsOfShape (Discrete ι) C] [HasExactColimitsOfShape (Discrete ι) C]

/-- The three terms of the short complex are evaluations of a complex,
so passage to its short complex preserves the actual coproduct. -/
theorem complex_shortComplex_preservesCoproduct {κ : Type*} (c : ComplexShape κ)
    (K : Discrete ι ⥤ HomologicalComplex C c) (q : κ) :
    PreservesColimit K (HomologicalComplex.shortComplexFunctor C c q) := by
  let F := HomologicalComplex.shortComplexFunctor C c q
  apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit K)
  apply ShortComplex.isColimitOfIsColimitπ
  · change IsColimit ((HomologicalComplex.eval C c (c.prev q)).mapCocone (colimit.cocone K))
    exact isColimitOfPreserves _ (colimit.isColimit K)
  · change IsColimit ((HomologicalComplex.eval C c q).mapCocone (colimit.cocone K))
    exact isColimitOfPreserves _ (colimit.isColimit K)
  · change IsColimit ((HomologicalComplex.eval C c (c.next q)).mapCocone (colimit.cocone K))
    exact isColimitOfPreserves _ (colimit.isColimit K)

/-- Actual cohomology of complexes commutes with every exact coproduct. -/
theorem complex_homology_preservesCoproduct {κ : Type*} (c : ComplexShape κ)
    (K : Discrete ι ⥤ HomologicalComplex C c) (q : κ) :
    PreservesColimit K (HomologicalComplex.homologyFunctor C c q) := by
  let F := HomologicalComplex.shortComplexFunctor C c q
  letI : PreservesColimit K F := complex_shortComplex_preservesCoproduct c K q
  letI : PreservesColimit (K ⋙ F) (ShortComplex.homologyFunctor C) :=
    shortComplex_homology_preservesCoproduct _
  change PreservesColimit K (F ⋙ ShortComplex.homologyFunctor C)
  exact comp_preservesColimit _ _

variable [HasCoproducts.{0} C]

/-- A common lower bound suffices for the same result in the actual
bounded-below cochain category. -/
theorem boundedCochain_homology_preservesCoproduct
    (K : ι → CochainComplex.Plus C) (b : ℤ)
    (hK : ∀ i, (K i).obj.IsStrictlyGE b) (q : ℤ) :
    PreservesColimit (Discrete.functor K)
      (CochainComplex.Plus.ι C ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) q) := by
  letI : PreservesColimit (Discrete.functor K) (CochainComplex.Plus.ι C) :=
    Submission.Lib.HS304SheafCharacters.boundedPlus_inclusion_preservesCoproduct K b hK
  letI : PreservesColimit (Discrete.functor K ⋙ CochainComplex.Plus.ι C)
      (HomologicalComplex.homologyFunctor C (.up ℤ) q) :=
    complex_homology_preservesCoproduct (.up ℤ) _ q
  exact comp_preservesColimit _ _

end
end Submission.Obl.hs304_concrete_character_measures
