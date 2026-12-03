import Submission.Obl.hs304_doldkan_homology_sequential_colimits.SimplicialColimits

namespace Submission.Obl.hs304_relative_dress_fiber_model

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  {J : Type} [Category J] {I : Type} {c : ComplexShape I}
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

/-- Homology preserves every exact-colimit shape. The underlying theorem
landed independently in o122 while the Dress comparison was being developed. -/
scoped instance homologyFunctor_preservesColimitsOfShape (i : I) :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor C c i) :=
  Submission.Obl.hs304_doldkan_homology_sequential_colimits.complexHomologyPreservesColimits c i

/-- The canonical comparison between homology of a colimit and the colimit
of the homology objects. -/
def colimitHomologyIso (F : J ⥤ HomologicalComplex C c) (i : I) :
    (colimit F).homology i ≅
      colimit (F ⋙ HomologicalComplex.homologyFunctor C c i) :=
  preservesColimitIso (HomologicalComplex.homologyFunctor C c i) F

/-- The canonical comparison respects the colimit inclusions. -/
theorem homologyMap_colimitι (F : J ⥤ HomologicalComplex C c) (i : I) (t : J) :
    HomologicalComplex.homologyMap (colimit.ι F t) i ≫
      (colimitHomologyIso F i).hom =
    colimit.ι (F ⋙ HomologicalComplex.homologyFunctor C c i) t :=
  ι_preservesColimitIso_hom (HomologicalComplex.homologyFunctor C c i) F t

end

end Submission.Obl.hs304_relative_dress_fiber_model
