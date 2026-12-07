-- Adapted from: here:o011
import Mathlib

/-! Exact colimits and the canonical homology cocones of complexes. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Lib.ExactColimitHomology

open CategoryTheory Limits

universe u v w t s

variable {J : Type u} [Category.{v} J] {C : Type w} [Category.{t} C]
    [Abelian C] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

/-- The colimit of a short complex of diagrams, with its componentwise inclusion cocone. -/
def shortComplexColimitCocone (S : ShortComplex (J ⥤ C)) :
    Cocone ((ShortComplex.functorEquivalence J C).functor.obj S) where
  pt := S.map colim
  ι :=
    { app j := S.mapNatTrans (colim.ι j)
      naturality i j f := by
        ext <;> dsimp <;> simp only [Category.comp_id, colimit.w] }

/-- This componentwise cocone is a colimit of short complexes. -/
def shortComplexColimitCoconeIsColimit (S : ShortComplex (J ⥤ C)) :
    IsColimit (shortComplexColimitCocone S) := by
  apply ShortComplex.isColimitOfIsColimitπ
  · exact colimit.isColimit S.X₁
  · exact colimit.isColimit S.X₂
  · exact colimit.isColimit S.X₃

/-- Evaluating homology is naturally the homology of the evaluated short complex. -/
def shortComplexHomologyEvaluationIso (S : ShortComplex (J ⥤ C)) :
    ((ShortComplex.functorEquivalence J C).functor.obj S) ⋙ ShortComplex.homologyFunctor C ≅
      S.homology :=
  NatIso.ofComponents (fun j => S.mapHomologyIso ((evaluation J C).obj j)) (by
    intro i j f
    dsimp
    rw [ShortComplex.homologyMap_mapNatTrans]
    simp)

/-- Exact colimits commute with homology, including the canonical inclusion maps. -/
def shortComplexHomologyColimitCoconeIsColimit (S : ShortComplex (J ⥤ C)) :
    IsColimit ((ShortComplex.homologyFunctor C).mapCocone (shortComplexColimitCocone S)) := by
  apply (IsColimit.equivOfNatIsoOfIso (shortComplexHomologyEvaluationIso S)
    _ (colimit.cocone S.homology) ?_).symm (colimit.isColimit _)
  refine Cocone.ext (S.mapHomologyIso colim) ?_
  intro j
  dsimp [shortComplexColimitCocone, shortComplexHomologyEvaluationIso]
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp

/-- The homology functor on short complexes preserves exact colimits. -/
theorem preservesColimitsOfShape_shortComplexHomology :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor C) where
  preservesColimit {F} := by
    let S := (ShortComplex.functorEquivalence J C).inverse.obj F
    have : PreservesColimit ((ShortComplex.functorEquivalence J C).functor.obj S)
        (ShortComplex.homologyFunctor C) :=
      preservesColimit_of_preserves_colimit_cocone (shortComplexColimitCoconeIsColimit S)
        (shortComplexHomologyColimitCoconeIsColimit S)
    exact preservesColimit_of_iso_diagram (K₁ := (ShortComplex.functorEquivalence J C).functor.obj S)
      (ShortComplex.homologyFunctor C)
      ((ShortComplex.functorEquivalence J C).counitIso.app F)

/-- Homology commutes with exact colimit cocones of complexes. -/
def isColimitHomologyMapCocone {ι : Type*} {c : ComplexShape ι}
    {F : J ⥤ HomologicalComplex C c} {k : Cocone F} (hk : IsColimit k) (i : ι) :
    IsColimit ((HomologicalComplex.homologyFunctor C c i).mapCocone k) := by
  letI := preservesColimitsOfShape_shortComplexHomology (J := J) (C := C)
  change IsColimit ((ShortComplex.homologyFunctor C).mapCocone
    ((HomologicalComplex.shortComplexFunctor C c i).mapCocone k))
  apply isColimitOfPreserves (ShortComplex.homologyFunctor C)
  apply ShortComplex.isColimitOfIsColimitπ
  · exact isColimitOfPreserves (HomologicalComplex.eval C c (c.prev i)) hk
  · exact isColimitOfPreserves (HomologicalComplex.eval C c i) hk
  · exact isColimitOfPreserves (HomologicalComplex.eval C c (c.next i)) hk

section GeneralComplexColimits

omit [Abelian C] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] in
/-- A cocone consisting of zero objects is a colimit cocone. -/
def isColimitOfIsZero {J : Type u} [Category.{v} J] {C : Type w} [Category.{t} C]
    [HasZeroMorphisms C] {F : J ⥤ C} (c : Cocone F) (h : IsZero c.pt)
    (hF : ∀ j, IsZero (F.obj j)) : IsColimit c where
  desc _ := 0
  fac _ j := (hF j).eq_of_src _ _
  uniq _ _ _ := h.eq_of_src _ _

/-- Extension by zero along an embedding of complex shapes preserves colimit cocones. -/
def isColimitExtendMapCocone {J : Type u} [Category.{v} J] {C : Type w} [Category.{t} C]
    [HasZeroObject C] [HasZeroMorphisms C] {ι : Type s} {ι' : Type*}
    {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
    [HasColimitsOfShape J C] {F : J ⥤ HomologicalComplex C c}
    {k : Cocone F} (hk : IsColimit k) : IsColimit ((e.extendFunctor C).mapCocone k) := by
  classical
  apply HomologicalComplex.isColimitOfEval
  intro i'
  by_cases h : ∃ i, e.f i = i'
  · let i := h.choose
    have hi : e.f i = i' := h.choose_spec
    letI : PreservesColimit F (e.extendFunctor C ⋙ HomologicalComplex.eval C c' i') :=
      preservesColimit_of_natIso F (e.extendFunctorCompEvalIso C hi).symm
    exact isColimitOfPreserves (e.extendFunctor C ⋙ HomologicalComplex.eval C c' i') hk
  · exact isColimitOfIsZero _ (k.pt.isZero_extend_X e i' (by simpa using h))
      (fun j => (F.obj j).isZero_extend_X e i' (by simpa using h))

/-- Simplicial chains preserve colimit cocones, by the coproduct description in each degree. -/
def isColimitSimplicialChainsMapCocone {J : Type u} [Category.{v} J]
    {C : Type w} [Category.{t} C] [Preadditive C] [HasCoproducts.{s} C]
    {F : J ⥤ SSet.{s}} {k : Cocone F} (hk : IsColimit k) (R : C) :
    IsColimit (((SSet.chainComplexFunctor C).obj R).mapCocone k) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  exact isColimitOfPreserves (sigmaConst.obj R)
    (isColimitOfPreserves ((evaluation _ _).obj (Opposite.op (SimplexCategory.mk n))) hk)

end GeneralComplexColimits

end Submission.Lib.ExactColimitHomology
