-- Adapted from: here:o007
import Mathlib

/-! Exact colimits preserve quasi-isomorphisms of diagrams of complexes. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe v u vJ uJ t

namespace Submission.Lib.DerivedCoproducts

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type t} {c : ComplexShape ι} {J : Type uJ} [Category.{vJ} J]

/-- Transpose a diagram of complexes into a complex of diagrams. -/
def complexOfDiagram (F : J ⥤ HomologicalComplex C c) : HomologicalComplex (J ⥤ C) c where
  X n := F ⋙ eval C c n
  d n m := { app j := (F.obj j).d n m
             naturality _ _ f := (F.map f).comm n m }
  shape n m h := by ext j; exact (F.obj j).shape n m h
  d_comp_d' n m k _ _ := by ext j; exact (F.obj j).d_comp_d n m k

/-- Transpose a morphism of diagrams of complexes. -/
def complexOfDiagramMap {F G : J ⥤ HomologicalComplex C c} (f : F ⟶ G) :
    complexOfDiagram F ⟶ complexOfDiagram G where
  f n := whiskerRight f (eval C c n)
  comm' n m _ := by ext j; exact (f.app j).comm n m

/-- Colimits of complexes can be computed by applying colimit to a complex of diagrams. -/
def colimitComplexIso [HasColimitsOfShape J C] (F : J ⥤ HomologicalComplex C c) :
    (colim.mapHomologicalComplex c).obj (complexOfDiagram F) ≅ colimit F :=
  (isColimitCoconeOfHasColimitEval F).coconePointUniqueUpToIso (colimit.isColimit F)

@[reassoc (attr := simp)]
lemma colimitComplexIso_ι_hom [HasColimitsOfShape J C]
    (F : J ⥤ HomologicalComplex C c) (j : J) :
    (coconeOfHasColimitEval F).ι.app j ≫ (colimitComplexIso F).hom = colimit.ι F j :=
  (isColimitCoconeOfHasColimitEval F).fac (colimit.cocone F) j

/-- The comparison with the ordinary colimit is natural in the diagram. -/
lemma colimitComplexIso_naturality [HasColimitsOfShape J C]
    {F G : J ⥤ HomologicalComplex C c} (f : F ⟶ G) :
    (colim.mapHomologicalComplex c).map (complexOfDiagramMap f) ≫
        (colimitComplexIso G).hom = (colimitComplexIso F).hom ≫ colimMap f := by
  apply (isColimitCoconeOfHasColimitEval F).hom_ext
  intro j
  erw [colimitComplexIso_ι_hom_assoc, ι_colimMap]
  have h : (coconeOfHasColimitEval F).ι.app j ≫
      (colim.mapHomologicalComplex c).map (complexOfDiagramMap f) =
      f.app j ≫ (coconeOfHasColimitEval G).ι.app j := by
    ext n
    exact ι_colimMap (whiskerRight f (eval C c n)) j
  rw [← Category.assoc, h, Category.assoc, colimitComplexIso_ι_hom]

/-- A pointwise quasi-isomorphism of diagrams induces a quasi-isomorphism on an exact colimit. -/
lemma quasiIso_colimMap [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
    {F G : J ⥤ HomologicalComplex C c} (f : F ⟶ G) (hf : ∀ j, QuasiIso (f.app j)) :
    QuasiIso (colimMap f) := by
  have h : QuasiIso (complexOfDiagramMap f) := by
    rw [quasiIso_iff_evaluation]
    intro j
    exact hf j
  have : QuasiIso ((colim.mapHomologicalComplex c).map (complexOfDiagramMap f)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology (complexOfDiagramMap f) colim
  exact quasiIso_of_arrow_mk_iso
    ((colim.mapHomologicalComplex c).map (complexOfDiagramMap f)) (colimMap f)
    (Arrow.isoMk (colimitComplexIso F) (colimitComplexIso G) (colimitComplexIso_naturality f).symm)

end Submission.Lib.DerivedCoproducts
