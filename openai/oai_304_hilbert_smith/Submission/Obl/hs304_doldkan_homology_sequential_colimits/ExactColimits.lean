import Mathlib.Algebra.Homology.ShortComplex.Limits
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits

open CategoryTheory Limits

namespace Submission.Obl.hs304_doldkan_homology_sequential_colimits

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {J : Type u'} [Category.{v'} J]

/-- Homology of a short complex of diagrams is computed objectwise. -/
noncomputable def diagramHomologyIso (F : J ⥤ ShortComplex C) :
    F ⋙ ShortComplex.homologyFunctor C ≅
      ((ShortComplex.functorEquivalence J C).inverse.obj F).homology := by
  let S := (ShortComplex.functorEquivalence J C).inverse.obj F
  refine NatIso.ofComponents (fun j => S.mapHomologyIso ((evaluation J C).obj j)) ?_
  intro i j f
  change ShortComplex.homologyMap (S.mapNatTrans ((evaluation J C).map f)) ≫
      (S.mapHomologyIso ((evaluation J C).obj j)).hom =
    (S.mapHomologyIso ((evaluation J C).obj i)).hom ≫ S.homology.map f
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp

/-- Exact colimits commute with homology of short complexes. -/
lemma shortHomologyPreservesColimits [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor C) := by
  refine ⟨fun {F} => ?_⟩
  refine preservesColimit_of_preserves_colimit_cocone
    (ShortComplex.isColimitColimitCocone F) ?_
  let S := (ShortComplex.functorEquivalence J C).inverse.obj F
  let e := diagramHomologyIso F
  have hd := (IsColimit.precomposeHomEquiv e (colimit.cocone S.homology)).symm
    (colimit.isColimit S.homology)
  refine IsColimit.ofIsoColimit hd
    (Cocone.ext (S.mapHomologyIso (colim (J := J) (C := C))).symm ?_)
  intro j
  let τ : (evaluation J C).obj j ⟶ colim :=
    { app := fun D => colimit.ι D j
      naturality := fun D E f => (ι_colimMap f j).symm }
  change ((S.mapHomologyIso ((evaluation J C).obj j)).hom ≫
      colimit.ι S.homology j) ≫ (S.mapHomologyIso (colim (J := J) (C := C))).inv =
    ShortComplex.homologyMap (S.mapNatTrans τ)
  rw [Category.assoc]
  exact (ShortComplex.homologyMap_mapNatTrans S τ).symm

/-- Exact colimits commute with homology of homological complexes. -/
lemma complexHomologyPreservesColimits [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] {ι : Type*} (c : ComplexShape ι) (i : ι) :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor C c i) := by
  let _ := shortHomologyPreservesColimits (J := J) (C := C)
  let _ : PreservesColimitsOfShape J (HomologicalComplex.shortComplexFunctor C c i) :=
    ⟨fun {F} => ⟨fun {s} hs => ⟨ShortComplex.isColimitOfIsColimitπ _
      (isColimitOfPreserves (HomologicalComplex.eval C c (c.prev i)) hs)
      (isColimitOfPreserves (HomologicalComplex.eval C c i) hs)
      (isColimitOfPreserves (HomologicalComplex.eval C c (c.next i)) hs)⟩⟩⟩
  change PreservesColimitsOfShape J
    (HomologicalComplex.shortComplexFunctor C c i ⋙ ShortComplex.homologyFunctor C)
  infer_instance

end Submission.Obl.hs304_doldkan_homology_sequential_colimits
