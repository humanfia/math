-- Continued from this LOT tree, o166/x1296, revision f22088e6f6e90a4b1c6e85c8d00b480922632269
-- Source: Submission/Obl/hs304_concrete_character_measures/ShortComplexCoproducts.lean; earlier source credits retained.
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.Algebra.Category.Grp.AB

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Submission.Obl.hs304_concrete_character_measures
open CategoryTheory CategoryTheory.Limits
noncomputable section
variable {C : Type*} [Category* C] [Abelian C] {ι : Type}
  [HasColimitsOfShape (Discrete ι) C] [HasExactColimitsOfShape (Discrete ι) C]

/-- Homology preserves an algebraic coproduct in any abelian category
where that coproduct is exact. -/
theorem shortComplex_homology_preservesCoproduct (F : Discrete ι ⥤ ShortComplex C) :
    PreservesColimit F (ShortComplex.homologyFunctor C) := by
  let S := (ShortComplex.functorEquivalence (Discrete ι) C).inverse.obj F
  let H := ShortComplex.homologyFunctor C
  let e : S.homology ≅ F ⋙ H :=
    Discrete.natIso (fun j => (S.mapHomologyIso ((evaluation (Discrete ι) C).obj j)).symm)
  let p : H.obj (ShortComplex.colimitCocone F).pt ≅ colimit (F ⋙ H) :=
    S.mapHomologyIso colim ≪≫ colim.mapIso e
  apply preservesColimit_of_preserves_colimit_cocone (ShortComplex.isColimitColimitCocone F)
  apply IsColimit.ofIsoColimit (colimit.isColimit (F ⋙ H))
  refine Cocone.ext p.symm ?_
  intro j
  apply (cancel_mono p.hom).mp
  simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let τ : (evaluation (Discrete ι) C).obj j ⟶ colim :=
    { app := fun A => colimit.ι A j
      naturality := fun A B f => (ι_colimMap f j).symm }
  have hm := S.homologyMap_mapNatTrans τ
  change colimit.ι (F ⋙ H) j =
    ShortComplex.homologyMap ((ShortComplex.colimitCocone F).ι.app j) ≫ p.hom
  have hz := congrArg (fun z => z ≫ (S.mapHomologyIso colim).hom ≫ colim.map e.hom) hm
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at hz
  dsimp only [τ] at hz
  rw [colimit.ι_map] at hz
  have he : (S.mapHomologyIso ((evaluation (Discrete ι) C).obj j)).hom ≫ e.hom.app j = 𝟙 _ := by
    exact (S.mapHomologyIso ((evaluation (Discrete ι) C).obj j)).hom_inv_id
  have hq := congrArg (fun z => z ≫ colimit.ι (F ⋙ H) j) he
  simp only [Category.assoc, Category.id_comp] at hq
  have hz' := hz.trans hq
  convert hz'.symm using 1 <;> rfl

end
end Submission.Obl.hs304_concrete_character_measures
