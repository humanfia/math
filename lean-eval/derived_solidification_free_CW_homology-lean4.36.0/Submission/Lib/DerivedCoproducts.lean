-- Adapted from: here:o007
import Submission.Lib.LocalizationCoproducts
import Submission.Lib.HomotopyCoproducts
import Submission.Lib.DerivedCoproducts.ExactColimits

/-! Coproducts in the unbounded derived category of an abelian category with exact coproducts. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe w v u t wD

namespace Submission.Lib.DerivedCoproducts

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type t} {c : ComplexShape ι} (J : Type w) [HasCoproductsOfShape J C]

omit [Abelian C] in
/-- Coproducts transfer across an essentially surjective functor that preserves them. -/
lemma hasCoproducts_of_essSurj {D : Type*} [Category* D]
    (L : C ⥤ D) [L.EssSurj] [PreservesColimitsOfShape (Discrete J) L] :
    HasCoproductsOfShape J D := by
  constructor
  intro F
  let X : J → C := fun j => L.objPreimage (F.obj ⟨j⟩)
  let e : F ≅ Discrete.functor (fun j => L.obj (X j)) :=
    Discrete.natIso (fun j => (L.objObjPreimageIso (F.obj j)).symm)
  have : HasColimit (Discrete.functor (fun j => L.obj (X j))) :=
    ⟨⟨_, isColimitOfHasCoproductOfPreservesColimit L X⟩⟩
  exact hasColimit_of_iso e

local instance : PreservesColimitsOfShape (Discrete J) (HomotopyCategory.quotient C c) :=
  Submission.Lib.HomotopyCoproducts.homotopyQuotient_preservesCoproducts
local instance : HasCoproductsOfShape J (HomotopyCategory C c) :=
  hasCoproducts_of_essSurj J (HomotopyCategory.quotient C c)

/-- Exact coproducts of complexes induce coproducts of denominators in the homotopy category. -/
lemma homotopy_quasiIso_stable_coproducts [HasExactColimitsOfShape (Discrete J) C] :
    (HomotopyCategory.quasiIso C c).IsStableUnderCoproductsOfShape J := by
  apply MorphismProperty.IsStableUnderCoproductsOfShape.mk
  intro X Y _ _ f hf
  let q := HomotopyCategory.quotient C c
  let X' : J → HomologicalComplex C c := fun j => (X j).as
  let Y' : J → HomologicalComplex C c := fun j => (Y j).as
  let f' : ∀ j, X' j ⟶ Y' j := fun j => (f j).out
  have hf' (j : J) : QuasiIso (f' j) := by
    rw [← HomologicalComplex.mem_quasiIso_iff,
      ← HomotopyCategory.quotient_map_mem_quasiIso_iff]
    simpa only [f', HomotopyCategory.quotient_map_out] using hf j
  have hsum : QuasiIso (Limits.Sigma.map f') :=
    quasiIso_colimMap (Discrete.natTrans (F := Discrete.functor X')
      (G := Discrete.functor Y') (fun j => f' j.as)) (fun j => hf' j.as)
  have hq : HomotopyCategory.quasiIso C c (q.map (Limits.Sigma.map f')) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hsum
  let eX : q.obj (∐ X') ≅ ∐ X := PreservesCoproduct.iso q X'
  let eY : q.obj (∐ Y') ≅ ∐ Y := PreservesCoproduct.iso q Y'
  have hX (j : J) : q.map (Sigma.ι X' j) ≫ eX.hom = Sigma.ι X j := by
    rw [← cancel_mono eX.inv, Category.assoc, eX.hom_inv_id, Category.comp_id]
    change q.map (Sigma.ι X' j) = Sigma.ι X j ≫ sigmaComparison q X'
    exact (ι_comp_sigmaComparison q X' j).symm
  have hY (j : J) : q.map (Sigma.ι Y' j) ≫ eY.hom = Sigma.ι Y j := by
    rw [← cancel_mono eY.inv, Category.assoc, eY.hom_inv_id, Category.comp_id]
    change q.map (Sigma.ι Y' j) = Sigma.ι Y j ≫ sigmaComparison q Y'
    exact (ι_comp_sigmaComparison q Y' j).symm
  apply ((HomotopyCategory.quasiIso C c).arrow_mk_iso_iff
    (Arrow.isoMk eX eY ?_)).1 hq
  apply (Submission.Lib.HomotopyCoproducts.homotopyQuotientCoproductIsColimit X').hom_ext
  rintro ⟨j⟩
  change q.map (Sigma.ι X' j) ≫ eX.hom ≫ Limits.Sigma.map f =
    q.map (Sigma.ι X' j) ≫ q.map (Limits.Sigma.map f') ≫ eY.hom
  rw [← Category.assoc, hX, Limits.Sigma.ι_map, ← q.map_comp_assoc,
    Limits.Sigma.ι_map, q.map_comp, Category.assoc, hY]
  simp only [f', q, HomotopyCategory.quotient_map_out]

variable (C) [HasDerivedCategory.{wD} C]

/-- Localization from the homotopy category preserves exact coproducts. -/
lemma Qh_preservesCoproducts [HasExactColimitsOfShape (Discrete J) C] :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.Qh (C := C)) := by
  have := homotopy_quasiIso_stable_coproducts (C := C) (c := ComplexShape.up ℤ) J
  apply Submission.Lib.LocalizationCoproducts.localization_preservesCoproducts
    DerivedCategory.Qh (HomotopyCategory.quasiIso C _)
  intro X Y s hs
  exact Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso C _) _
    (MorphismProperty.colimMap (Discrete.natTrans (F := Discrete.functor X)
      (G := Discrete.functor Y) (fun j => s j.as)) (fun j => hs j.as))

/-- The unbounded derived category has coproducts of any shape for which coproducts are exact. -/
lemma derivedCategory_hasCoproducts [HasExactColimitsOfShape (Discrete J) C] :
    HasCoproductsOfShape J (DerivedCategory C) := by
  have := Qh_preservesCoproducts (C := C) (J := J)
  have := Localization.essSurj DerivedCategory.Qh (HomotopyCategory.quasiIso C _)
  exact hasCoproducts_of_essSurj J DerivedCategory.Qh

/-- Localization from complexes preserves exact coproducts. -/
lemma Q_preservesCoproducts [HasExactColimitsOfShape (Discrete J) C] :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := C)) := by
  have := Qh_preservesCoproducts (C := C) (J := J)
  exact preservesColimitsOfShape_of_natIso (DerivedCategory.quotientCompQhIso C)

end Submission.Lib.DerivedCoproducts
