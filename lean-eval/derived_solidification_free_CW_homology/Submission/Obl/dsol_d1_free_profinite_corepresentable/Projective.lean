import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_d2_left_adjoint_is_left_derived

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory Limits Functor Opposite

namespace Submission.Obl.dsol_d1_free_profinite_corepresentable

section HomotopyAdjunction

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  (adj : F ⊣ G) {ι : Type*} (c : ComplexShape ι)

def homotopyAdjunction : F.mapHomotopyCategory c ⊣ G.mapHomotopyCategory c where
  unit := {
    app K := (HomotopyCategory.quotient C c).map
      ((dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj c).unit.app K.as)
    naturality {K L} f := by
      obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
      obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
      obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C c).map_surjective f
      simpa only [Functor.comp_map, Functor.id_map, Functor.mapHomotopyCategory_map,
        HomotopyCategory.quotient_obj_as, Functor.map_comp] using congrArg
        ((HomotopyCategory.quotient C c).map)
        ((dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj c).unit.naturality f) }
  counit := {
    app K := (HomotopyCategory.quotient D c).map
      ((dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj c).counit.app K.as)
    naturality {K L} f := by
      obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
      obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
      obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient D c).map_surjective f
      simpa only [Functor.comp_map, Functor.id_map, Functor.mapHomotopyCategory_map,
        HomotopyCategory.quotient_obj_as, Functor.map_comp] using congrArg
        ((HomotopyCategory.quotient D c).map)
        ((dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj c).counit.naturality f) }
  left_triangle_components K := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    simpa only [Functor.mapHomotopyCategory_map, Functor.mapHomotopyCategory_obj,
      HomotopyCategory.quotient_obj_as,
      Functor.map_comp] using (congrArg
      ((HomotopyCategory.quotient D c).map)
      ((dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj c).left_triangle_components K)).trans
        ((HomotopyCategory.quotient D c).map_id _)
  right_triangle_components K := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    simpa only [Functor.mapHomotopyCategory_map, Functor.mapHomotopyCategory_obj,
      HomotopyCategory.quotient_obj_as,
      Functor.map_comp] using (congrArg
      ((HomotopyCategory.quotient C c).map)
      ((dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj c).right_triangle_components K)).trans
        ((HomotopyCategory.quotient C c).map_id _)

end HomotopyAdjunction

section LocalizedAdjunction

universe v
variable {A B A' B' : Type*} [Category* A] [Category* B]
  [Category.{v} A'] [Category.{v} B']
  {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
  (Q₁ : A ⥤ A') (Q₂ : B ⥤ B') [Q₂.EssSurj]
  (G' : B' ⥤ A') (β : Q₂ ⋙ G' ≅ G ⋙ Q₁) (X : A)
  (h₁ : ∀ Y, Function.Bijective (Q₁.map : (X ⟶ G.obj Y) → _))
  (h₂ : ∀ Y, Function.Bijective (Q₂.map : (F.obj X ⟶ Y) → _))

include h₁ h₂ in
/-- A partial adjunction at an object descends when both relevant Hom sets are unchanged
by localization. No boundedness assumption is made on the target. -/
def localizedCorepresentableBy :
    (G' ⋙ coyoneda.obj (op (Q₁.obj X))).CorepresentableBy (Q₂.obj (F.obj X)) := by
  let u := Q₁.map (adj.unit.app X) ≫ β.inv.app (F.obj X)
  let α : coyoneda.obj (op (Q₂.obj (F.obj X))) ⟶
      G' ⋙ coyoneda.obj (op (Q₁.obj X)) := {
    app Y := ↾(fun f => u ≫ G'.map f)
    naturality {Y Z} f := by ext g; simp [Functor.map_comp, Category.assoc] }
  have hα (Y : B) : Function.Bijective (α.app (Q₂.obj Y)) := by
    rw [← Function.Bijective.of_comp_iff _ (h₂ Y)]
    let e := (adj.homEquiv X Y).trans ((Equiv.ofBijective _ (h₁ Y)).trans
      (Iso.homCongr (Iso.refl (Q₁.obj X)) (β.symm.app Y)))
    change Function.Bijective (fun f : F.obj X ⟶ Y => u ≫ G'.map (Q₂.map f))
    suffices he : (fun f : F.obj X ⟶ Y => u ≫ G'.map (Q₂.map f)) = e by
      rw [he]
      exact e.bijective
    funext f
    dsimp [u, e, Iso.homCongr]
    rw [adj.homEquiv_unit, Q₁.map_comp, Category.assoc]
    simpa only [Category.id_comp, Category.assoc, Functor.comp_map, Functor.id_obj,
      Functor.comp_obj] using
      congrArg (Q₁.map (adj.unit.app X) ≫ ·) (β.inv.naturality f).symm
  haveI (Y : B') : IsIso (α.app Y) := by
    let Z := Q₂.objPreimage Y
    let e := Q₂.objObjPreimageIso Y
    haveI : IsIso (α.app (Q₂.obj Z)) := (isIso_iff_bijective _).mpr (hα Z)
    have heq : α.app Y =
        (coyoneda.obj (op (Q₂.obj (F.obj X)))).map e.inv ≫
          α.app (Q₂.obj Z) ≫ (G' ⋙ coyoneda.obj (op (Q₁.obj X))).map e.hom := by
      rw [← α.naturality, ← Category.assoc, ← Functor.map_comp]
      simp
    rw [heq]
    infer_instance
  haveI : IsIso α := NatIso.isIso_of_isIso_app α
  exact {
    homEquiv := ((asIso α).app _).toEquiv
    homEquiv_comp g f := α.naturality_apply g f }

end LocalizedAdjunction

section Projective

universe w
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (adj : F ⊣ G) (P : C) [Projective P] [Projective (F.obj P)]

def projectiveCorepresentableBy :
    (G.mapDerivedCategory ⋙ coyoneda.obj (op ((DerivedCategory.singleFunctor C 0).obj P))).CorepresentableBy
      ((DerivedCategory.singleFunctor D 0).obj (F.obj P)) := by
  let K := (CochainComplex.singleFunctor C 0).obj P
  haveI : K.IsKProjective := CochainComplex.isKProjective_of_projective K 0
  haveI : ((CochainComplex.singleFunctor D 0).obj (F.obj P)).IsKProjective :=
    CochainComplex.isKProjective_of_projective _ 0
  let eK : (F.mapHomologicalComplex (.up ℤ)).obj K ≅
      (CochainComplex.singleFunctor D 0).obj (F.obj P) :=
    (F.mapCochainComplexSingleFunctor 0).app P
  haveI : CochainComplex.IsKProjective ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
    CochainComplex.isKProjective_of_iso eK.symm
  let h := localizedCorepresentableBy (homotopyAdjunction adj (.up ℤ))
    DerivedCategory.Qh DerivedCategory.Qh G.mapDerivedCategory
    G.mapDerivedCategoryFactorsh ((HomotopyCategory.quotient C (.up ℤ)).obj K)
    (fun Y => CochainComplex.IsKProjective.Qh_map_bijective K _)
    (fun Y => CochainComplex.IsKProjective.Qh_map_bijective
      ((F.mapHomologicalComplex (.up ℤ)).obj K) Y)
  let e₁ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj K) ≅
      (DerivedCategory.singleFunctor C 0).obj P :=
    (DerivedCategory.quotientCompQhIso C).app K
  let e₂ : DerivedCategory.Qh.obj ((F.mapHomotopyCategory (.up ℤ)).obj
      ((HomotopyCategory.quotient C (.up ℤ)).obj K)) ≅
        (DerivedCategory.singleFunctor D 0).obj (F.obj P) :=
    (DerivedCategory.quotientCompQhIso D).app _ ≪≫ DerivedCategory.Q.mapIso eK
  exact (h.ofIso (isoWhiskerLeft G.mapDerivedCategory (coyoneda.mapIso e₁.op))).ofIsoObj e₂.symm

end Projective

end Submission.Obl.dsol_d1_free_profinite_corepresentable
