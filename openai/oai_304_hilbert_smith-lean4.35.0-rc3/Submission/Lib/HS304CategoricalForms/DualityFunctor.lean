-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.FormGroup
import Submission.Lib.HS304CategoricalForms.ProjectorSum

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Transport of categorical symmetric forms through functors preserving duality. -/

namespace Submission.Lib.HS304CategoricalForms

open CategoryTheory Opposite

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {B : Type u₂} [Category.{v₂} B]

/-- The comparison for a functor preserving duality, including biduality compatibility. -/
structure DualityFunctor (D : Duality C) (E : Duality B) where
  functor : C ⥤ B
  comparison : D.functor ⋙ functor ≅ functor.op ⋙ E.functor
  coherent : ∀ X : C,
    functor.map (D.eta X).hom ≫ (comparison.app (op (D.obj X))).hom =
      (E.eta (functor.obj X)).hom ≫ E.map (comparison.app (op X)).hom

namespace DualityFunctor

variable {D : Duality C} {E : Duality B} (F : DualityFunctor D E)

abbrev compare (X : C) : F.functor.obj (D.obj X) ≅ E.obj (F.functor.obj X) :=
  F.comparison.app (op X)

theorem naturality {X Y : C} (f : X ⟶ Y) :
    F.functor.map (D.map f) ≫ (F.compare X).hom =
      (F.compare Y).hom ≫ E.map (F.functor.map f) :=
  F.comparison.hom.naturality f.op

theorem coherence (X : C) :
    F.functor.map (D.eta X).hom ≫ (F.compare (D.obj X)).hom =
      (E.eta (F.functor.obj X)).hom ≫ E.map (F.compare X).hom := F.coherent X

/-- Push a nonsingular symmetric form through the duality comparison. -/
def mapForm (A : D.Form) : E.Form where
  obj := F.functor.obj A.obj
  pairing := F.functor.mapIso A.pairing ≪≫ F.compare A.obj
  symmetric := by
    change F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom =
      (E.eta (F.functor.obj A.obj)).hom ≫
        E.map (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom)
    calc
      _ = F.functor.map ((D.eta A.obj).hom ≫ D.map A.pairing.hom) ≫
          (F.compare A.obj).hom :=
        congrArg (fun z => F.functor.map z ≫ (F.compare A.obj).hom) A.symmetric
      _ = F.functor.map (D.eta A.obj).hom ≫ F.functor.map (D.map A.pairing.hom) ≫
          (F.compare A.obj).hom := by rw [F.functor.map_comp, Category.assoc]
      _ = F.functor.map (D.eta A.obj).hom ≫ (F.compare (D.obj A.obj)).hom ≫
          E.map (F.functor.map A.pairing.hom) := by rw [F.naturality A.pairing.hom]
      _ = (E.eta (F.functor.obj A.obj)).hom ≫ E.map (F.compare A.obj).hom ≫
          E.map (F.functor.map A.pairing.hom) := by
        simpa only [Category.assoc] using
          congrArg (fun z => z ≫ E.map (F.functor.map A.pairing.hom)) (F.coherence A.obj)
      _ = _ := by rw [E.map_comp]

/-- Isometries remain isometries under a duality-preserving functor. -/
def mapIsometry {A A' : D.Form} (f : A.Isometry A') : (F.mapForm A).Isometry (F.mapForm A') where
  iso := F.functor.mapIso f.iso
  preserves := by
    change F.functor.map f.iso.hom ≫
        (F.functor.map A'.pairing.hom ≫ (F.compare A'.obj).hom) ≫
          E.map (F.functor.map f.iso.hom) =
      F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom
    calc
      _ = F.functor.map f.iso.hom ≫ F.functor.map A'.pairing.hom ≫
          F.functor.map (D.map f.iso.hom) ≫ (F.compare A.obj).hom := by
        rw [Category.assoc, ← F.naturality f.iso.hom]
      _ = F.functor.map (f.iso.hom ≫ A'.pairing.hom ≫ D.map f.iso.hom) ≫
          (F.compare A.obj).hom := by simp only [F.functor.map_comp, Category.assoc]
      _ = _ := by rw [f.preserves]

/-- A compatible natural isomorphism of duality functors is an isometry on each form. -/
def isometryOfNatIso (G : DualityFunctor D E) (η : F.functor ≅ G.functor)
    (hη : ∀ X : C, (η.app (D.obj X)).hom ≫ (G.compare X).hom ≫
      E.map (η.app X).hom = (F.compare X).hom) (A : D.Form) :
    (F.mapForm A).Isometry (G.mapForm A) where
  iso := η.app A.obj
  preserves := by
    change (η.app A.obj).hom ≫
        (G.functor.map A.pairing.hom ≫ (G.compare A.obj).hom) ≫ E.map (η.app A.obj).hom =
      F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom
    calc
      _ = (F.functor.map A.pairing.hom ≫ (η.app (D.obj A.obj)).hom) ≫
          (G.compare A.obj).hom ≫ E.map (η.app A.obj).hom := by
        simpa only [Category.assoc, Iso.app_hom] using
          congrArg (fun z => z ≫ (G.compare A.obj).hom ≫ E.map (η.app A.obj).hom)
            (η.hom.naturality A.pairing.hom).symm
      _ = _ := by rw [Category.assoc, hη]

def identity (D : Duality C) : DualityFunctor D D where
  functor := 𝟭 C
  comparison := NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y f; simp)
  coherent := by intro X; simp

def identityFormIsometry (D : Duality C) (A : D.Form) :
    ((identity D).mapForm A).Isometry A where
  iso := Iso.refl _
  preserves := by simp [identity, mapForm]

section Composition

universe v₃ u₃
variable {C₃ : Type u₃} [Category.{v₃} C₃] {H : Duality C₃}

theorem composition_naturality (G : DualityFunctor E H) {X Y : C} (f : X ⟶ Y) :
    G.functor.map (F.functor.map (D.map f)) ≫
        (G.functor.map (F.compare X).hom ≫ (G.compare (F.functor.obj X)).hom) =
      (G.functor.map (F.compare Y).hom ≫ (G.compare (F.functor.obj Y)).hom) ≫
        H.map (G.functor.map (F.functor.map f)) := by
  calc
    _ = G.functor.map (F.functor.map (D.map f) ≫ (F.compare X).hom) ≫
        (G.compare (F.functor.obj X)).hom := by rw [G.functor.map_comp, Category.assoc]
    _ = G.functor.map ((F.compare Y).hom ≫ E.map (F.functor.map f)) ≫
        (G.compare (F.functor.obj X)).hom := by rw [F.naturality f]
    _ = _ := by rw [G.functor.map_comp, Category.assoc, G.naturality]; simp only [Category.assoc]

/-- Composition uses the composite of the two duality comparisons. -/
def comp (G : DualityFunctor E H) : DualityFunctor D H where
  functor := F.functor ⋙ G.functor
  comparison := NatIso.ofComponents
    (fun X => G.functor.mapIso (F.compare X.unop) ≪≫ G.compare (F.functor.obj X.unop)) (by
      intro X Y f
      exact F.composition_naturality G f.unop)
  coherent := by
    intro X
    change G.functor.map (F.functor.map (D.eta X).hom) ≫
        (G.functor.map (F.compare (D.obj X)).hom ≫ (G.compare (F.functor.obj (D.obj X))).hom) =
      (H.eta (G.functor.obj (F.functor.obj X))).hom ≫
        H.map (G.functor.map (F.compare X).hom ≫ (G.compare (F.functor.obj X)).hom)
    calc
      _ = G.functor.map (F.functor.map (D.eta X).hom ≫ (F.compare (D.obj X)).hom) ≫
          (G.compare (F.functor.obj (D.obj X))).hom := by
        rw [G.functor.map_comp, Category.assoc]
      _ = G.functor.map ((E.eta (F.functor.obj X)).hom ≫ E.map (F.compare X).hom) ≫
          (G.compare (F.functor.obj (D.obj X))).hom := by rw [F.coherence X]
      _ = G.functor.map (E.eta (F.functor.obj X)).hom ≫
          (G.compare (E.obj (F.functor.obj X))).hom ≫ H.map (G.functor.map (F.compare X).hom) := by
        rw [G.functor.map_comp, Category.assoc, G.naturality (F.compare X).hom]
      _ = (H.eta (G.functor.obj (F.functor.obj X))).hom ≫
          H.map (G.compare (F.functor.obj X)).hom ≫ H.map (G.functor.map (F.compare X).hom) := by
        simpa only [Category.assoc] using congrArg
          (fun z => z ≫ H.map (G.functor.map (F.compare X).hom)) (G.coherence (F.functor.obj X))
      _ = _ := by rw [H.map_comp]

def compositionFormIsometry (G : DualityFunctor E H) (A : D.Form) :
    ((F.comp G).mapForm A).Isometry (G.mapForm (F.mapForm A)) where
  iso := Iso.refl _
  preserves := by simp [mapForm, comp]

end Composition

theorem map_idempotent {X : C} (e : X ⟶ X) (he : e ≫ e = e) :
    F.functor.map e ≫ F.functor.map e = F.functor.map e := by
  rw [← F.functor.map_comp, he]

theorem map_selfAdjoint (A : D.Form) (e : A.obj ⟶ A.obj) (he : A.SelfAdjoint e) :
    (F.mapForm A).SelfAdjoint (F.functor.map e) := by
  change e ≫ A.pairing.hom = A.pairing.hom ≫ D.map e at he
  change F.functor.map e ≫ (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) =
    (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) ≫ E.map (F.functor.map e)
  calc
    _ = F.functor.map (e ≫ A.pairing.hom) ≫ (F.compare A.obj).hom := by
      rw [F.functor.map_comp, Category.assoc]
    _ = F.functor.map (A.pairing.hom ≫ D.map e) ≫ (F.compare A.obj).hom := by rw [he]
    _ = _ := by rw [F.functor.map_comp, Category.assoc, F.naturality e, Category.assoc]

section Additive

variable [Preadditive C] [Preadditive B]
  [D.functor.Additive] [E.functor.Additive] [F.functor.Additive]

/-- Signed projector forms are natural under additive functors preserving duality. -/
def mapProjectorIsometry (A : D.Form) (e : A.obj ⟶ A.obj)
    (he : e ≫ e = e) (hs : A.SelfAdjoint e) :
    (F.mapForm (A.projectorForm e he hs)).Isometry
      ((F.mapForm A).projectorForm (F.functor.map e) (F.map_idempotent e he)
        (F.map_selfAdjoint A e hs)) where
  iso := Iso.refl _
  preserves := by
    simp [mapForm, Duality.Form.projectorForm, Duality.Form.twist,
      Duality.Form.reflectionIso, Duality.Form.reflection,
      F.functor.map_sub, F.functor.map_add]

def mapNegativeIsometry (A : D.Form) : (F.mapForm A.neg).Isometry (F.mapForm A).neg where
  iso := Iso.refl _
  preserves := by
    simp [mapForm, Duality.Form.neg, F.functor.map_neg, Preadditive.neg_comp]

section Biproducts

open Limits

variable [HasBinaryBiproducts C] [HasBinaryBiproducts B]

local instance : PreservesBinaryBiproducts F.functor :=
  preservesBinaryBiproducts_of_preservesBiproducts F.functor

/-- Additive functors preserve orthogonal sums through their biproduct comparison. -/
noncomputable def mapOrthogonalIsometry (A A' : D.Form) :
    (F.mapForm (A.orthogonalSum A')).Isometry ((F.mapForm A).orthogonalSum (F.mapForm A')) where
  iso := F.functor.mapBiprod A.obj A'.obj
  preserves := by
    change (F.functor.mapBiprod A.obj A'.obj).hom ≫
        E.binaryPairing (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom)
          (F.functor.map A'.pairing.hom ≫ (F.compare A'.obj).hom) ≫
          E.map (F.functor.mapBiprod A.obj A'.obj).hom =
      F.functor.map (D.binaryPairing A.pairing.hom A'.pairing.hom) ≫
        (F.compare (A.obj ⊞ A'.obj)).hom
    rw [E.binaryPairing_eval]
    simp only [Functor.mapBiprod_hom, biprod.lift_fst, biprod.lift_snd,
      Duality.binaryPairing, F.functor.map_add, F.functor.map_comp, Preadditive.add_comp,
      Category.assoc, F.naturality (biprod.fst : A.obj ⊞ A'.obj ⟶ A.obj),
      F.naturality (biprod.snd : A.obj ⊞ A'.obj ⟶ A'.obj)]

/-- The induced homomorphism on the concrete group of forms. -/
noncomputable def mapFormGroup : FormGroup D →+ FormGroup E :=
  liftFormGroup D (fun A => formClass E (F.mapForm A))
    (fun f => formClass_isometry E (F.mapIsometry f))
    (fun A A' => (formClass_isometry E (F.mapOrthogonalIsometry A A')).trans
      (formClass_orthogonal E (F.mapForm A) (F.mapForm A')))
    (fun A => (formClass_isometry E (F.mapNegativeIsometry A)).trans
      (formClass_negative E (F.mapForm A)))

@[simp] theorem mapFormGroup_formClass (A : D.Form) :
    F.mapFormGroup (formClass D A) = formClass E (F.mapForm A) := by
  exact FreeAbelianGroup.lift_apply_of (fun A => formClass E (F.mapForm A)) A

/-- Integral projector classes are natural under duality-preserving additive functors. -/
theorem mapFormGroup_projectorClass (A : D.Form) (e : A.obj ⟶ A.obj)
    (he : e ≫ e = e) (hs : A.SelfAdjoint e) :
    F.mapFormGroup (projectorClass D A e he hs) =
      projectorClass E (F.mapForm A) (F.functor.map e) (F.map_idempotent e he)
        (F.map_selfAdjoint A e hs) := by
  simp only [projectorClass, map_add, F.mapFormGroup_formClass]
  rw [formClass_isometry E (F.mapProjectorIsometry A e he hs)]

theorem mapFormGroup_eq_of_natIso (G : DualityFunctor D E) [G.functor.Additive]
    (η : F.functor ≅ G.functor)
    (hη : ∀ X : C, (η.app (D.obj X)).hom ≫ (G.compare X).hom ≫
      E.map (η.app X).hom = (F.compare X).hom) :
    F.mapFormGroup = G.mapFormGroup := by
  apply formGroup_hom_ext D
  intro A
  simp only [mapFormGroup_formClass]
  exact formClass_isometry E (F.isometryOfNatIso G η hη A)

section GroupComposition

variable {C₃ : Type*} [Category* C₃] [Preadditive C₃] [HasBinaryBiproducts C₃]
  {H : Duality C₃} [H.functor.Additive] (G : DualityFunctor E H) [G.functor.Additive]

local instance : (F.comp G).functor.Additive :=
  inferInstanceAs (F.functor ⋙ G.functor).Additive

theorem mapFormGroup_composition :
    (F.comp G).mapFormGroup = G.mapFormGroup.comp F.mapFormGroup := by
  apply formGroup_hom_ext D
  intro A
  simp only [mapFormGroup_formClass, AddMonoidHom.comp_apply]
  exact formClass_isometry H (F.compositionFormIsometry G A)

end GroupComposition

end Biproducts

end Additive

section GroupIdentity

variable [Preadditive C] [D.functor.Additive] [Limits.HasBinaryBiproducts C]

local instance : (identity D).functor.Additive := inferInstanceAs (Functor.Additive (𝟭 C))

theorem mapFormGroup_identity :
    (identity D).mapFormGroup = AddMonoidHom.id (FormGroup D) := by
  apply formGroup_hom_ext D
  intro A
  simp only [mapFormGroup_formClass, AddMonoidHom.id_apply]
  exact formClass_isometry D (identityFormIsometry D A)

end GroupIdentity

end DualityFunctor
end Submission.Lib.HS304CategoricalForms
