-- Adapted from: here:o004
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Symmetric forms in an additive category with duality

This is the categorical form of the projector construction in Section 6.
It does not require an idempotent to split in the ambient category.
-/

namespace Submission.Lib.HS304CategoricalForms

open CategoryTheory Opposite

universe v u

variable (C : Type u) [Category.{v} C]

/-- A contravariant involution, including the biduality coherence. -/
structure Duality where
  functor : Cᵒᵖ ⥤ C
  bidual : 𝟭 C ≅ functor.rightOp ⋙ functor
  coherence : ∀ X : C,
    (bidual.app (functor.obj (op X))).hom ≫
      functor.map (bidual.app X).hom.op = 𝟙 _

variable {C}

namespace Duality

variable (D : Duality C)

abbrev obj (X : C) : C := D.functor.obj (op X)

abbrev eta (X : C) : X ≅ D.obj (D.obj X) := D.bidual.app X

abbrev map {X Y : C} (f : X ⟶ Y) : D.obj Y ⟶ D.obj X := D.functor.map f.op

@[simp] theorem map_id (X : C) : D.map (𝟙 X) = 𝟙 (D.obj X) := by
  simp [map]

@[reassoc (attr := simp)] theorem map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.map (f ≫ g) = D.map g ≫ D.map f := by
  simp [map]

theorem bidual_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (D.eta Y).hom = (D.eta X).hom ≫ D.map (D.map f) := by
  exact D.bidual.hom.naturality f

theorem map_injective {X Y : C} {f g : X ⟶ Y} (h : D.map f = D.map g) : f = g := by
  apply (cancel_mono (D.eta Y).hom).1
  calc
    _ = (D.eta X).hom ≫ D.map (D.map f) := D.bidual_naturality f
    _ = (D.eta X).hom ≫ D.map (D.map g) := by rw [h]
    _ = _ := (D.bidual_naturality g).symm

/-- A nonsingular symmetric form for the chosen duality. -/
structure Form where
  obj : C
  pairing : obj ≅ D.obj obj
  symmetric : pairing.hom = (D.eta obj).hom ≫ D.map pairing.hom

namespace Form

variable {D} (A B E : D.Form)

/-- An isometry is an isomorphism carrying one pairing to the other. -/
structure Isometry where
  iso : A.obj ≅ B.obj
  preserves : iso.hom ≫ B.pairing.hom ≫ D.map iso.hom = A.pairing.hom

def Isometry.refl : A.Isometry A where
  iso := Iso.refl _
  preserves := by simp

def Isometry.trans (f : A.Isometry B) (g : B.Isometry E) : A.Isometry E where
  iso := f.iso ≪≫ g.iso
  preserves := by
    simp only [Iso.trans_hom, D.map_comp, Category.assoc]
    calc
      _ = f.iso.hom ≫ (g.iso.hom ≫ E.pairing.hom ≫ D.map g.iso.hom) ≫
          D.map f.iso.hom := by simp only [Category.assoc]
      _ = _ := by rw [g.preserves, f.preserves]

def Isometry.symm (f : A.Isometry B) : B.Isometry A where
  iso := f.iso.symm
  preserves := by
    rw [← f.preserves]
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      ← D.map_comp, Iso.inv_hom_id, D.map_id, Category.comp_id]

/-- The adjoint is defined without choosing a basis or splitting a projector. -/
def adjoint (f : A.obj ⟶ A.obj) : A.obj ⟶ A.obj :=
  A.pairing.hom ≫ D.map f ≫ A.pairing.inv

@[simp] theorem adjoint_id : A.adjoint (𝟙 A.obj) = 𝟙 A.obj := by
  simp [adjoint]

theorem adjoint_comp (f g : A.obj ⟶ A.obj) :
    A.adjoint (f ≫ g) = A.adjoint g ≫ A.adjoint f := by
  simp [adjoint, Category.assoc]

theorem pairing_adjoint (f : A.obj ⟶ A.obj) :
    A.adjoint f ≫ A.pairing.hom = A.pairing.hom ≫ D.map f := by
  simp [adjoint, Category.assoc]

theorem adjoint_adjoint (f : A.obj ⟶ A.obj) : A.adjoint (A.adjoint f) = f := by
  have hl : A.pairing.hom ≫ D.map A.pairing.inv = (D.eta A.obj).hom := by
    calc
      _ = (D.eta A.obj).hom ≫ D.map A.pairing.hom ≫
          D.map A.pairing.inv := by
        simpa only [Category.assoc] using
          congrArg (fun z => z ≫ D.map A.pairing.inv) A.symmetric
      _ = _ := by simp only [← D.map_comp, A.pairing.inv_hom_id, D.map_id]; simp
  have hr : D.map A.pairing.hom ≫ A.pairing.inv = (D.eta A.obj).inv := by
    apply (cancel_epi (D.eta A.obj).hom).1
    rw [← Category.assoc, ← A.symmetric, A.pairing.hom_inv_id, Iso.hom_inv_id]
  calc
    A.adjoint (A.adjoint f) = (A.pairing.hom ≫ D.map A.pairing.inv) ≫
        D.map (D.map f) ≫ (D.map A.pairing.hom ≫ A.pairing.inv) := by
      simp only [adjoint, D.map_comp, Category.assoc]
    _ = (D.eta A.obj).hom ≫ D.map (D.map f) ≫ (D.eta A.obj).inv := by
      rw [hl, hr]
    _ = f := by
      rw [← Category.assoc, ← D.bidual_naturality f, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]

/-- Self-adjointness expressed directly as an identity of pairing morphisms. -/
def SelfAdjoint (f : A.obj ⟶ A.obj) : Prop :=
  f ≫ A.pairing.hom = A.pairing.hom ≫ D.map f

theorem selfAdjoint_iff (f : A.obj ⟶ A.obj) :
    A.SelfAdjoint f ↔ A.adjoint f = f := by
  constructor
  · intro h
    change f ≫ A.pairing.hom = A.pairing.hom ≫ D.map f at h
    rw [adjoint, ← Category.assoc, ← h, Category.assoc,
      A.pairing.hom_inv_id, Category.comp_id]
  · intro h
    change f ≫ A.pairing.hom = A.pairing.hom ≫ D.map f
    simpa only [h] using A.pairing_adjoint f

/-- Twisting a symmetric form by a self-adjoint automorphism is again symmetric. -/
def twist (f : A.obj ≅ A.obj) (hf : A.SelfAdjoint f.hom) : D.Form where
  obj := A.obj
  pairing := f ≪≫ A.pairing
  symmetric := by
    change f.hom ≫ A.pairing.hom =
      (D.eta A.obj).hom ≫ D.map (f.hom ≫ A.pairing.hom)
    rw [D.map_comp, ← Category.assoc, ← A.symmetric]
    exact hf

section Additive

variable [Preadditive C] [D.functor.Additive]

@[simp] theorem map_zero {X Y : C} : D.map (0 : X ⟶ Y) = 0 := by
  exact D.functor.map_zero _ _

@[simp] theorem map_add {X Y : C} (f g : X ⟶ Y) :
    D.map (f + g) = D.map f + D.map g := by
  exact D.functor.map_add

@[simp] theorem map_sub {X Y : C} (f g : X ⟶ Y) :
    D.map (f - g) = D.map f - D.map g := by
  exact D.functor.map_sub

@[simp] theorem map_neg {X Y : C} (f : X ⟶ Y) :
    D.map (-f) = -D.map f := by
  exact D.functor.map_neg

/-- Reverse the sign of a nonsingular symmetric form. -/
def neg : D.Form where
  obj := A.obj
  pairing :=
    { hom := -A.pairing.hom
      inv := -A.pairing.inv
      hom_inv_id := by simp
      inv_hom_id := by simp }
  symmetric := by
    change -A.pairing.hom = (D.eta A.obj).hom ≫ D.map (-A.pairing.hom)
    rw [map_neg, Preadditive.comp_neg, ← A.symmetric]

/-- The involution associated with a projector. -/
def reflection (e : A.obj ⟶ A.obj) : A.obj ⟶ A.obj := e + e - 𝟙 _

omit [D.functor.Additive] in
theorem reflection_squared (e : A.obj ⟶ A.obj) (he : e ≫ e = e) :
    A.reflection e ≫ A.reflection e = 𝟙 _ := by
  simp only [reflection, Preadditive.sub_comp, Preadditive.add_comp,
    Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id, Category.id_comp, he]
  abel

def reflectionIso (e : A.obj ⟶ A.obj) (he : e ≫ e = e) : A.obj ≅ A.obj where
  hom := A.reflection e
  inv := A.reflection e
  hom_inv_id := A.reflection_squared e he
  inv_hom_id := A.reflection_squared e he

theorem reflection_selfAdjoint (e : A.obj ⟶ A.obj) (he : A.SelfAdjoint e) :
    A.SelfAdjoint (A.reflection e) := by
  change e ≫ A.pairing.hom = A.pairing.hom ≫ D.map e at he
  change (e + e - 𝟙 _) ≫ A.pairing.hom =
    A.pairing.hom ≫ D.map (e + e - 𝟙 _)
  simp only [map_sub, map_add, D.map_id, Preadditive.sub_comp, Preadditive.add_comp,
    Preadditive.comp_sub, Preadditive.comp_add, Category.id_comp, Category.comp_id, he]

/-- The form whose class occurs in the definition of a character class. -/
def projectorForm (e : A.obj ⟶ A.obj) (he : e ≫ e = e) (hs : A.SelfAdjoint e) :
    D.Form := A.twist (A.reflectionIso e he) (A.reflection_selfAdjoint e hs)

omit [D.functor.Additive] in
theorem complement_idempotent (e : A.obj ⟶ A.obj) (he : e ≫ e = e) :
    (𝟙 A.obj - e) ≫ (𝟙 A.obj - e) = 𝟙 A.obj - e := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, he]
  abel

theorem complement_selfAdjoint (e : A.obj ⟶ A.obj) (he : A.SelfAdjoint e) :
    A.SelfAdjoint (𝟙 A.obj - e) := by
  change e ≫ A.pairing.hom = A.pairing.hom ≫ D.map e at he
  change (𝟙 A.obj - e) ≫ A.pairing.hom =
    A.pairing.hom ≫ D.map (𝟙 A.obj - e)
  simp only [map_sub, D.map_id, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, he]

/-- Complementary projectors give opposite forms even before any idempotent is split. -/
def projector_complement_isometry (e : A.obj ⟶ A.obj) (he : e ≫ e = e)
    (hs : A.SelfAdjoint e) :
    (A.projectorForm (𝟙 A.obj - e) (A.complement_idempotent e he)
      (A.complement_selfAdjoint e hs)).Isometry (A.projectorForm e he hs).neg where
  iso := Iso.refl _
  preserves := by
    simp only [projectorForm, twist, reflectionIso, reflection, neg,
      Iso.refl_hom, Iso.trans_hom, D.map_id, Category.id_comp, Category.comp_id,
      Preadditive.sub_comp, Preadditive.add_comp,
      Category.id_comp]
    abel

/-- An isometry that intertwines projectors intertwines their signed forms. -/
def Isometry.projector (f : A.Isometry B)
    (e : A.obj ⟶ A.obj) (he : e ≫ e = e) (hs : A.SelfAdjoint e)
    (e' : B.obj ⟶ B.obj) (he' : e' ≫ e' = e') (hs' : B.SelfAdjoint e')
    (hcomm : e ≫ f.iso.hom = f.iso.hom ≫ e') :
    (A.projectorForm e he hs).Isometry (B.projectorForm e' he' hs') where
  iso := f.iso
  preserves := by
    have hc : A.reflection e ≫ f.iso.hom = f.iso.hom ≫ B.reflection e' := by
      simp only [reflection, Preadditive.sub_comp, Preadditive.add_comp,
        Preadditive.comp_sub, Preadditive.comp_add, Category.id_comp,
        Category.comp_id, hcomm]
    simp only [projectorForm, twist, Iso.trans_hom, reflectionIso, Category.assoc]
    change f.iso.hom ≫ B.reflection e' ≫ B.pairing.hom ≫ D.map f.iso.hom =
      A.reflection e ≫ A.pairing.hom
    calc
      _ = (A.reflection e ≫ f.iso.hom) ≫ B.pairing.hom ≫ D.map f.iso.hom := by
        rw [hc]
        simp only [Category.assoc]
      _ = _ := by rw [Category.assoc, f.preserves]

/-- Negation carries isometries to isometries. -/
def Isometry.neg (f : A.Isometry B) : A.neg.Isometry B.neg where
  iso := f.iso
  preserves := by
    change f.iso.hom ≫ (-B.pairing.hom) ≫ D.map f.iso.hom = -A.pairing.hom
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, f.preserves]

open Limits

section OrthogonalSum

variable [HasBinaryBiproduct A.obj B.obj]

/-- The block-diagonal pairing, expressed using the dual images of projections. -/
noncomputable def orthogonalPairing :
    A.obj ⊞ B.obj ⟶ D.obj (A.obj ⊞ B.obj) :=
  (biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst) +
    (biprod.snd ≫ B.pairing.hom ≫ D.map biprod.snd)

noncomputable def orthogonalInverse :
    D.obj (A.obj ⊞ B.obj) ⟶ A.obj ⊞ B.obj :=
  (D.map (biprod.inl : A.obj ⟶ A.obj ⊞ B.obj) ≫ A.pairing.inv ≫ biprod.inl) +
    (D.map (biprod.inr : B.obj ⟶ A.obj ⊞ B.obj) ≫ B.pairing.inv ≫ biprod.inr)

theorem orthogonal_hom_inv : A.orthogonalPairing B ≫ A.orthogonalInverse B = 𝟙 _ := by
  simp only [orthogonalPairing, orthogonalInverse, Preadditive.add_comp,
    Preadditive.comp_add, Category.assoc, ← D.map_comp_assoc,
    biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
    D.map_id, map_zero, comp_zero, zero_comp, Category.id_comp,
    Iso.hom_inv_id_assoc, add_zero, zero_add]
  exact biprod.total (X := A.obj) (Y := B.obj)

theorem orthogonal_inv_hom : A.orthogonalInverse B ≫ A.orthogonalPairing B = 𝟙 _ := by
  simp only [orthogonalPairing, orthogonalInverse, Preadditive.add_comp,
    Preadditive.comp_add, Category.assoc, biprod.inl_fst_assoc,
    biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
    comp_zero, zero_comp, Iso.inv_hom_id_assoc, add_zero, zero_add]
  rw [← D.map_comp, ← D.map_comp, ← map_add, biprod.total, D.map_id]

theorem orthogonal_symmetric : A.orthogonalPairing B =
    (D.eta (A.obj ⊞ B.obj)).hom ≫ D.map (A.orthogonalPairing B) := by
  simp only [orthogonalPairing, map_add, D.map_comp, Preadditive.comp_add]
  congr 1
  · calc
      _ = (biprod.fst ≫ (D.eta A.obj).hom) ≫ D.map A.pairing.hom ≫
          D.map biprod.fst := by
        simpa only [Category.assoc] using
          congrArg (fun z => (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj) ≫ z ≫
            D.map (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj)) A.symmetric
      _ = _ := by
        simpa only [Category.assoc] using
          congrArg (fun z => z ≫ D.map A.pairing.hom ≫
            D.map (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj))
            (D.bidual_naturality (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj))
  · calc
      _ = (biprod.snd ≫ (D.eta B.obj).hom) ≫ D.map B.pairing.hom ≫
          D.map biprod.snd := by
        simpa only [Category.assoc] using
          congrArg (fun z => (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj) ≫ z ≫
            D.map (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj)) B.symmetric
      _ = _ := by
        simpa only [Category.assoc] using
          congrArg (fun z => z ≫ D.map B.pairing.hom ≫
            D.map (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj))
            (D.bidual_naturality (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj))

/-- The orthogonal sum of two nonsingular symmetric forms. -/
noncomputable def orthogonalSum : D.Form where
  obj := A.obj ⊞ B.obj
  pairing :=
    { hom := A.orthogonalPairing B
      inv := A.orthogonalInverse B
      hom_inv_id := A.orthogonal_hom_inv B
      inv_hom_id := A.orthogonal_inv_hom B }
  symmetric := A.orthogonal_symmetric B

end OrthogonalSum

end Additive

end Form
end Duality
end Submission.Lib.HS304CategoricalForms
