-- Adapted from this LOT tree o173, session x0640, commit aaf24aa40f16,
-- Submission/Obl/hs304_semialgebraic_sphere_comparison/DenseDoubling/Basic.lean.
import Submission.Lib.HS304SheafWitt.Forms

/-!
# Form algebra for the native Witt presentation

Elementary operations on the actual symmetric forms of
`Submission.Lib.HS304SheafWitt`: isometries, block orthogonal sums,
negatives and hyperbolic forms, together with the corresponding identities
in the literal free-abelian Witt presentation `WittGroup`.

Some of the algebra follows the parallel accepted library
`Submission.Lib.HS304CategoricalForms` (session x0111), rewritten for the
native duality structure, whose additivity and shift data are fields.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

namespace Dual

variable (D : Duality C)

theorem map_zero' {X Y : C} : D.map (0 : X ⟶ Y) = 0 := by
  let _ := D.additive
  change D.functor.map (0 : X ⟶ Y).op = 0
  rw [op_zero, Functor.map_zero]

theorem map_add' {X Y : C} (f g : X ⟶ Y) : D.map (f + g) = D.map f + D.map g := by
  let _ := D.additive
  change D.functor.map (f + g).op = D.functor.map f.op + D.functor.map g.op
  rw [op_add, Functor.map_add]

theorem map_neg' {X Y : C} (f : X ⟶ Y) : D.map (-f) = -D.map f := by
  let _ := D.additive
  change D.functor.map (-f).op = -D.functor.map f.op
  rw [op_neg, Functor.map_neg]

theorem map_sub' {X Y : C} (f g : X ⟶ Y) : D.map (f - g) = D.map f - D.map g := by
  rw [sub_eq_add_neg, map_add', map_neg', ← sub_eq_add_neg]

theorem bidual_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (D.eta Y).hom = (D.eta X).hom ≫ D.map (D.map f) :=
  D.bidual.hom.naturality f

theorem eta_dual (X : C) : (D.eta (D.obj X)).hom ≫ D.map (D.eta X).hom = 𝟙 _ :=
  D.coherence X

theorem map_iso_hom_inv {X Y : C} (e : X ≅ Y) : D.map e.hom ≫ D.map e.inv = 𝟙 _ := by
  rw [← Duality.map_comp, e.inv_hom_id, Duality.map_id]

theorem map_iso_inv_hom {X Y : C} (e : X ≅ Y) : D.map e.inv ≫ D.map e.hom = 𝟙 _ := by
  rw [← Duality.map_comp, e.hom_inv_id, Duality.map_id]

/-- The dual of an isomorphism, as an isomorphism in the reverse direction. -/
def mapIso {X Y : C} (e : X ≅ Y) : D.obj Y ≅ D.obj X where
  hom := D.map e.hom
  inv := D.map e.inv
  hom_inv_id := map_iso_hom_inv D e
  inv_hom_id := map_iso_inv_hom D e

theorem eta_inv_naturality {X Y : C} (f : X ⟶ Y) :
    D.map (D.map f) ≫ (D.eta Y).inv = (D.eta X).inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, bidual_naturality, Iso.inv_hom_id_assoc]

end Dual

namespace Form

variable {D : Duality C}

/-- The identity isometry. -/
def Isometry.refl (A : D.Form) : A.Isometry A where
  iso := Iso.refl _
  preserves := by simp

/-- Composition of isometries. -/
def Isometry.trans {A B E : D.Form} (f : A.Isometry B) (g : B.Isometry E) :
    A.Isometry E where
  iso := f.iso ≪≫ g.iso
  preserves := by
    change (f.iso.hom ≫ g.iso.hom) ≫ E.pairing.hom ≫ D.map (f.iso.hom ≫ g.iso.hom) =
      A.pairing.hom
    calc (f.iso.hom ≫ g.iso.hom) ≫ E.pairing.hom ≫ D.map (f.iso.hom ≫ g.iso.hom)
        = f.iso.hom ≫ (g.iso.hom ≫ E.pairing.hom ≫ D.map g.iso.hom) ≫ D.map f.iso.hom := by
          simp only [Duality.map_comp, Category.assoc]
      _ = A.pairing.hom := by rw [g.preserves, f.preserves]

/-- The inverse of an isometry. -/
def Isometry.symm {A B : D.Form} (f : A.Isometry B) : B.Isometry A where
  iso := f.iso.symm
  preserves := by
    simp only [Iso.symm_hom]
    rw [← f.preserves]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Duality.map_comp, f.iso.inv_hom_id, Duality.map_id, Category.comp_id]

/-- Transport of a form along an isomorphism of its underlying object. -/
def transport (A : D.Form) {X : C} (e : X ≅ A.obj) : D.Form where
  obj := X
  pairing := e ≪≫ A.pairing ≪≫ Dual.mapIso D e
  symmetric := by
    change e.hom ≫ A.pairing.hom ≫ D.map e.hom =
      (D.eta X).hom ≫ D.map (e.hom ≫ A.pairing.hom ≫ D.map e.hom)
    conv_lhs => rw [A.symmetric]
    simp only [Duality.map_comp, Category.assoc]
    rw [← Category.assoc e.hom, Dual.bidual_naturality D e.hom]
    simp only [Category.assoc]

/-- The transported form is isometric to the original one. -/
def transportIsometry (A : D.Form) {X : C} (e : X ≅ A.obj) :
    (transport A e).Isometry A where
  iso := e
  preserves := rfl

end Form

/-! ### Block orthogonal sums -/

section Orthogonal

variable [HasBinaryBiproducts C] {D : Duality C}

/-- The block diagonal pairing on a biproduct. -/
def blockPairing {X Y : C} (a : X ⟶ D.obj X) (b : Y ⟶ D.obj Y) :
    X ⊞ Y ⟶ D.obj (X ⊞ Y) :=
  (biprod.fst ≫ a ≫ D.map biprod.fst) + (biprod.snd ≫ b ≫ D.map biprod.snd)

@[reassoc]
theorem inl_blockPairing {X Y : C} (a : X ⟶ D.obj X) (b : Y ⟶ D.obj Y) :
    biprod.inl ≫ blockPairing a b = a ≫ D.map biprod.fst := by
  simp [blockPairing, Preadditive.comp_add]

@[reassoc]
theorem inr_blockPairing {X Y : C} (a : X ⟶ D.obj X) (b : Y ⟶ D.obj Y) :
    biprod.inr ≫ blockPairing a b = b ≫ D.map biprod.snd := by
  simp [blockPairing, Preadditive.comp_add]

/-- Maps into the dual of a biproduct are determined by their two components. -/
theorem dual_biprod_hom_ext {X Y Z : C} (f g : Z ⟶ D.obj (X ⊞ Y))
    (h₁ : f ≫ D.map biprod.inl = g ≫ D.map biprod.inl)
    (h₂ : f ≫ D.map biprod.inr = g ≫ D.map biprod.inr) : f = g := by
  have key : ∀ k : Z ⟶ D.obj (X ⊞ Y),
      k = k ≫ D.map biprod.inl ≫ D.map biprod.fst + k ≫ D.map biprod.inr ≫ D.map biprod.snd := by
    intro k
    rw [← Duality.map_comp, ← Duality.map_comp, ← Preadditive.comp_add,
      ← Dual.map_add', biprod.total, Duality.map_id, Category.comp_id]
  rw [key f, key g, ← Category.assoc, ← Category.assoc, h₁, h₂]
  simp only [Category.assoc]

@[reassoc]
theorem blockPairing_map_inl {X Y : C} (a : X ⟶ D.obj X) (b : Y ⟶ D.obj Y) :
    blockPairing a b ≫ D.map biprod.inl = biprod.fst ≫ a := by
  simp only [blockPairing, Preadditive.add_comp, Category.assoc, ← Duality.map_comp,
    biprod.inl_fst, biprod.inl_snd, Duality.map_id, Dual.map_zero', Category.comp_id,
    Limits.comp_zero, add_zero]

@[reassoc]
theorem blockPairing_map_inr {X Y : C} (a : X ⟶ D.obj X) (b : Y ⟶ D.obj Y) :
    blockPairing a b ≫ D.map biprod.inr = biprod.snd ≫ b := by
  simp only [blockPairing, Preadditive.add_comp, Category.assoc, ← Duality.map_comp,
    biprod.inr_fst, biprod.inr_snd, Duality.map_id, Dual.map_zero', Category.comp_id,
    Limits.comp_zero, zero_add]

/-- The inverse of a block diagonal pairing of isomorphisms. -/
def blockInverse {X Y : C} (a : X ≅ D.obj X) (b : Y ≅ D.obj Y) :
    D.obj (X ⊞ Y) ⟶ X ⊞ Y :=
  (D.map biprod.inl ≫ a.inv ≫ biprod.inl) + (D.map biprod.inr ≫ b.inv ≫ biprod.inr)

/-- The block diagonal pairing of two isomorphisms, as an isomorphism. -/
def blockIso {X Y : C} (a : X ≅ D.obj X) (b : Y ≅ D.obj Y) : X ⊞ Y ≅ D.obj (X ⊞ Y) where
  hom := blockPairing a.hom b.hom
  inv := blockInverse a b
  hom_inv_id := by
    simp only [blockPairing, blockInverse, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, ← Duality.map_comp_assoc, biprod.inl_fst, biprod.inl_snd,
      biprod.inr_fst, biprod.inr_snd, Duality.map_id, Dual.map_zero', Limits.zero_comp,
      Limits.comp_zero, Category.id_comp, Iso.hom_inv_id_assoc, add_zero, zero_add]
    exact biprod.total
  inv_hom_id := by
    simp only [blockPairing, blockInverse, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
      biprod.inr_snd_assoc, Limits.zero_comp, Limits.comp_zero, Iso.inv_hom_id_assoc,
      add_zero, zero_add]
    rw [← Duality.map_comp, ← Duality.map_comp, ← Dual.map_add', biprod.total,
      Duality.map_id]

theorem blockPairing_symmetric {X Y : C} (a : X ⟶ D.obj X) (b : Y ⟶ D.obj Y)
    (ha : a = (D.eta X).hom ≫ D.map a) (hb : b = (D.eta Y).hom ≫ D.map b) :
    blockPairing a b = (D.eta (X ⊞ Y)).hom ≫ D.map (blockPairing a b) := by
  simp only [blockPairing, Dual.map_add', Duality.map_comp, Preadditive.comp_add]
  congr 1
  · calc biprod.fst ≫ a ≫ D.map biprod.fst
        = biprod.fst ≫ ((D.eta X).hom ≫ D.map a) ≫ D.map biprod.fst := by rw [← ha]
      _ = _ := by
        simp only [Category.assoc]
        rw [← Category.assoc biprod.fst (D.eta X).hom, Dual.bidual_naturality]
        simp only [Category.assoc]
  · calc biprod.snd ≫ b ≫ D.map biprod.snd
        = biprod.snd ≫ ((D.eta Y).hom ≫ D.map b) ≫ D.map biprod.snd := by rw [← hb]
      _ = _ := by
        simp only [Category.assoc]
        rw [← Category.assoc biprod.snd (D.eta Y).hom, Dual.bidual_naturality]
        simp only [Category.assoc]

namespace Form

/-- The orthogonal sum of two forms, on the chosen biproduct. -/
def orthSum (A B : D.Form) : D.Form where
  obj := A.obj ⊞ B.obj
  pairing := blockIso A.pairing B.pairing
  symmetric := blockPairing_symmetric _ _ A.symmetric B.symmetric

theorem orthSum_pairing (A B : D.Form) :
    (orthSum A B).pairing.hom = blockPairing A.pairing.hom B.pairing.hom := rfl

theorem isOrthogonalSum_orthSum (A B : D.Form) : A.IsOrthogonalSum B (orthSum A B) :=
  ⟨Iso.refl _, by simp [orthSum, blockIso, blockPairing]⟩

/-- An orthogonal-sum witness is an isometry to the chosen orthogonal sum. -/
def isometryOfIsOrthogonalSum {A B E : D.Form} (f : E.obj ≅ A.obj ⊞ B.obj)
    (hf : f.hom ≫ ((biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst) +
      (biprod.snd ≫ B.pairing.hom ≫ D.map biprod.snd)) ≫ D.map f.hom = E.pairing.hom) :
    E.Isometry (orthSum A B) where
  iso := f
  preserves := hf

/-- Orthogonal sum of isometries. -/
def Isometry.sum {A A' B B' : D.Form} (f : A.Isometry A') (g : B.Isometry B') :
    (orthSum A B).Isometry (orthSum A' B') where
  iso := biprod.mapIso f.iso g.iso
  preserves := by
    change biprod.map f.iso.hom g.iso.hom ≫ blockPairing A'.pairing.hom B'.pairing.hom ≫
      D.map (biprod.map f.iso.hom g.iso.hom) = blockPairing A.pairing.hom B.pairing.hom
    apply dual_biprod_hom_ext
    · simp only [Category.assoc]
      rw [← Duality.map_comp, biprod.inl_map, Duality.map_comp,
        ← Category.assoc (blockPairing _ _) (D.map biprod.inl), blockPairing_map_inl,
        blockPairing_map_inl]
      simp only [Category.assoc, biprod.map_fst_assoc]
      rw [f.preserves]
    · simp only [Category.assoc]
      rw [← Duality.map_comp, biprod.inr_map, Duality.map_comp,
        ← Category.assoc (blockPairing _ _) (D.map biprod.inr), blockPairing_map_inr,
        blockPairing_map_inr]
      simp only [Category.assoc, biprod.map_snd_assoc]
      rw [g.preserves]

end Form

end Orthogonal

end
end Submission.Obl.hs304_shift_dense_double_relation_reflection

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v u

/-! ### Negative forms -/

namespace Form

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] {D : Duality C}

/-- The negative of a form. -/
def neg (A : D.Form) : D.Form where
  obj := A.obj
  pairing :=
    { hom := -A.pairing.hom
      inv := -A.pairing.inv
      hom_inv_id := by simp
      inv_hom_id := by simp }
  symmetric := by
    change -A.pairing.hom = (D.eta A.obj).hom ≫ D.map (-A.pairing.hom)
    rw [Dual.map_neg', Preadditive.comp_neg, ← A.symmetric]

theorem neg_pairing (A : D.Form) : (neg A).pairing.hom = -A.pairing.hom := rfl

theorem isOpposite_neg (A : D.Form) : A.IsOpposite (neg A) := by
  refine ⟨Iso.refl _, ?_⟩
  change 𝟙 A.obj ≫ (-A.pairing.hom) ≫ D.map (𝟙 A.obj) = -A.pairing.hom
  rw [Duality.map_id, Category.id_comp, Category.comp_id]

/-- An opposite pair is an isometry to the negative. -/
def isometryNegOfIsOpposite {A B : D.Form} (f : A.obj ≅ B.obj)
    (hf : f.hom ≫ B.pairing.hom ≫ D.map f.hom = -A.pairing.hom) :
    (neg A).Isometry B where
  iso := f
  preserves := hf

/-- Negatives of isometric forms are isometric. -/
def Isometry.neg {A B : D.Form} (f : A.Isometry B) : (neg A).Isometry (neg B) where
  iso := f.iso
  preserves := by
    change f.iso.hom ≫ (-B.pairing.hom) ≫ D.map f.iso.hom = -A.pairing.hom
    rw [Preadditive.neg_comp, Preadditive.comp_neg, f.preserves]

/-- An isometry to a negative gives an opposite pair. -/
theorem isOpposite_of_isometry_neg {A B : D.Form} (f : (neg A).Isometry B) :
    A.IsOpposite B :=
  ⟨f.iso, f.preserves⟩

end Form

/-! ### Identities in the literal Witt presentation -/

section Witt

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C] {D : Duality C}

theorem mk_eq_zero_of_relation {x : FreeAbelianGroup D.Form} (hx : WittRelation D x) :
    QuotientAddGroup.mk' (wittRelations D) x = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure hx)

theorem wittClass_eq_of_isometry {A B : D.Form} (f : A.Isometry B) :
    wittClass D A = wittClass D B := by
  have h := mk_eq_zero_of_relation (WittRelation.isometry A B f)
  rw [map_sub, sub_eq_zero] at h
  exact h

theorem wittClass_eq_add_of_isOrthogonalSum {A B E : D.Form} (h : A.IsOrthogonalSum B E) :
    wittClass D E = wittClass D A + wittClass D B := by
  have h' := mk_eq_zero_of_relation (WittRelation.orthogonal A B E h)
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h'
  exact h'

theorem wittClass_orthSum (A B : D.Form) :
    wittClass D (Form.orthSum A B) = wittClass D A + wittClass D B :=
  wittClass_eq_add_of_isOrthogonalSum (Form.isOrthogonalSum_orthSum A B)

theorem wittClass_add_eq_zero_of_isOpposite {A B : D.Form} (h : A.IsOpposite B) :
    wittClass D A + wittClass D B = 0 := by
  have h' := mk_eq_zero_of_relation (WittRelation.opposite A B h)
  rw [map_add] at h'
  exact h'

theorem wittClass_neg (A : D.Form) : wittClass D (Form.neg A) = -wittClass D A :=
  eq_neg_of_add_eq_zero_right (wittClass_add_eq_zero_of_isOpposite (Form.isOpposite_neg A))

theorem wittClass_eq_zero_of_isNeutral {A : D.Form} (h : A.IsNeutral) :
    wittClass D A = 0 :=
  mk_eq_zero_of_relation (WittRelation.neutral A h)

theorem wittClass_eq_zero_of_lagrangian {A : D.Form} (L : A.Lagrangian) :
    wittClass D A = 0 :=
  wittClass_eq_zero_of_isNeutral ⟨L⟩

theorem relations_le_ker {G : Type*} [AddCommGroup G] (w : D.Form → G)
    (hiso : ∀ (A B : D.Form), A.Isometry B → w A = w B)
    (hsum : ∀ (A B E : D.Form), A.IsOrthogonalSum B E → w E = w A + w B)
    (hopp : ∀ (A B : D.Form), A.IsOpposite B → w A + w B = 0)
    (hneu : ∀ (A : D.Form), A.IsNeutral → w A = 0) :
    wittRelations D ≤ (FreeAbelianGroup.lift w).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro r hr
  change FreeAbelianGroup.lift w r = 0
  cases hr with
  | isometry A B f =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, hiso A B ⟨f.iso, f.preserves⟩,
        sub_self]
  | orthogonal A B E h =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, hsum A B E h, sub_sub,
        sub_self]
  | opposite A B h =>
      simp only [map_add, FreeAbelianGroup.lift_apply_of, hopp A B h]
  | neutral A h =>
      simp only [FreeAbelianGroup.lift_apply_of, hneu A h]

/-- A homomorphism out of the literal Witt presentation, from a function on forms
respecting the four kinds of actual relations. -/
def liftWitt {G : Type*} [AddCommGroup G] (w : D.Form → G)
    (hiso : ∀ (A B : D.Form), A.Isometry B → w A = w B)
    (hsum : ∀ (A B E : D.Form), A.IsOrthogonalSum B E → w E = w A + w B)
    (hopp : ∀ (A B : D.Form), A.IsOpposite B → w A + w B = 0)
    (hneu : ∀ (A : D.Form), A.IsNeutral → w A = 0) : WittGroup D →+ G :=
  QuotientAddGroup.lift (wittRelations D) (FreeAbelianGroup.lift w)
    (relations_le_ker w hiso hsum hopp hneu)

@[simp] theorem liftWitt_wittClass {G : Type*} [AddCommGroup G] (w : D.Form → G)
    (hiso : ∀ (A B : D.Form), A.Isometry B → w A = w B)
    (hsum : ∀ (A B E : D.Form), A.IsOrthogonalSum B E → w E = w A + w B)
    (hopp : ∀ (A B : D.Form), A.IsOpposite B → w A + w B = 0)
    (hneu : ∀ (A : D.Form), A.IsNeutral → w A = 0) (A : D.Form) :
    liftWitt w hiso hsum hopp hneu (wittClass D A) = w A := by
  change (QuotientAddGroup.lift (wittRelations D) (FreeAbelianGroup.lift w) _)
    (QuotientAddGroup.mk (FreeAbelianGroup.of A)) = w A
  rw [QuotientAddGroup.lift_mk]
  exact FreeAbelianGroup.lift_apply_of w A

/-- Additive maps out of the Witt presentation agree when they agree on classes. -/
theorem wittGroup_hom_ext {G : Type*} [AddCommGroup G] (f g : WittGroup D →+ G)
    (h : ∀ A : D.Form, f (wittClass D A) = g (wittClass D A)) : f = g := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro A
  exact h A

end Witt

end
end Submission.Obl.hs304_shift_dense_double_relation_reflection
