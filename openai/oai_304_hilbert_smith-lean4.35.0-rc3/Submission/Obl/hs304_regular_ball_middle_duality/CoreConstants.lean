import Submission.Lib.HS304MiddleDuality
-- Uses MiddleDualityData from lib HS304MiddleDuality (x0631, o174).

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304MiddleDuality

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- Finite constants inside a category with duality: a full functor from
finite-dimensional real vector spaces, its middle cohomology, its actual
dual comparison and the canonical bidual coherence. -/
structure ConstantCore (D : Duality C) (H : C ⥤ ModuleCat.{0} ℝ)
    (Φ : FGModuleCat.{0} ℝ ⥤ C) where
  full : ∀ {V W : FGModuleCat.{0} ℝ} (g : Φ.obj V ⟶ Φ.obj W), ∃ f : V ⟶ W, Φ.map f = g
  stalk : Φ ⋙ H ≅ forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)
  dual : finiteVectorDual ⋙ Φ ≅ Φ.op ⋙ D.functor
  bidual : ∀ V : FGModuleCat.{0} ℝ,
    Φ.map (finiteVectorBidual.app V).hom ≫
        (dual.app (op (finiteVectorDual.obj (op V)))).hom =
      (D.eta (Φ.obj V)).hom ≫ D.map (dual.app (op V)).hom

/-- Objects isomorphic to a finite constant. -/
def constantObjects (Φ : FGModuleCat.{0} ℝ ⥤ C) : ObjectProperty C :=
  fun Z => ∃ V : FGModuleCat.{0} ℝ, Nonempty (Z ≅ Φ.obj V)

/-- The coefficient module of a linear dual is the linear dual. -/
def dualOf (V : FGModuleCat.{0} ℝ) :
    ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj (finiteVectorDual.obj (op V))) →
      Module.Dual ℝ ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V) := fun φ => φ

namespace ConstantCore

variable {D : Duality C} {H : C ⥤ ModuleCat.{0} ℝ} {Φ : FGModuleCat.{0} ℝ ⥤ C}
  (K : ConstantCore D H Φ)

/-- The comparison on an actual finite constant. -/
def baseCompare (V : FGModuleCat.{0} ℝ) :
    H.obj (D.obj (Φ.obj V)) ≃ₗ[ℝ] Module.Dual ℝ (H.obj (Φ.obj V)) :=
  (H.mapIso (K.dual.app (op V)).symm).toLinearEquiv.trans
    ((K.stalk.app (finiteVectorDual.obj (op V))).toLinearEquiv.trans
      (K.stalk.app V).toLinearEquiv.dualMap)

theorem baseCompare_apply (V : FGModuleCat.{0} ℝ) (w : H.obj (D.obj (Φ.obj V)))
    (x : H.obj (Φ.obj V)) :
    K.baseCompare V w x =
      dualOf V (K.stalk.hom.app (finiteVectorDual.obj (op V))
          (H.map (K.dual.app (op V)).inv w)) (K.stalk.hom.app V x) := rfl

theorem dual_inv_map_apply {V W : FGModuleCat.{0} ℝ} (f : V ⟶ W)
    (w : H.obj (D.obj (Φ.obj W))) :
    H.map (K.dual.app (op V)).inv (H.map (D.map (Φ.map f)) w) =
      H.map (Φ.map (finiteVectorDual.map f.op)) (H.map (K.dual.app (op W)).inv w) := by
  have h := K.dual.inv.naturality f.op
  have h2 := congrArg (fun g => (H.map g) w) h
  simp only [Functor.comp_map, Functor.op_map, H.map_comp, ModuleCat.comp_apply] at h2
  exact h2

theorem stalk_dual_map_apply {V W : FGModuleCat.{0} ℝ} (f : V ⟶ W)
    (y : H.obj (Φ.obj (finiteVectorDual.obj (op W)))) (v : (forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V) :
    dualOf V (K.stalk.hom.app (finiteVectorDual.obj (op V))
      (H.map (Φ.map (finiteVectorDual.map f.op)) y)) v =
    dualOf W (K.stalk.hom.app (finiteVectorDual.obj (op W)) y)
      (((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).map f) v) := by
  have h := K.stalk.hom.naturality (finiteVectorDual.map f.op)
  have h2 := congrArg (fun g => g y) h
  simp only [Functor.comp_map, ModuleCat.comp_apply] at h2
  rw [h2]
  rfl

theorem stalk_map_apply {V W : FGModuleCat.{0} ℝ} (f : V ⟶ W) (x : H.obj (Φ.obj V)) :
    K.stalk.hom.app W (H.map (Φ.map f) x) =
      ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).map f) (K.stalk.hom.app V x) := by
  have h := K.stalk.hom.naturality f
  exact congrArg (fun g => g x) h

theorem baseCompare_natural {V W : FGModuleCat.{0} ℝ} (f : V ⟶ W)
    (w : H.obj (D.obj (Φ.obj W))) (x : H.obj (Φ.obj V)) :
    K.baseCompare V (H.map (D.map (Φ.map f)) w) x =
      K.baseCompare W w (H.map (Φ.map f) x) := by
  rw [baseCompare_apply, baseCompare_apply, K.dual_inv_map_apply f w, K.stalk_dual_map_apply f,
    K.stalk_map_apply f x]

/-- The comparison transported through an isomorphism with a finite constant. -/
def isoCompare {Z : C} {V : FGModuleCat.{0} ℝ} (e : Z ≅ Φ.obj V) :
    H.obj (D.obj Z) ≃ₗ[ℝ] Module.Dual ℝ (H.obj Z) :=
  (H.mapIso (D.functor.mapIso e.op).symm).toLinearEquiv.trans
    ((K.baseCompare V).trans (H.mapIso e).toLinearEquiv.dualMap)

theorem isoCompare_apply {Z : C} {V : FGModuleCat.{0} ℝ} (e : Z ≅ Φ.obj V)
    (w : H.obj (D.obj Z)) (x : H.obj Z) :
    K.isoCompare e w x = K.baseCompare V (H.map (D.map e.inv) w) (H.map e.hom x) := rfl

private theorem H_D_comp_apply {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z) (w : H.obj (D.obj Z)) :
    H.map (D.map a) (H.map (D.map b) w) = H.map (D.map (a ≫ b)) w := by
  rw [D.map_comp, H.map_comp, ModuleCat.comp_apply]

omit [Preadditive C] [HasShift C ℤ] in
private theorem H_comp_apply {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z) (x : H.obj X) :
    H.map b (H.map a x) = H.map (a ≫ b) x := by
  rw [H.map_comp, ModuleCat.comp_apply]

/-- The transported comparison does not depend on the chosen model. -/
theorem isoCompare_eq {Z : C} {V V' : FGModuleCat.{0} ℝ} (e : Z ≅ Φ.obj V)
    (e' : Z ≅ Φ.obj V') (w : H.obj (D.obj Z)) (x : H.obj Z) :
    K.isoCompare e w x = K.isoCompare e' w x := by
  obtain ⟨f, hf⟩ := K.full (e'.inv ≫ e.hom)
  rw [isoCompare_apply, isoCompare_apply]
  have hx : H.map e.hom x = H.map (Φ.map f) (H.map e'.hom x) := by
    rw [H_comp_apply, hf, Iso.hom_inv_id_assoc]
  have hw : H.map (D.map e'.inv) w = H.map (D.map (Φ.map f)) (H.map (D.map e.inv) w) := by
    rw [H_D_comp_apply, hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hx, hw, K.baseCompare_natural]

/-- Comparison on any object isomorphic to a finite constant. -/
def compare (Z : C) (hZ : constantObjects Φ Z) :
    H.obj (D.obj Z) ≃ₗ[ℝ] Module.Dual ℝ (H.obj Z) :=
  K.isoCompare hZ.choose_spec.some

theorem compare_eq_isoCompare (Z : C) (hZ : constantObjects Φ Z) {V : FGModuleCat.{0} ℝ}
    (e : Z ≅ Φ.obj V) (w : H.obj (D.obj Z)) (x : H.obj Z) :
    K.compare Z hZ w x = K.isoCompare e w x :=
  K.isoCompare_eq _ e w x

theorem compare_natural (Z Z' : C) (hZ : constantObjects Φ Z) (hZ' : constantObjects Φ Z')
    (g : Z ⟶ Z') (w : H.obj (D.obj Z')) (x : H.obj Z) :
    K.compare Z hZ (H.map (D.map g) w) x = K.compare Z' hZ' w (H.map g x) := by
  let e := hZ.choose_spec.some
  let e' := hZ'.choose_spec.some
  rw [K.compare_eq_isoCompare Z hZ e, K.compare_eq_isoCompare Z' hZ' e', isoCompare_apply,
    isoCompare_apply]
  obtain ⟨f, hf⟩ := K.full (e.inv ≫ g ≫ e'.hom)
  have hw : H.map (D.map e.inv) (H.map (D.map g) w) =
      H.map (D.map (Φ.map f)) (H.map (D.map e'.inv) w) := by
    rw [H_D_comp_apply, H_D_comp_apply, hf, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hx : H.map (Φ.map f) (H.map e.hom x) = H.map e'.hom (H.map g x) := by
    rw [H_comp_apply, H_comp_apply, hf, Iso.hom_inv_id_assoc]
  rw [hw, K.baseCompare_natural, hx]

include K in
/-- Duals of finite constants are finite constants. -/
theorem dual_mem (Z : C) (hZ : constantObjects Φ Z) : constantObjects Φ (D.obj Z) := by
  obtain ⟨V, ⟨e⟩⟩ := hZ
  exact ⟨finiteVectorDual.obj (op V),
    ⟨(D.functor.mapIso e.op).symm ≪≫ (K.dual.app (op V)).symm⟩⟩

include K in
theorem finite (Z : C) (hZ : constantObjects Φ Z) : Module.Finite ℝ (H.obj Z) := by
  obtain ⟨V, ⟨e⟩⟩ := hZ
  have : Module.Finite ℝ ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V) := V.property
  exact Module.Finite.equiv ((H.mapIso e) ≪≫ K.stalk.app V).toLinearEquiv.symm

private theorem eta_naturality {A B : C} (f : A ⟶ B) :
    (D.eta A).hom ≫ D.map (D.map f) = f ≫ (D.eta B).hom :=
  (D.bidual.hom.naturality f).symm

theorem compare_coherent (Z : C) (hZ : constantObjects Φ Z) (x : H.obj Z)
    (w : H.obj (D.obj Z)) :
    K.compare (D.obj Z) (K.dual_mem Z hZ) (H.map (D.eta Z).hom x) w = K.compare Z hZ w x := by
  let V := hZ.choose
  let e : Z ≅ Φ.obj V := hZ.choose_spec.some
  let e₁ : D.obj Z ≅ Φ.obj (finiteVectorDual.obj (op V)) :=
    (D.functor.mapIso e.op).symm ≪≫ (K.dual.app (op V)).symm
  rw [K.compare_eq_isoCompare (D.obj Z) _ e₁, K.compare_eq_isoCompare Z hZ e, isoCompare_apply,
    isoCompare_apply]
  have hcat : (D.eta Z).hom ≫ D.map e₁.inv =
      e.hom ≫ Φ.map (finiteVectorBidual.app V).hom ≫
        (K.dual.app (op (finiteVectorDual.obj (op V)))).hom := by
    have he₁ : e₁.inv = (K.dual.app (op V)).hom ≫ D.map e.hom := rfl
    rw [he₁, D.map_comp, ← Category.assoc, eta_naturality, Category.assoc, K.bidual V]
  have h1 : H.map (D.map e₁.inv) (H.map (D.eta Z).hom x) =
      H.map (K.dual.app (op (finiteVectorDual.obj (op V)))).hom
        (H.map (Φ.map (finiteVectorBidual.app V).hom) (H.map e.hom x)) := by
    rw [H_comp_apply, hcat, H.map_comp, H.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply]
  have h2 : H.map e₁.hom w = H.map (K.dual.app (op V)).inv (H.map (D.map e.inv) w) := by
    rw [H_comp_apply]
    rfl
  rw [h1, h2, baseCompare_apply, baseCompare_apply, H_comp_apply, Iso.hom_inv_id, H.map_id,
    ModuleCat.id_apply, K.stalk_map_apply]
  rfl

/-- Perfect middle duality on finite constants. -/
def middleDualityData : MiddleDualityData D H (constantObjects Φ) where
  finite := K.finite
  dual_stable := K.dual_mem
  compare := K.compare
  natural := K.compare_natural
  coherent := K.compare_coherent

end ConstantCore

end

end Submission.Obl.hs304_regular_ball_middle_duality
