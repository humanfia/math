-- Adapted from this LOT tree o173, session x0640, commit aaf24aa40f16,
-- Submission/Obl/hs304_semialgebraic_sphere_comparison/DenseDoubling/Functor.lean.
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Hyperbolic
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

/-!
# Forms along an exact duality functor

For an exact duality-preserving functor `G` between native dualities:
* `G.mapForm` carries orthogonal sums and hyperbolic forms to isometric ones;
* when `G` is fully faithful, forms on objects isomorphic to images lift,
  isometries reflect, distinguished triangles reflect, and a lagrangian of an
  image form whose object is isomorphic to an image reflects to a lagrangian.

The reflection of the connecting square follows the argument of session x0633
(o173 branch x0633, `NativeFunctor.lean`): compare the image of a dual
triangle with the dual of the image triangle, then take a preimage of a
morphism of triangles.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₁ u₁ v₂ u₂

/-! ### Ext lemmas for biproduct data -/

section Ext

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]

omit [HasShift C ℤ] in
@[reassoc]
theorem comp_biprod_lift [HasBinaryBiproducts C] {T W X Y : C} (h : T ⟶ W) (f : W ⟶ X)
    (g : W ⟶ Y) : h ≫ biprod.lift f g = biprod.lift (h ≫ f) (h ≫ g) := by
  apply biprod.hom_ext <;> simp

omit [HasShift C ℤ] in
theorem hom_ext_of_total {P X Y W : C} {i₁ : X ⟶ P} {i₂ : Y ⟶ P} {p₁ : P ⟶ X}
    {p₂ : P ⟶ Y} (h : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 P) {f g : P ⟶ W} (h₁ : i₁ ≫ f = i₁ ≫ g)
    (h₂ : i₂ ≫ f = i₂ ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← h, Preadditive.add_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₁, h₂]

theorem dual_hom_ext_of_total (D : Duality C) {P X Y W : C} {i₁ : X ⟶ P} {i₂ : Y ⟶ P}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} (h : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 P) {f g : W ⟶ D.obj P}
    (h₁ : f ≫ D.map i₁ = g ≫ D.map i₁) (h₂ : f ≫ D.map i₂ = g ≫ D.map i₂) : f = g := by
  have key : ∀ k : W ⟶ D.obj P, k = k ≫ D.map i₁ ≫ D.map p₁ + k ≫ D.map i₂ ≫ D.map p₂ := by
    intro k
    rw [← Duality.map_comp, ← Duality.map_comp, ← Preadditive.comp_add, ← Dual.map_add', h,
      Duality.map_id, Category.comp_id]
  rw [key f, key g, ← Category.assoc, ← Category.assoc, h₁, h₂]
  simp only [Category.assoc]

end Ext

section Functor

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasShift A ℤ]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasShift C ℤ]
  {DA : Duality A} {DC : Duality C}

/-! ### Transport of sums and hyperbolic forms -/

section Additive

variable [HasBinaryBiproducts A] [HasBinaryBiproducts C] (G : DualityFunctor DA DC)
  [G.functor.Additive]

theorem functor_total (X Y : A) :
    G.functor.map (biprod.fst : X ⊞ Y ⟶ X) ≫ G.functor.map biprod.inl +
      G.functor.map biprod.snd ≫ G.functor.map biprod.inr = 𝟙 _ := by
  rw [← G.functor.map_comp, ← G.functor.map_comp, ← Functor.map_add, biprod.total,
    CategoryTheory.Functor.map_id]

/-- The biproduct comparison of an additive functor. -/
def mapBiprodIso (X Y : A) : G.functor.obj (X ⊞ Y) ≅ G.functor.obj X ⊞ G.functor.obj Y where
  hom := biprod.lift (G.functor.map biprod.fst) (G.functor.map biprod.snd)
  inv := biprod.desc (G.functor.map biprod.inl) (G.functor.map biprod.inr)
  hom_inv_id := by rw [biprod.lift_desc, functor_total]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [← G.functor.map_comp]

/-- An exact duality functor carries orthogonal sums to orthogonal sums. -/
def mapOrthSumIsometry (a b : DA.Form) :
    (G.mapForm (Form.orthSum a b)).Isometry
      (Form.orthSum (G.mapForm a) (G.mapForm b)) where
  iso := mapBiprodIso G a.obj b.obj
  preserves := by
    change biprod.lift (G.functor.map biprod.fst) (G.functor.map biprod.snd) ≫
        blockPairing (G.functor.map a.pairing.hom ≫ (G.compare a.obj).hom)
          (G.functor.map b.pairing.hom ≫ (G.compare b.obj).hom) ≫
        DC.map (biprod.lift (G.functor.map biprod.fst) (G.functor.map biprod.snd)) =
      G.functor.map (blockPairing a.pairing.hom b.pairing.hom) ≫ (G.compare (a.obj ⊞ b.obj)).hom
    apply hom_ext_of_total (functor_total G a.obj b.obj) <;>
      apply dual_hom_ext_of_total DC (functor_total G a.obj b.obj)
    all_goals
      simp only [Category.assoc, ← Duality.map_comp, ← G.naturality,
        ← G.functor.map_comp_assoc, comp_biprod_lift_assoc, comp_biprod_lift,
        ← G.functor.map_comp, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
        CategoryTheory.Functor.map_id, Functor.map_zero, biprod.lift_fst, biprod.lift_snd,
        inl_blockPairing_assoc, inr_blockPairing_assoc,
        blockPairing_map_inl, blockPairing_map_inr, Duality.map_id, Dual.map_zero',
        Limits.zero_comp, Limits.comp_zero, Category.comp_id, Category.id_comp]
    all_goals
      simp only [biprod.lift_eq, Preadditive.add_comp, Preadditive.comp_add, Dual.map_add',
        Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add,
        Category.assoc, biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
        biprod.inr_snd_assoc, inl_blockPairing_assoc, inr_blockPairing_assoc,
        ← Duality.map_comp, ← Duality.map_comp_assoc, biprod.inl_fst, biprod.inl_snd,
        biprod.inr_fst, biprod.inr_snd, Duality.map_id, Dual.map_zero', Category.comp_id,
        Functor.map_zero]


/-- An exact duality functor carries hyperbolic forms to hyperbolic forms. -/
def mapHypIsometry (Z : A) :
    (G.mapForm (Form.hyperbolic DA Z)).Isometry (Form.hyperbolic DC (G.functor.obj Z)) where
  iso := mapBiprodIso G Z (DA.obj Z) ≪≫ biprod.mapIso (Iso.refl _) (G.compare Z)
  preserves := by
    change (biprod.lift (G.functor.map biprod.fst) (G.functor.map biprod.snd) ≫
        biprod.map (𝟙 _) (G.compare Z).hom) ≫ hypPairing (G.functor.obj Z) ≫
        DC.map (biprod.lift (G.functor.map biprod.fst) (G.functor.map biprod.snd) ≫
          biprod.map (𝟙 _) (G.compare Z).hom) =
      G.functor.map (hypPairing Z) ≫ (G.compare (Z ⊞ DA.obj Z)).hom
    apply hom_ext_of_total (functor_total G Z (DA.obj Z)) <;>
      apply dual_hom_ext_of_total DC (functor_total G Z (DA.obj Z))
    all_goals
      simp only [Category.assoc, ← Duality.map_comp, ← G.naturality,
        ← G.functor.map_comp_assoc, comp_biprod_lift_assoc, comp_biprod_lift,
        ← G.functor.map_comp, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
        CategoryTheory.Functor.map_id, Functor.map_zero,
        Category.comp_id, Category.id_comp, Limits.zero_comp, Limits.comp_zero]
    all_goals
      simp only [biprod.lift_eq, Preadditive.add_comp, Preadditive.comp_add, Dual.map_add',
        Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add,
        Category.assoc, biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
        biprod.inr_snd_assoc, inl_hypPairing_assoc, inr_hypPairing_assoc,
        biprod.inl_map, biprod.inl_map_assoc, biprod.inr_map, biprod.inr_map_assoc,
        hypPairing_map_inl, hypPairing_map_inl_assoc, hypPairing_map_inr, hypPairing_map_inr_assoc,
        ← Duality.map_comp, ← Duality.map_comp_assoc, biprod.inl_fst, biprod.inl_snd,
        biprod.inr_fst, biprod.inr_snd, Duality.map_id, Dual.map_zero', Category.comp_id,
        Functor.map_zero, CategoryTheory.Functor.map_id, G.coherent]

end Additive

/-! ### Lifting forms and reflecting isometries -/

section Lift

variable (G : DualityFunctor DA DC) [G.functor.Full] [G.functor.Faithful]

theorem map_dualMap (G : DualityFunctor DA DC) {X Y : A} (f : X ⟶ Y) :
    G.functor.map (DA.map f) =
      (G.compare Y).hom ≫ DC.map (G.functor.map f) ≫ (G.compare X).inv := by
  rw [← Category.assoc, ← G.naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The pairing of a lifted form. -/
def liftPairing (y : DC.Form) (a : A) (e : G.functor.obj a ≅ y.obj) :
    G.functor.obj a ≅ G.functor.obj (DA.obj a) :=
  e ≪≫ y.pairing ≪≫ Dual.mapIso DC e ≪≫ (G.compare a).symm

/-- A form on an object whose image is isomorphic to the object of a given form. -/
def liftForm (y : DC.Form) (a : A) (e : G.functor.obj a ≅ y.obj) : DA.Form where
  obj := a
  pairing := G.functor.preimageIso (liftPairing G y a e)
  symmetric := by
    apply G.functor.map_injective
    rw [G.functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, map_dualMap,
      Functor.map_preimage, ← Category.assoc, G.coherent]
    simp only [liftPairing, Iso.trans_hom, Iso.symm_hom, Dual.mapIso, Category.assoc]
    rw [← Duality.map_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Duality.map_comp]
    rw [← Category.assoc (DC.eta (G.functor.obj a)).hom, ← Dual.bidual_naturality,
      Category.assoc, ← Category.assoc (DC.eta y.obj).hom, ← y.symmetric]

theorem map_liftForm_pairing (y : DC.Form) (a : A) (e : G.functor.obj a ≅ y.obj) :
    G.functor.map (liftForm G y a e).pairing.hom =
      e.hom ≫ y.pairing.hom ≫ DC.map e.hom ≫ (G.compare a).inv := by
  change G.functor.map (G.functor.preimage (liftPairing G y a e).hom) = _
  rw [Functor.map_preimage]
  rfl

/-- The image of a lifted form is isometric to the given form. -/
def liftFormIsometry (y : DC.Form) (a : A) (e : G.functor.obj a ≅ y.obj) :
    (G.mapForm (liftForm G y a e)).Isometry y where
  iso := e
  preserves := by
    change e.hom ≫ y.pairing.hom ≫ DC.map e.hom =
      G.functor.map (liftForm G y a e).pairing.hom ≫ (G.compare a).hom
    rw [map_liftForm_pairing]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A full faithful duality functor reflects isometries. -/
def reflectIsometry {a b : DA.Form} (f : (G.mapForm a).Isometry (G.mapForm b)) :
    a.Isometry b where
  iso := G.functor.preimageIso f.iso
  preserves := by
    apply G.functor.map_injective
    rw [← cancel_mono (G.compare a.obj).hom]
    have hf := f.preserves
    change f.iso.hom ≫ (G.functor.map b.pairing.hom ≫ (G.compare b.obj).hom) ≫
      DC.map f.iso.hom = G.functor.map a.pairing.hom ≫ (G.compare a.obj).hom at hf
    rw [← hf, G.functor.map_comp, G.functor.map_comp, Category.assoc, Category.assoc,
      G.naturality, Functor.preimageIso_hom, Functor.map_preimage]
    simp only [Category.assoc]

end Lift

/-! ### Reflection through a full faithful exact duality functor -/

section Exact

variable [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The image of a dual triangle compared with the dual of the image triangle,
with the specified shift and duality comparisons (as in session x0633's
`nativeDualTriangleComparison`). -/
def dualTriangleComparison (G : ExactDualityFunctor DA DC) (T : Triangle A) :
    letI := G.commShift
    G.functor.mapTriangle.obj (DA.dualTriangle T) ≅
      DC.dualTriangle (G.functor.mapTriangle.obj T) := by
  letI := DA.commShift
  letI := DC.commShift
  letI := G.commShift
  letI := DA.additive
  letI := DC.additive
  letI := G.additive
  letI : NatTrans.CommShift G.comparison.hom ℤ := G.comparisonShift
  let OT := (triangleOpEquivalence A).functor.obj (op T)
  exact
    (Functor.mapTriangleCompIso DA.functor G.functor).symm.app OT ≪≫
    (Functor.mapTriangleIso G.comparison).app OT ≪≫
    (Functor.mapTriangleCompIso G.functor.op DC.functor).app OT ≪≫
    DC.functor.mapTriangle.mapIso
      (G.functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp T).symm

theorem dualTriangleComparison_hom₁ (G : ExactDualityFunctor DA DC) (T : Triangle A) :
    (dualTriangleComparison G T).hom.hom₁ = (G.toDualityFunctor.compare T.obj₃).hom := by
  change (𝟙 _ ≫ (G.toDualityFunctor.compare T.obj₃).hom ≫ 𝟙 _ ≫ DC.functor.map (𝟙 _)) = _
  simp

theorem dualTriangleComparison_hom₃ (G : ExactDualityFunctor DA DC) (T : Triangle A) :
    (dualTriangleComparison G T).hom.hom₃ = (G.toDualityFunctor.compare T.obj₁).hom := by
  change (𝟙 _ ≫ (G.toDualityFunctor.compare T.obj₁).hom ≫ 𝟙 _ ≫ DC.functor.map (𝟙 _)) = _
  simp

variable (G : ExactDualityFunctor DA DC) [G.functor.Full] [G.functor.Faithful]

/-- A full faithful exact functor reflects distinguished triangles. -/
theorem reflect_distinguished (T : Triangle A)
    (hT : (letI := G.commShift; G.functor.mapTriangle.obj T) ∈ distTriang C) :
    T ∈ distTriang A := by
  letI := G.commShift
  obtain ⟨Z, g, h, hT'⟩ := distinguished_cocone_triangle T.mor₁
  let T' := Triangle.mk T.mor₁ g h
  have hGT' : G.functor.mapTriangle.obj T' ∈ distTriang C := G.distinguished T' hT'
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism
    (G.functor.mapTriangle.obj T) (G.functor.mapTriangle.obj T') hT hGT' (𝟙 _) (𝟙 _)
    (by simp [T'])
  let φ : G.functor.mapTriangle.obj T ⟶ G.functor.mapTriangle.obj T' :=
    { hom₁ := 𝟙 _
      hom₂ := 𝟙 _
      hom₃ := c
      comm₁ := by simp [T']
      comm₂ := by simpa using hc₁
      comm₃ := by simpa using hc₂ }
  have h₃ : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ hT hGT' (by dsimp [φ]; infer_instance)
    (by dsimp [φ]; infer_instance)
  have hφ : IsIso φ := Triangle.isIso_of_isIsos φ (by dsimp [φ]; infer_instance)
    (by dsimp [φ]; infer_instance) h₃
  let ψ : T ⟶ T' := G.functor.mapTriangle.preimage φ
  have : IsIso (G.functor.mapTriangle.map ψ) := by
    rw [Functor.map_preimage]
    exact hφ
  have : IsIso ψ := isIso_of_fully_faithful G.functor.mapTriangle ψ
  exact isomorphic_distinguished _ hT' _ (asIso ψ)

/-- A full faithful exact functor reflects the connecting square of a lagrangian
once the image triangle is identified with its dual by the expected components
(the argument of session x0633, `native_reflect_selfdual`). -/
theorem reflect_selfdual (a : DA.Form) (l : A) (i : l ⟶ a.obj)
    (δ : DA.obj l ⟶ l⟦(1 : ℤ)⟧)
    (s : letI := G.commShift
      G.functor.mapTriangle.obj (a.lagrangianTriangle l i δ) ≅
        DC.dualTriangle (G.functor.mapTriangle.obj (a.lagrangianTriangle l i δ)))
    (h₁ : s.hom.hom₁ = G.functor.map (DA.eta l).hom ≫
      (G.toDualityFunctor.compare (DA.obj l)).hom)
    (h₃ : s.hom.hom₃ = (G.toDualityFunctor.compare l).hom) :
    δ ≫ (shiftFunctor A (1 : ℤ)).map (DA.eta l).hom =
      (DA.dualTriangle (a.lagrangianTriangle l i δ)).mor₃ := by
  letI := G.commShift
  let S := a.lagrangianTriangle l i δ
  let c := dualTriangleComparison G S
  let f := s.hom ≫ c.inv
  let g := G.functor.mapTriangle.preimage f
  have hg : G.functor.mapTriangle.map g = f := Functor.map_preimage _ _
  have h₁' : s.hom.hom₁ = G.functor.map (DA.eta l).hom ≫ c.hom.hom₁ := by
    rw [dualTriangleComparison_hom₁]
    exact h₁
  have h₃' : s.hom.hom₃ = c.hom.hom₃ := by
    rw [dualTriangleComparison_hom₃]
    exact h₃
  have hg₁ : g.hom₁ = (DA.eta l).hom := by
    apply G.functor.map_injective
    calc
      G.functor.map g.hom₁ = f.hom₁ := congrArg TriangleMorphism.hom₁ hg
      _ = G.functor.map (DA.eta l).hom := by
        dsimp only [f]
        rw [comp_hom₁, h₁', Category.assoc, Iso.hom_inv_id_triangle_hom₁]
        exact Category.comp_id _
  have hg₃ : g.hom₃ = 𝟙 (DA.obj l) := by
    apply G.functor.map_injective
    calc
      G.functor.map g.hom₃ = f.hom₃ := congrArg TriangleMorphism.hom₃ hg
      _ = G.functor.map (𝟙 (DA.obj l)) := by
        dsimp only [f]
        rw [comp_hom₃, h₃', Iso.hom_inv_id_triangle_hom₃]
        exact (G.functor.map_id _).symm
  have hc := g.comm₃
  rw [hg₁, hg₃] at hc
  exact hc.trans (Category.id_comp _)

end Exact

section Lagr

variable [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The dual-triangle construction on an isomorphism of triangles. -/
def dualTriangleIso (D : Duality C) {T T' : Triangle C} (e : T ≅ T') :
    D.dualTriangle T' ≅ D.dualTriangle T :=
  letI := D.commShift
  D.functor.mapTriangle.mapIso ((triangleOpEquivalence C).functor.mapIso e.op)

theorem dualTriangleIso_hom₁ (D : Duality C) {T T' : Triangle C} (e : T ≅ T') :
    (dualTriangleIso D e).hom.hom₁ = D.map e.hom.hom₃ := rfl

theorem dualTriangleIso_hom₃ (D : Duality C) {T T' : Triangle C} (e : T ≅ T') :
    (dualTriangleIso D e).hom.hom₃ = D.map e.hom.hom₁ := rfl

/-- A lagrangian triangle is isomorphic to its dual, with components the biduality,
the pairing and the identity (as `HS304CategoricalForms.Duality.Form.Lagrangian.selfdualIso`). -/
def lagrangianSelfdualIso {D : Duality C} {a : D.Form} (L : a.Lagrangian) :
    a.lagrangianTriangle L.obj L.inclusion L.connecting ≅
      D.dualTriangle (a.lagrangianTriangle L.obj L.inclusion L.connecting) :=
  Triangle.isoMk _ _ (D.eta L.obj) a.pairing (Iso.refl _) (by
    change L.inclusion ≫ a.pairing.hom =
      (D.eta L.obj).hom ≫ D.map (a.pairing.hom ≫ D.map L.inclusion)
    rw [Duality.map_comp, ← Category.assoc, ← Dual.bidual_naturality D L.inclusion,
      Category.assoc, ← a.symmetric]) (by
    change (a.pairing.hom ≫ D.map L.inclusion) ≫ 𝟙 _ = a.pairing.hom ≫ D.map L.inclusion
    rw [Category.comp_id]) (by
    change L.connecting ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L.obj).hom =
      𝟙 (D.obj L.obj) ≫
        (D.dualTriangle (a.lagrangianTriangle L.obj L.inclusion L.connecting)).mor₃
    exact L.selfdual.trans (Category.id_comp _).symm)

variable (G : ExactDualityFunctor DA DC) [G.functor.Full] [G.functor.Faithful]

/-- The connecting morphism of a reflected lagrangian. -/
def reflectConnecting {a : DA.Form} (L : (G.toDualityFunctor.mapForm a).Lagrangian) (l : A)
    (e : G.functor.obj l ≅ L.obj) : DA.obj l ⟶ l⟦(1 : ℤ)⟧ :=
  letI := G.commShift
  G.functor.preimage ((G.toDualityFunctor.compare l).hom ≫ DC.map e.inv ≫ L.connecting ≫
    (shiftFunctor C (1 : ℤ)).map e.inv ≫ ((G.functor.commShiftIso (1 : ℤ)).app l).inv)

/-- The image of a reflected lagrangian triangle is isomorphic to the given one. -/
def reflectTriangleIso {a : DA.Form} (L : (G.toDualityFunctor.mapForm a).Lagrangian) (l : A)
    (e : G.functor.obj l ≅ L.obj) :
    letI := G.commShift
    G.functor.mapTriangle.obj (a.lagrangianTriangle l (G.functor.preimage (e.hom ≫ L.inclusion))
        (reflectConnecting G L l e)) ≅
      (G.toDualityFunctor.mapForm a).lagrangianTriangle L.obj L.inclusion L.connecting := by
  letI := G.commShift
  refine Triangle.isoMk _ _ e (Iso.refl _)
    (G.toDualityFunctor.compare l ≪≫ Dual.mapIso DC e.symm) ?_ ?_ ?_
  · change G.functor.map (G.functor.preimage (e.hom ≫ L.inclusion)) ≫ 𝟙 _ = e.hom ≫ L.inclusion
    rw [Functor.map_preimage, Category.comp_id]
  · change G.functor.map (a.pairing.hom ≫ DA.map (G.functor.preimage (e.hom ≫ L.inclusion))) ≫
        (G.toDualityFunctor.compare l).hom ≫ DC.map e.inv =
      𝟙 _ ≫ (G.functor.map a.pairing.hom ≫ (G.toDualityFunctor.compare a.obj).hom) ≫
        DC.map L.inclusion
    rw [G.functor.map_comp, Category.assoc, ← Category.assoc (G.functor.map (DA.map _)),
      G.naturality, Functor.map_preimage, Category.id_comp, Category.assoc, Category.assoc,
      ← Duality.map_comp, Iso.inv_hom_id_assoc]
  · change (G.functor.map (reflectConnecting G L l e) ≫
        ((G.functor.commShiftIso (1 : ℤ)).app l).hom) ≫ (shiftFunctor C (1 : ℤ)).map e.hom =
      ((G.toDualityFunctor.compare l).hom ≫ DC.map e.inv) ≫ L.connecting
    rw [reflectConnecting, Functor.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- A lagrangian of an image form whose object is isomorphic to an image reflects to a
lagrangian of the original form. -/
def reflectLagrangian {a : DA.Form} (L : (G.toDualityFunctor.mapForm a).Lagrangian) (l : A)
    (e : G.functor.obj l ≅ L.obj) : a.Lagrangian where
  obj := l
  inclusion := G.functor.preimage (e.hom ≫ L.inclusion)
  connecting := reflectConnecting G L l e
  distinguished :=
    reflect_distinguished G _
      (isomorphic_distinguished _ L.distinguished _ (reflectTriangleIso G L l e))
  selfdual := by
    letI := G.commShift
    let φ := reflectTriangleIso G L l e
    refine reflect_selfdual G a l (G.functor.preimage (e.hom ≫ L.inclusion))
      (reflectConnecting G L l e)
      (φ ≪≫ lagrangianSelfdualIso L ≪≫ dualTriangleIso DC φ) ?_ ?_
    · change e.hom ≫ (DC.eta L.obj).hom ≫ DC.map ((G.toDualityFunctor.compare l).hom ≫
        DC.map e.inv) = G.functor.map (DA.eta l).hom ≫
          (G.toDualityFunctor.compare (DA.obj l)).hom
      rw [G.coherent, Duality.map_comp, ← Category.assoc (DC.eta L.obj).hom,
        ← Dual.bidual_naturality]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    · change (G.toDualityFunctor.compare l ≪≫ Dual.mapIso DC e.symm).hom ≫ 𝟙 _ ≫
        DC.map e.hom = (G.toDualityFunctor.compare l).hom
      simp only [Iso.trans_hom, Dual.mapIso, Iso.symm_hom, Category.id_comp, Category.assoc]
      rw [← Duality.map_comp, Iso.hom_inv_id, Duality.map_id, Category.comp_id]

end Lagr

end Functor

end
end Submission.Obl.hs304_shift_dense_double_relation_reflection
