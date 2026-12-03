-- Adapted from this LOT tree, o242, session x1293 (branch x1197),
-- commit 40c80c9f, Submission/Obl/hs304_translated_pole_localization_data/
-- PullbackDualSquare.lean. The proof below uses the native positive cone
-- convention: its lower second map and both transported signs are changed.
import Submission.Obl.hs304_localization_cone_pullback.UnimodularDiagram
import Submission.Lib.HS304SignatureAlgebra.WittAlgebra

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Lib.HS304SignatureAlgebra (dualBiprodIso)

noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]

variable (D : Duality C) (hD : D.IsExact)
local notation "E" => neighborDuality D hD

/-- The dual of the native lower square, retaining the given positive cone
pairing on the first summand of the upper square. -/
theorem unimodular_dual_lower_distinguished (B : D.Form) {X L M : C}
    (f : X ⟶ B.obj) (a : B.obj ⟶ L)
    (c : D.obj X ⟶ M) (e : M ⟶ X⟦(1 : ℤ)⟧)
    (p : M ⟶ (E).obj L)
    (β : M ≅ (E).obj M)
    (hβ : c ≫ β.hom = -((dualConnectingIso D).hom.app (op X) ≫ (D.map e)⟦(1 : ℤ)⟧'))
    (hLower : Triangle.mk (biprod.lift p e)
      (biprod.desc ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') (-f⟦(1 : ℤ)⟧'))
      (-(((B.pairing.hom ≫ D.map f) ≫ c)⟦(1 : ℤ)⟧')) ∈ distTriang C) :
    Triangle.mk (biprod.lift (B.pairing.hom ≫ D.map f) a)
      (biprod.desc (c ≫ β.hom) (-(((E).eta L).hom ≫ (E).map p)))
      ((E).map ((B.pairing.hom ≫ D.map f) ≫ c) ≫ B.pairing.inv⟦(1 : ℤ)⟧') ∈ distTriang C := by
  letI := D.additive
  letI := (E).additive
  let T := Triangle.mk (biprod.lift p e)
    (biprod.desc ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') (-f⟦(1 : ℤ)⟧'))
    (-(((B.pairing.hom ≫ D.map f) ≫ c)⟦(1 : ℤ)⟧'))
  let e₁ : B.obj ≅ (E).obj (B.obj⟦(1 : ℤ)⟧) :=
    B.pairing ≪≫ (dualConnectingIso D).app (op B.obj)
  let e₂ : D.obj X ⊞ L ≅ (E).obj ((E).obj L ⊞ X⟦(1 : ℤ)⟧) :=
    biprod.braiding _ _ ≪≫
      biprod.mapIso ((-1 : ℤˣ) • (E).eta L)
        ((-1 : ℤˣ) • (dualConnectingIso D).app (op X)) ≪≫
      (dualBiprodIso (D := E) ((E).obj L) (X⟦(1 : ℤ)⟧)).symm
  have hInv : B.pairing.hom ≫ D.map B.pairing.inv = (D.eta B.obj).hom := by
    rw [B.symmetric, Category.assoc, ← D.map_comp, Iso.inv_hom_id, D.map_id, Category.comp_id]
  have hEta : ((E).eta L).hom =
      -((D.eta L).hom ≫ (dualConnectingIso D).hom.app (op (D.obj L))) := rfl
  have h₂l : (biprod.inl : D.obj X ⟶ D.obj X ⊞ L) ≫ e₂.hom =
      -(dualConnectingIso D).hom.app (op X) ≫ (E).map biprod.snd := by
    simp [e₂, dualBiprodIso, biprod.braiding_hom, biprod.lift_eq,
      Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
  have h₂r : (biprod.inr : L ⟶ D.obj X ⊞ L) ≫ e₂.hom =
      -((E).eta L).hom ≫ (E).map biprod.fst := by
    simp [e₂, dualBiprodIso, biprod.braiding_hom, biprod.lift_eq,
      Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
  have h₁l : e₁.hom ≫ (E).map ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') =
      -(a ≫ ((E).eta L).hom) := by
    dsimp only [e₁, Iso.trans_hom]
    rw [Category.assoc]
    change B.pairing.hom ≫ (dualConnectingIso D).hom.app (op B.obj) ≫
      (D.map ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' = _
    have hn : D.map (D.map a ≫ B.pairing.inv) ≫
        (dualConnectingIso D).hom.app (op (D.obj L)) =
        (dualConnectingIso D).hom.app (op B.obj) ≫
          (D.map ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' :=
      (dualConnectingIso D).hom.naturality (D.map a ≫ B.pairing.inv).op
    calc
      _ = B.pairing.hom ≫ D.map (D.map a ≫ B.pairing.inv) ≫
          (dualConnectingIso D).hom.app (op (D.obj L)) := by rw [hn]
      _ = (D.eta B.obj).hom ≫ D.map (D.map a) ≫
          (dualConnectingIso D).hom.app (op (D.obj L)) := by
        rw [D.map_comp]
        simp only [Category.assoc]
        rw [reassoc_of% hInv]
      _ = a ≫ (D.eta L).hom ≫ (dualConnectingIso D).hom.app (op (D.obj L)) := by
        have hη : a ≫ (D.eta L).hom = (D.eta B.obj).hom ≫ D.map (D.map a) :=
          D.bidual.hom.naturality a
        rw [← reassoc_of% hη]
      _ = _ := by simp only [hEta, Preadditive.comp_neg, neg_neg]
  have h₁r : e₁.hom ≫ (E).map (-f⟦(1 : ℤ)⟧') =
      -(B.pairing.hom ≫ D.map f ≫ (dualConnectingIso D).hom.app (op X)) := by
    dsimp only [e₁, Iso.trans_hom]
    rw [Category.assoc]
    change B.pairing.hom ≫ (dualConnectingIso D).hom.app (op B.obj) ≫
      (D.map (-f⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' = _
    have hn := (dualConnectingIso D).hom.naturality f.op
    simp only [Duality.map, op_neg, Functor.map_neg, Preadditive.comp_neg,
      Preadditive.neg_comp, Category.assoc]
    exact congrArg (fun z => -(B.pairing.hom ≫ z)) hn.symm
  refine isomorphic_distinguished _ ((neighborDuality_exact D hD).1 T hLower) _ ?_
  refine Triangle.isoMk _ _ e₁ e₂ (Iso.refl ((E).obj M)) ?_ ?_ ?_
  · change biprod.lift (B.pairing.hom ≫ D.map f) a ≫ e₂.hom =
      e₁.hom ≫ (E).map (biprod.desc ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') (-f⟦(1 : ℤ)⟧'))
    rw [biprod.lift_eq, Preadditive.add_comp]
    simp only [Category.assoc, h₂l, h₂r]
    rw [biprod.desc_eq]
    have hAdd {P Q : C} (r s : P ⟶ Q) : (E).map (r + s) = (E).map r + (E).map s := by
      simp [Duality.map]
    rw [hAdd, Duality.map_comp, Duality.map_comp, Preadditive.comp_add]
    simp only [← Category.assoc e₁.hom, h₁l, h₁r,
      Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc]
    exact add_comm _ _
  · change biprod.desc (c ≫ β.hom) (-(((E).eta L).hom ≫ (E).map p)) ≫ 𝟙 _ =
      e₂.hom ≫ (E).map (biprod.lift p e)
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, reassoc_of% h₂l]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
        Category.comp_id]
      rw [← Duality.map_comp, biprod.lift_snd, hβ]
      rfl
    · rw [biprod.inr_desc_assoc, reassoc_of% h₂r]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
        Category.comp_id]
      rw [← Duality.map_comp, biprod.lift_fst]
  · change ((E).map ((B.pairing.hom ≫ D.map f) ≫ c) ≫ B.pairing.inv⟦(1 : ℤ)⟧') ≫
      e₁.hom⟦(1 : ℤ)⟧' = 𝟙 _ ≫ ((E).dualTriangle T).mor₃
    rw [dualTriangle_mor₃, neighborDuality_connecting]
    simp only [T, Triangle.mk_obj₁, Triangle.mk_mor₃, e₁, Iso.trans_hom,
      Functor.map_comp, Duality.map, op_neg, Functor.map_neg,
      Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, Category.id_comp,
      Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Functor.map_id,
      Category.comp_id]
    have hn : D.map (B.pairing.hom ≫ D.map f ≫ c) ≫
        (dualConnectingIso D).hom.app (op B.obj) =
        (dualConnectingIso D).hom.app (op M) ≫
          (D.map ((B.pairing.hom ≫ D.map f ≫ c)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' :=
      (dualConnectingIso D).hom.naturality (B.pairing.hom ≫ D.map f ≫ c).op
    change (D.map (B.pairing.hom ≫ D.map f ≫ c))⟦(1 : ℤ)⟧' ≫
      ((dualConnectingIso D).hom.app (op B.obj))⟦(1 : ℤ)⟧' =
      ((dualConnectingIso D).hom.app (op M) ≫
        (D.map ((B.pairing.hom ≫ D.map f ≫ c)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧'
    simpa only [Functor.map_comp] using congrArg (shiftFunctor C (1 : ℤ)).map hn

/-- Both squares on the same octahedron give a nonsingular bilinear
completion with the two exact one-sided restrictions. -/
theorem exists_unimodular_bilinear_completion (B : D.Form) {X L M : C}
    (f : X ⟶ B.obj) (a : B.obj ⟶ L)
    (c : D.obj X ⟶ M) (e : M ⟶ X⟦(1 : ℤ)⟧)
    (i : L ⟶ M) (p : M ⟶ (E).obj L) (β : M ≅ (E).obj M)
    (hβ : c ≫ β.hom = -((dualConnectingIso D).hom.app (op X) ≫ (D.map e)⟦(1 : ℤ)⟧'))
    (hUpper : Triangle.mk (biprod.lift (B.pairing.hom ≫ D.map f) a)
      (biprod.desc c (-i)) (e ≫ f⟦(1 : ℤ)⟧') ∈ distTriang C)
    (hLower : Triangle.mk (biprod.lift p e)
      (biprod.desc ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') (-f⟦(1 : ℤ)⟧'))
      (-(((B.pairing.hom ≫ D.map f) ≫ c)⟦(1 : ℤ)⟧')) ∈ distTriang C) :
    ∃ b : M ≅ (E).obj M,
      c ≫ b.hom = c ≫ β.hom ∧
      i ≫ b.hom = ((E).eta L).hom ≫ (E).map p ∧
      e ≫ f⟦(1 : ℤ)⟧' = b.hom ≫
        ((E).map ((B.pairing.hom ≫ D.map f) ≫ c) ≫ B.pairing.inv⟦(1 : ℤ)⟧') := by
  let U := Triangle.mk (biprod.lift (B.pairing.hom ≫ D.map f) a)
    (biprod.desc c (-i)) (e ≫ f⟦(1 : ℤ)⟧')
  let V := Triangle.mk (biprod.lift (B.pairing.hom ≫ D.map f) a)
    (biprod.desc (c ≫ β.hom) (-(((E).eta L).hom ≫ (E).map p)))
    ((E).map ((B.pairing.hom ≫ D.map f) ≫ c) ≫ B.pairing.inv⟦(1 : ℤ)⟧')
  have hV : V ∈ distTriang C :=
    unimodular_dual_lower_distinguished D hD B f a c e p β hβ hLower
  let t := isoTriangleOfIso₁₂ U V hUpper hV (Iso.refl _) (Iso.refl _) (by simp [U, V])
  let b : M ≅ (E).obj M := Triangle.π₃.mapIso t
  have hc : c ≫ b.hom = c ≫ β.hom := by
    have hh := congrArg ((biprod.inl : D.obj X ⟶ D.obj X ⊞ L) ≫ ·) t.hom.comm₂
    simpa only [U, V, b, Triangle.mk_mor₂, t, isoTriangleOfIso₁₂_hom_hom₂,
      Functor.mapIso_hom, Triangle.π₃, Iso.refl_hom, Category.id_comp,
      biprod.inl_desc_assoc, biprod.inl_desc] using hh
  have hi : i ≫ b.hom = ((E).eta L).hom ≫ (E).map p := by
    have hh := congrArg ((biprod.inr : L ⟶ D.obj X ⊞ L) ≫ ·) t.hom.comm₂
    have hn : -(i ≫ b.hom) = -(((E).eta L).hom ≫ (E).map p) := by
      simpa only [U, V, b, Triangle.mk_mor₂, t, isoTriangleOfIso₁₂_hom_hom₂,
        Functor.mapIso_hom, Triangle.π₃, Iso.refl_hom, Category.id_comp,
        biprod.inr_desc_assoc, biprod.inr_desc, Preadditive.neg_comp] using hh
    exact neg_inj.mp hn
  refine ⟨b, hc, hi, ?_⟩
  have hh := t.hom.comm₃
  have hId : t.hom.hom₁ = 𝟙 B.obj := by
    simp only [t, isoTriangleOfIso₁₂_hom_hom₁, Iso.refl_hom]
    rfl
  change (e ≫ f⟦(1 : ℤ)⟧') ≫ t.hom.hom₁⟦(1 : ℤ)⟧' = b.hom ≫
    ((E).map ((B.pairing.hom ≫ D.map f) ≫ c) ≫ B.pairing.inv⟦(1 : ℤ)⟧') at hh
  rw [hId, CategoryTheory.Functor.map_id, Category.comp_id] at hh
  exact hh

end
end Submission.Obl.hs304_localization_cone_pullback
