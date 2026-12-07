-- Adapted from this LOT tree, o242, session x1293 (branch x1197),
-- commit 505d3197, Submission/Obl/hs304_translated_pole_localization_data/
-- PullbackNilpotent.lean. This version uses the positive native cone pairing,
-- the endpoint +(q Df c), and its literal native duality throughout.
import Submission.Obl.hs304_localization_cone_pullback.UnimodularBilinear
import Submission.Obl.hs304_contractible_open_witt_surjectivity.NilpotentCorrection
import Submission.Lib.HS304CategoricalForms.CategoricalOrthogonality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Lib.HS304SignatureAlgebra (duality_map_add duality_map_neg duality_map_zero)

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
variable (D : Duality C) (hD : D.IsExact)
local notation "E" => neighborDuality D hD

/-- The last square of the positive HC comparison is its right endpoint. -/
theorem unimodular_completion_right_endpoint (B : D.Form) {X M : C}
    (f : X ⟶ B.obj) (c : D.obj X ⟶ M) (e : M ⟶ X⟦(1 : ℤ)⟧)
    (b : M ≅ (E).obj M)
    (hlast : e ≫ f⟦(1 : ℤ)⟧' = b.hom ≫
      ((E).map ((B.pairing.hom ≫ D.map f) ≫ c) ≫ B.pairing.inv⟦(1 : ℤ)⟧')) :
    b.hom ≫ (E).map (B.pairing.hom ≫ D.map f ≫ c) =
      e ≫ f⟦(1 : ℤ)⟧' ≫ B.pairing.hom⟦(1 : ℤ)⟧' := by
  let γ := (shiftFunctor C (1 : ℤ)).mapIso B.pairing
  have hn : e ≫ f⟦(1 : ℤ)⟧' =
      (b.hom ≫ (E).map (B.pairing.hom ≫ D.map f ≫ c)) ≫ γ.inv := by
    simpa only [γ, Functor.mapIso_inv, Category.assoc] using hlast
  have hh := (Iso.eq_comp_inv γ).mp hn
  simpa only [γ, Functor.mapIso_hom, Category.assoc] using hh.symm

/-- The cone pairing itself has the required endpoint square. -/
theorem unimodular_cone_endpoint (B : D.Form) {X : C}
    (f : X ⟶ B.obj) (A : (E).Form)
    (c : D.obj X ⟶ A.obj) (e : A.obj ⟶ X⟦(1 : ℤ)⟧)
    (hA : A.pairing.hom ≫ (E).map c = e ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧') :
    A.pairing.hom ≫ (E).map (B.pairing.hom ≫ D.map f ≫ c) =
      e ≫ f⟦(1 : ℤ)⟧' ≫ B.pairing.hom⟦(1 : ℤ)⟧' := by
  have hg : (D.eta X).hom ≫ D.map (B.pairing.hom ≫ D.map f) = f ≫ B.pairing.hom := by
    have hn : f ≫ (D.eta B.obj).hom = (D.eta X).hom ≫ D.map (D.map f) :=
      D.bidual.hom.naturality f
    rw [D.map_comp, ← Category.assoc, ← hn, Category.assoc, ← B.symmetric]
  rw [show B.pairing.hom ≫ D.map f ≫ c = (B.pairing.hom ≫ D.map f) ≫ c from
    (Category.assoc _ _ _).symm, Duality.map_comp, ← Category.assoc, hA]
  change (e ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧') ≫
    (D.map (B.pairing.hom ≫ D.map f))⟦(1 : ℤ)⟧' = _
  rw [Category.assoc, ← Functor.map_comp, hg, Functor.map_comp]

/-- The comparison retains the transposed endpoint as well. -/
theorem unimodular_completion_endpoint (B : D.Form) {X : C}
    (f : X ⟶ B.obj) (A : (E).Form)
    (c : D.obj X ⟶ A.obj) (e : A.obj ⟶ X⟦(1 : ℤ)⟧)
    (hA : A.pairing.hom ≫ (E).map c = e ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧')
    (b : A.obj ≅ (E).obj A.obj) (hc : c ≫ b.hom = c ≫ A.pairing.hom) :
    (B.pairing.hom ≫ D.map f ≫ c) ≫ b.hom =
      ((E).eta B.obj).hom ≫ (E).map
        (e ≫ f⟦(1 : ℤ)⟧' ≫ B.pairing.hom⟦(1 : ℤ)⟧') := by
  have he := unimodular_cone_endpoint D hD B f A c e hA
  have ht := (parentDuality E).transpose_left_square
    (B.pairing.hom ≫ D.map f ≫ c)
    (e ≫ f⟦(1 : ℤ)⟧' ≫ B.pairing.hom⟦(1 : ℤ)⟧') A.pairing.hom he
  change (B.pairing.hom ≫ D.map f ≫ c) ≫
    (((E).eta A.obj).hom ≫ (E).map A.pairing.hom) =
      ((E).eta B.obj).hom ≫ (E).map
        (e ≫ f⟦(1 : ℤ)⟧' ≫ B.pairing.hom⟦(1 : ℤ)⟧') at ht
  rw [← A.symmetric] at ht
  simpa only [Category.assoc, hc] using ht

/-- The other triangle in nilpotent correction is a rotated dual of the
same upper square. The endpoint is positive; the last arrow is negative. -/
theorem unimodular_completion_second_triangle (B : D.Form) {X L M : C}
    (f : X ⟶ B.obj) (a : B.obj ⟶ L)
    (c : D.obj X ⟶ M) (e : M ⟶ X⟦(1 : ℤ)⟧) (i : L ⟶ M)
    (b : M ≅ (E).obj M)
    (hcb : c ≫ b.hom = -((dualConnectingIso D).hom.app (op X) ≫ (D.map e)⟦(1 : ℤ)⟧'))
    (hUpper : Triangle.mk (biprod.lift (B.pairing.hom ≫ D.map f) a)
      (biprod.desc c (-i)) (e ≫ f⟦(1 : ℤ)⟧') ∈ distTriang C) :
    Triangle.mk (B.pairing.hom ≫ D.map f ≫ c)
      (b.hom ≫ (E).map (biprod.desc c (-i)))
      (-((E).map (biprod.lift (B.pairing.hom ≫ D.map f) a) ≫
        B.pairing.inv⟦(1 : ℤ)⟧')) ∈ distTriang C := by
  letI := D.additive
  let U := Triangle.mk (biprod.lift (B.pairing.hom ≫ D.map f) a)
    (biprod.desc c (-i)) (e ≫ f⟦(1 : ℤ)⟧')
  apply (Pretriangulated.rotate_distinguished_triangle _).mpr
  refine isomorphic_distinguished _ ((neighborDuality_exact D hD).1 U hUpper) _ ?_
  refine Triangle.isoMk _ _ b (Iso.refl _)
    ((-1 : ℤˣ) • (shiftFunctor C (1 : ℤ)).mapIso B.pairing) ?_ ?_ ?_
  · change (b.hom ≫ (E).map (biprod.desc c (-i))) ≫ 𝟙 _ =
      b.hom ≫ (E).map (biprod.desc c (-i))
    simp only [Category.comp_id]
  · simp only [Preadditive.smul_iso_hom, Functor.mapIso_hom, Units.neg_smul, one_smul]
    change (-((E).map (biprod.lift (B.pairing.hom ≫ D.map f) a) ≫
        B.pairing.inv⟦(1 : ℤ)⟧')) ≫ (-B.pairing.hom⟦(1 : ℤ)⟧') =
      𝟙 _ ≫ (E).map (biprod.lift (B.pairing.hom ≫ D.map f) a)
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
      Category.id_comp, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  · rw [dualTriangle_mor₃, neighborDuality_connecting]
    simp only [Triangle.rotate_mor₃, Triangle.mk_mor₁, Functor.map_neg,
      Preadditive.smul_iso_hom, Functor.mapIso_hom, Units.neg_smul, one_smul,
      Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, U,
      Triangle.mk_obj₁, Triangle.mk_mor₃, ← Functor.map_comp, Category.assoc]
    have hh : B.pairing.hom ≫ D.map f ≫ c ≫ b.hom =
        -(B.pairing.hom ≫ D.map f ≫ (dualConnectingIso D).hom.app (op X) ≫
          (D.map e)⟦(1 : ℤ)⟧') := by
      rw [hcb]
      simp only [Preadditive.comp_neg]
    rw [hh]
    simp only [Functor.map_neg, Preadditive.neg_comp, neg_neg, Duality.map_comp,
      Functor.map_comp, Category.assoc]
    have hn : D.map f ≫ (dualConnectingIso D).hom.app (op X) =
        (dualConnectingIso D).hom.app (op B.obj) ≫
          (D.map (f⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' :=
      (dualConnectingIso D).hom.naturality f.op
    have ht := congrArg (shiftFunctor C (1 : ℤ)).map hn
    simp only [Functor.map_comp] at ht
    change B.pairing.hom⟦(1 : ℤ)⟧' ≫ (D.map f)⟦(1 : ℤ)⟧' ≫
        ((dualConnectingIso D).hom.app (op X))⟦(1 : ℤ)⟧' ≫
        ((D.map e)⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' =
      B.pairing.hom⟦(1 : ℤ)⟧' ≫
        ((dualConnectingIso D).hom.app (op B.obj))⟦(1 : ℤ)⟧' ≫
        ((D.map (f⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫
        ((D.map e)⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧'
    rw [← reassoc_of% ht]

/-- One-sided restrictions of the bilinear comparison make its pullback
along the upper middle map symmetric. -/
theorem symmetric_pullback_of_left_restrictions (D' : Duality C) {P L : C}
    (A : D'.Form) (c : P ⟶ A.obj) (i : L ⟶ A.obj)
    (p : A.obj ⟶ D'.obj L) (b : A.obj ≅ D'.obj A.obj)
    (hc : c ≫ b.hom = c ≫ A.pairing.hom)
    (hi : i ≫ b.hom = (D'.eta L).hom ≫ D'.map p)
    (hci : c ≫ A.pairing.hom ≫ D'.map i = c ≫ p)
    (hip : i ≫ p = 0) :
    biprod.desc c (-i) ≫ b.hom ≫ D'.map (biprod.desc c (-i)) =
      (D'.eta (P ⊞ L)).hom ≫ D'.map
        (biprod.desc c (-i) ≫ b.hom ≫ D'.map (biprod.desc c (-i))) := by
  letI := D'.additive
  have hic : i ≫ A.pairing.hom ≫ D'.map c =
      (D'.eta L).hom ≫ D'.map (c ≫ p) := by
    have ht := (parentForm D' A).cross_transpose c i
    change i ≫ A.pairing.hom ≫ D'.map c =
      (D'.eta L).hom ≫ D'.map (c ≫ A.pairing.hom ≫ D'.map i) at ht
    rw [hci] at ht
    exact ht
  have hibc : i ≫ b.hom ≫ D'.map c = i ≫ A.pairing.hom ≫ D'.map c := by
    rw [← Category.assoc, hi, Category.assoc, ← D'.map_comp]
    exact hic.symm
  have hibi : i ≫ b.hom ≫ D'.map i = 0 := by
    rw [← Category.assoc, hi, Category.assoc, ← D'.map_comp, hip, duality_map_zero, comp_zero]
  let u := biprod.desc c (-i)
  let j : P ⊞ L ⟶ A.obj := biprod.snd ≫ i
  have heq : u ≫ b.hom ≫ D'.map u =
      u ≫ A.pairing.hom ≫ D'.map u - j ≫ A.pairing.hom ≫ D'.map j := by
    simp only [u, j, biprod.desc_eq, duality_map_add, duality_map_neg, D'.map_comp,
      Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_neg,
      Preadditive.neg_comp, Category.assoc, reassoc_of% hc, reassoc_of% hibc,
      reassoc_of% hibi, zero_comp, comp_zero]
    abel
  have hu : u ≫ A.pairing.hom ≫ D'.map u =
      (D'.eta (P ⊞ L)).hom ≫ D'.map (u ≫ A.pairing.hom ≫ D'.map u) :=
    (parentForm D' A).cross_transpose u u
  have hj : j ≫ A.pairing.hom ≫ D'.map j =
      (D'.eta (P ⊞ L)).hom ≫ D'.map (j ≫ A.pairing.hom ≫ D'.map j) :=
    (parentForm D' A).cross_transpose j j
  change u ≫ b.hom ≫ D'.map u = _
  rw [heq]
  simpa only [Duality.map, op_sub, Functor.map_sub, Preadditive.comp_sub] using
    congrArg₂ HSub.hSub hu hj

/-- The native positive bilinear completion has nilpotent normalized
transpose error, by the accepted two-triangle nilpotent correction theorem. -/
theorem unimodular_completion_transpose_error_nilpotent
    (B : D.Form) {X L : C} (f : X ⟶ B.obj) (a : B.obj ⟶ L)
    (A : (E).Form) (c : D.obj X ⟶ A.obj) (e : A.obj ⟶ X⟦(1 : ℤ)⟧)
    (hA : A.pairing.hom ≫ (E).map c = e ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧')
    (i : L ⟶ A.obj) (p : A.obj ⟶ (E).obj L) (b : A.obj ≅ (E).obj A.obj)
    (hc : c ≫ b.hom = c ≫ A.pairing.hom)
    (hi : i ≫ b.hom = ((E).eta L).hom ≫ (E).map p)
    (w : L ⟶ X⟦(1 : ℤ)⟧) (hie : i ≫ e = w)
    (hcp : c ≫ p = -((dualConnectingIso D).hom.app (op X) ≫ (D.map w)⟦(1 : ℤ)⟧'))
    (hip : i ≫ p = 0)
    (hUpper : Triangle.mk (biprod.lift (B.pairing.hom ≫ D.map f) a)
      (biprod.desc c (-i)) (e ≫ f⟦(1 : ℤ)⟧') ∈ distTriang C)
    (hlast : e ≫ f⟦(1 : ℤ)⟧' = b.hom ≫
      ((E).map ((B.pairing.hom ≫ D.map f) ≫ c) ≫ B.pairing.inv⟦(1 : ℤ)⟧')) :
    IsNilpotent (R := End A.obj)
      ((((E).eta A.obj).hom ≫ (E).map b.hom - b.hom) ≫ b.inv) := by
  letI := D.additive
  letI := (E).additive
  have hβ := positiveCone_leftSquare D hD A c e hA
  have hci : c ≫ A.pairing.hom ≫ (E).map i = c ≫ p := by
    rw [← Category.assoc, hβ, Preadditive.neg_comp, Category.assoc]
    change -((dualConnectingIso D).hom.app (op X) ≫
      (D.map e)⟦(1 : ℤ)⟧' ≫ (D.map i)⟦(1 : ℤ)⟧') = _
    rw [← Functor.map_comp, ← D.map_comp, hie, hcp]
  have hP := symmetric_pullback_of_left_restrictions (E) A c i p b hc hi hci hip
  have hcb : c ≫ b.hom = -((dualConnectingIso D).hom.app (op X) ≫ (D.map e)⟦(1 : ℤ)⟧') :=
    hc.trans hβ
  have hS := unimodular_completion_second_triangle D hD B f a c e i b hcb hUpper
  have ha := unimodular_completion_endpoint D hD B f A c e hA b hc
  have he := unimodular_completion_right_endpoint D hD B f c e b hlast
  let γ : B.obj⟦(1 : ℤ)⟧ ≅ (E).obj B.obj := (shiftFunctor C (1 : ℤ)).mapIso B.pairing
  have herror : (B.pairing.hom ≫ D.map f ≫ c) ≫
      (((E).eta A.obj).hom ≫ (E).map b.hom - b.hom) = 0 := by
    rw [Preadditive.comp_sub]
    have ht := (parentDuality E).transpose_left_square
      (B.pairing.hom ≫ D.map f ≫ c)
      (e ≫ f⟦(1 : ℤ)⟧' ≫ B.pairing.hom⟦(1 : ℤ)⟧') b.hom he
    change (B.pairing.hom ≫ D.map f ≫ c) ≫
      (((E).eta A.obj).hom ≫ (E).map b.hom) =
        ((E).eta B.obj).hom ≫ (E).map
          (e ≫ f⟦(1 : ℤ)⟧' ≫ B.pairing.hom⟦(1 : ℤ)⟧') at ht
    rw [ht, ha, sub_self]
  exact Submission.Obl.hs304_contractible_open_witt_surjectivity.transpose_error_nilpotent
    (parentDuality E) (biprod.desc c (-i)) (e ≫ f⟦(1 : ℤ)⟧')
    (biprod.lift (B.pairing.hom ≫ D.map f) a) (B.pairing.hom ≫ D.map f ≫ c)
    b γ (-((E).map (biprod.lift (B.pairing.hom ≫ D.map f) a) ≫ B.pairing.inv⟦(1 : ℤ)⟧'))
    hUpper hS hP herror (by
      change b.hom ≫ (E).map (B.pairing.hom ≫ D.map f ≫ c) =
        (e ≫ f⟦(1 : ℤ)⟧') ≫ γ.hom
      simpa only [γ, Functor.mapIso_hom, Category.assoc] using he)

end Submission.Obl.hs304_localization_cone_pullback
