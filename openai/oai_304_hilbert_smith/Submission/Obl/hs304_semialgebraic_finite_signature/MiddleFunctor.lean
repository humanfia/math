import Submission.Lib.HS304SheafWitt.Forms
import Submission.Obl.hs304_semialgebraic_finite_signature.RealMiddle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_semialgebraic_finite_signature

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

private theorem moduleHom_neg_apply {A B : ModuleCat.{0} ℝ}
    (f : A ⟶ B) (x : A) : (-f) x = -f x := rfl

private theorem moduleHom_add_apply {A B : ModuleCat.{0} ℝ}
    (f g : A ⟶ B) (x : A) : (f + g) x = f x + g x := rfl

/-- Partial middle-cohomology duality. The homological functor is defined
on all objects, but finiteness and perfect duality are needed only on a
duality-stable collection. This fits the actual stalk functor on one common
generic ball without imposing any condition outside that collection. -/
structure MiddleDualityData (D : Duality C) (H : C ⥤ ModuleCat.{0} ℝ)
    (P : ObjectProperty C) where
  finite : ∀ A : C, P A → Module.Finite ℝ (H.obj A)
  dual_stable : ∀ A : C, P A → P (D.obj A)
  compare : ∀ (A : C), P A → H.obj (D.obj A) ≃ₗ[ℝ] Module.Dual ℝ (H.obj A)
  natural : ∀ (A B : C) (hA : P A) (hB : P B) (f : A ⟶ B)
      (w : H.obj (D.obj B)) (x : H.obj A),
    compare A hA ((H.map (D.map f)) w) x = compare B hB w ((H.map f) x)
  coherent : ∀ (A : C) (hA : P A) (x : H.obj A) (w : H.obj (D.obj A)),
    compare (D.obj A) (dual_stable A hA) ((H.map (D.eta A).hom) x) w =
      compare A hA w x

namespace MiddleDualityData

variable {D : Duality C} {H : C ⥤ ModuleCat.{0} ℝ} {P : ObjectProperty C}
  (M : MiddleDualityData D H P)

/-- Apply middle cohomology to the actual pairing, then the perfect
duality comparison. -/
def pairing (A : D.Form) (hA : P A.obj) : LinearMap.BilinForm ℝ (H.obj A.obj) :=
  (M.compare A.obj hA).toLinearMap.comp (H.map A.pairing.hom).hom

theorem pairing_apply (A : D.Form) (hA : P A.obj) (x y : H.obj A.obj) :
    M.pairing A hA x y = M.compare A.obj hA ((H.map A.pairing.hom) x) y := rfl

theorem pairing_symmetric (A : D.Form) (hA : P A.obj) :
    (M.pairing A hA).IsSymm := by
  constructor
  intro x y
  have hs := congrArg (fun f => (H.map f) x) A.symmetric
  simp only [Functor.map_comp, ModuleCat.comp_apply] at hs
  change M.compare A.obj hA ((H.map A.pairing.hom) x) y =
    M.compare A.obj hA ((H.map A.pairing.hom) y) x
  rw [hs, M.natural A.obj (D.obj A.obj) hA (M.dual_stable A.obj hA)]
  exact M.coherent A.obj hA x ((H.map A.pairing.hom) y)

def pairingEquiv (A : D.Form) (hA : P A.obj) :
    H.obj A.obj ≃ₗ[ℝ] Module.Dual ℝ (H.obj A.obj) :=
  (H.mapIso A.pairing).toLinearEquiv.trans (M.compare A.obj hA)

theorem pairing_nondegenerate (A : D.Form) (hA : P A.obj) :
    (M.pairing A hA).Nondegenerate := by
  have hleft (x : H.obj A.obj) (hx : ∀ y, M.pairing A hA x y = 0) : x = 0 := by
    apply (M.pairingEquiv A hA).injective
    rw [map_zero]
    apply LinearMap.ext
    exact hx
  refine ⟨hleft, ?_⟩
  intro y hy
  apply hleft
  intro x
  rw [(M.pairing_symmetric A hA).eq]
  exact hy x

theorem pairing_isometry
    (A B : D.Form) (hA : P A.obj) (hB : P B.obj) (e : A.Isometry B)
    (x y : H.obj A.obj) :
    M.pairing B hB ((H.map e.iso.hom) x) ((H.map e.iso.hom) y) =
      M.pairing A hA x y := by
  have he := congrArg (fun f => (H.map f) x) e.preserves
  simp only [Functor.map_comp, ModuleCat.comp_apply] at he
  change M.compare B.obj hB ((H.map B.pairing.hom) ((H.map e.iso.hom) x))
      ((H.map e.iso.hom) y) = M.compare A.obj hA ((H.map A.pairing.hom) x) y
  rw [← M.natural A.obj B.obj hA hB e.iso.hom, he]

def signature (A : D.Form) (hA : P A.obj) : ℤ := realSignature (M.pairing A hA)

theorem signature_isometry
    (A B : D.Form) (hA : P A.obj) (hB : P B.obj) (e : A.Isometry B) :
    M.signature A hA = M.signature B hB :=
  realSignature_isometry (H.mapIso e.iso).toLinearEquiv (M.pairing_isometry A B hA hB e)

theorem signature_line (A : D.Form) (hA : P A.obj)
    (hd : Module.finrank ℝ (H.obj A.obj) = 1) :
    M.signature A hA = 1 ∨ M.signature A hA = -1 := by
  let := M.finite A.obj hA
  exact realSignature_eq_one_or_neg_one (M.pairing A hA)
    (M.pairing_symmetric A hA) (M.pairing_nondegenerate A hA) hd

section Additive

variable [H.Additive]

theorem signature_opposite
    (A B : D.Form) (hA : P A.obj) (hB : P B.obj) (e : A.IsOpposite B) :
    M.signature A hA + M.signature B hB = 0 := by
  obtain ⟨f, hf⟩ := e
  apply realSignature_opposite (H.mapIso f).toLinearEquiv
  intro x y
  have he := congrArg (fun g => (H.map g) x) hf
  simp only [Functor.map_comp, Functor.map_neg, ModuleCat.comp_apply,
    moduleHom_neg_apply] at he
  change M.compare B.obj hB ((H.map B.pairing.hom) ((H.map f.hom) x))
    ((H.map f.hom) y) = -M.compare A.obj hA ((H.map A.pairing.hom) x) y
  rw [← M.natural A.obj B.obj hA hB f.hom, he, map_neg, LinearMap.neg_apply]

variable [HasBinaryBiproducts C]

local instance : PreservesBinaryBiproducts H :=
  preservesBinaryBiproducts_of_preservesBiproducts H

def moduleProductEquiv (A B : C) : H.obj (A ⊞ B) ≃ₗ[ℝ] (H.obj A × H.obj B) :=
  (H.mapBiprod A B ≪≫ ModuleCat.biprodIsoProd (H.obj A) (H.obj B)).toLinearEquiv

omit [HasShift C ℤ] in
theorem moduleProductEquiv_fst (A B : C) (x : H.obj (A ⊞ B)) :
    (moduleProductEquiv (H := H) A B x).1 = (H.map biprod.fst) x := by
  have hfst : (ModuleCat.biprodIsoProd (H.obj A) (H.obj B)).hom ≫
      ModuleCat.ofHom (LinearMap.fst ℝ (H.obj A) (H.obj B)) = biprod.fst := by
    have hi := congrArg (fun t => (ModuleCat.biprodIsoProd (H.obj A) (H.obj B)).hom ≫ t)
      (ModuleCat.biprodIsoProd_inv_comp_fst (H.obj A) (H.obj B))
    simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using hi.symm
  have hm : (H.mapBiprod A B ≪≫ ModuleCat.biprodIsoProd (H.obj A) (H.obj B)).hom ≫
      ModuleCat.ofHom (LinearMap.fst ℝ (H.obj A) (H.obj B)) = H.map biprod.fst := by
    simp only [Iso.trans_hom, Category.assoc, hfst, Functor.mapBiprod_hom,
      biprod.lift_fst]
  exact congrArg (fun f => f x) hm

omit [HasShift C ℤ] in
theorem moduleProductEquiv_snd (A B : C) (x : H.obj (A ⊞ B)) :
    (moduleProductEquiv (H := H) A B x).2 = (H.map biprod.snd) x := by
  have hsnd : (ModuleCat.biprodIsoProd (H.obj A) (H.obj B)).hom ≫
      ModuleCat.ofHom (LinearMap.snd ℝ (H.obj A) (H.obj B)) = biprod.snd := by
    have hi := congrArg (fun t => (ModuleCat.biprodIsoProd (H.obj A) (H.obj B)).hom ≫ t)
      (ModuleCat.biprodIsoProd_inv_comp_snd (H.obj A) (H.obj B))
    simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using hi.symm
  have hm : (H.mapBiprod A B ≪≫ ModuleCat.biprodIsoProd (H.obj A) (H.obj B)).hom ≫
      ModuleCat.ofHom (LinearMap.snd ℝ (H.obj A) (H.obj B)) = H.map biprod.snd := by
    simp only [Iso.trans_hom, Category.assoc, hsnd, Functor.mapBiprod_hom,
      biprod.lift_snd]
  exact congrArg (fun f => f x) hm

theorem pairing_orthogonal
    (A B E : D.Form) (hA : P A.obj) (hB : P B.obj) (hE : P E.obj)
    (h : A.IsOrthogonalSum B E) :
    ∃ e : H.obj E.obj ≃ₗ[ℝ] (H.obj A.obj × H.obj B.obj),
      ∀ x y, pairingProd (M.pairing A hA) (M.pairing B hB) (e x) (e y) =
        M.pairing E hE x y := by
  obtain ⟨f, hf⟩ := h
  let a : E.obj ⟶ A.obj := f.hom ≫ biprod.fst
  let b : E.obj ⟶ B.obj := f.hom ≫ biprod.snd
  have hq : E.pairing.hom = a ≫ A.pairing.hom ≫ D.map a +
      b ≫ B.pairing.hom ≫ D.map b := by
    symm
    simpa only [a, b, D.map_comp, Preadditive.comp_add, Preadditive.add_comp,
      Category.assoc] using hf
  let e := (H.mapIso f).toLinearEquiv.trans (moduleProductEquiv (H := H) A.obj B.obj)
  have ha (x : H.obj E.obj) : (e x).1 = (H.map a) x := by
    change (moduleProductEquiv (H := H) A.obj B.obj ((H.map f.hom) x)).1 = _
    rw [moduleProductEquiv_fst, H.map_comp]
    rfl
  have hb (x : H.obj E.obj) : (e x).2 = (H.map b) x := by
    change (moduleProductEquiv (H := H) A.obj B.obj ((H.map f.hom) x)).2 = _
    rw [moduleProductEquiv_snd, H.map_comp]
    rfl
  refine ⟨e, ?_⟩
  intro x y
  rw [pairingProd_apply, ha, ha, hb, hb]
  symm
  simp only [pairing_apply, hq, H.map_add, H.map_comp, moduleHom_add_apply,
    ModuleCat.comp_apply, map_add, LinearMap.add_apply,
    M.natural E.obj A.obj hE hA a, M.natural E.obj B.obj hE hB b]

theorem signature_orthogonal
    (A B E : D.Form) (hA : P A.obj) (hB : P B.obj) (hE : P E.obj)
    (h : A.IsOrthogonalSum B E) : M.signature E hE = M.signature A hA + M.signature B hB := by
  let := M.finite A.obj hA
  let := M.finite B.obj hB
  obtain ⟨e, he⟩ := M.pairing_orthogonal A B E hA hB hE h
  exact (realSignature_isometry e he).trans
    (realSignature_pairingProd (M.pairing A hA) (M.pairing B hB)
      (M.pairing_symmetric A hA) (M.pairing_nondegenerate A hA)
      (M.pairing_symmetric B hB) (M.pairing_nondegenerate B hB))

end Additive

section Homological

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [H.IsHomological]

/-- Exactness of a distinguished lagrangian triangle becomes the exact
adjoint row on ordinary middle cohomology. -/
theorem lagrangian_exact (A : D.Form) (hA : P A.obj)
    (L : A.Lagrangian) (hL : P L.obj) :
    Function.Exact (H.map L.inclusion).hom
      (pairingAdjoint (M.pairing A hA) (H.map L.inclusion).hom) := by
  have he := H.map_distinguished_exact _ L.distinguished
  have hf := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he
  change Function.Exact (H.map L.inclusion).hom
    (H.map (A.pairing.hom ≫ D.map L.inclusion)).hom at hf
  intro x
  rw [← hf x]
  constructor
  · intro hx
    apply (M.compare L.obj hL).injective
    rw [map_zero]
    apply LinearMap.ext
    intro l
    change M.compare L.obj hL
      ((H.map (A.pairing.hom ≫ D.map L.inclusion)) x) l = 0
    rw [H.map_comp, ModuleCat.comp_apply, M.natural L.obj A.obj hL hA]
    exact congrArg (fun φ : Module.Dual ℝ (H.obj L.obj) => φ l) hx
  · intro hx
    apply LinearMap.ext
    intro l
    change M.compare A.obj hA ((H.map A.pairing.hom) x) ((H.map L.inclusion) l) = 0
    rw [← M.natural L.obj A.obj hL hA]
    have heq : (H.map (D.map L.inclusion)) ((H.map A.pairing.hom) x) = 0 := by
      simpa only [Functor.map_comp, ModuleCat.comp_apply] using hx
    rw [heq, map_zero, LinearMap.zero_apply]

theorem signature_neutral (A : D.Form) (hA : P A.obj)
    (L : A.Lagrangian) (hL : P L.obj) : M.signature A hA = 0 := by
  let := M.finite A.obj hA
  exact realSignature_eq_zero_of_exact_pairingAdjoint (M.pairing A hA)
    (M.pairing_symmetric A hA) (M.pairing_nondegenerate A hA)
    (H.map L.inclusion).hom (M.lagrangian_exact A hA L hL)

end Homological

end MiddleDualityData

end

end Submission.Obl.hs304_semialgebraic_finite_signature
