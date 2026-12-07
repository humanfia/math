-- Adapted from: here:o218
-- Exact translated dualities and functors developed by session x0781, commits 828c5b3 and 5ee4cc1.
import Mathlib
import Submission.Lib.HS304SheafWitt.Forms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304TranslatedDuality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite Opposite
open scoped ZeroObject

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

/-- The unsigned commutation of a shift with the other shifts. -/
@[instance_reducible] def shiftCommShift (k : ℤ) : (shiftFunctor C k).CommShift ℤ where
  commShiftIso n := shiftFunctorComm C n k
  commShiftIso_zero := by
    ext X
    rw [shiftFunctorComm_eq C 0 k k (zero_add k)]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      shiftFunctorAdd'_zero_add_inv_app, shiftFunctorAdd'_add_zero_hom_app,
      Functor.CommShift.isoZero_hom_app]
  commShiftIso_add a b := by
    ext X
    simp only [Functor.CommShift.isoAdd_hom_app]
    rw [← shiftFunctorComm_symm C k (a + b),
      ← shiftFunctorComm_symm C k a, ← shiftFunctorComm_symm C k b]
    simp only [Iso.symm_hom]
    apply (cancel_mono ((shiftFunctorAdd C a b).hom.app (X⟦k⟧))).mp
    have h := congrArg
      (fun f => (shiftFunctorComm C k (a + b)).inv.app X ≫ f ≫
        (shiftFunctorComm C k b).inv.app (X⟦a⟧) ≫
        (shiftFunctor C b).map ((shiftFunctorComm C k a).inv.app X))
      (shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app
        (C := C) k a b X)
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app] at h
    simpa using h.symm

section Signs

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  {B : Type*} [Category* B] [HasShift B ℤ] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive]

/-- Twist a shift comparison by the sign character of the integers. -/
@[instance_reducible] def signCommShift (F : C ⥤ B) [F.CommShift ℤ] [F.Additive] : F.CommShift ℤ where
  commShiftIso n := n.negOnePow • F.commShiftIso n
  commShiftIso_zero := by
    ext X
    change (0 : ℤ).negOnePow • (F.commShiftIso 0).hom.app X = _
    simp only [Int.negOnePow_zero, one_smul, F.commShiftIso_zero]
  commShiftIso_add a b := by
    ext X
    simp only [Int.negOnePow_add, Preadditive.smul_iso_hom, NatTrans.app_units_zsmul,
      Functor.CommShift.isoAdd_hom_app, Functor.map_units_smul,
      Linear.comp_units_smul, Linear.units_smul_comp, smul_smul,
      F.commShiftIso_add]

/-- The signed shift comparison used by exact translation. -/
@[instance_reducible] def signedShiftCommShift : (shiftFunctor C (1 : ℤ)).CommShift ℤ := by
  letI := shiftCommShift (C := C) 1
  exact signCommShift (shiftFunctor C (1 : ℤ))

end Signs

section ExactShift

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [HasZeroObject C] [Pretriangulated C]

/-- The sign in the shift comparison makes translation an exact functor. -/
theorem signedShift_distinguished :
    letI := signedShiftCommShift (C := C)
    ∀ (T : Triangle C), T ∈ distTriang C →
      (shiftFunctor C (1 : ℤ)).mapTriangle.obj T ∈ distTriang C := by
  let := signedShiftCommShift (C := C)
  intro T hT
  apply isomorphic_distinguished _ (Triangle.shift_distinguished T hT (1 : ℤ))
  refine Triangle.isoMk _ _ (Iso.refl _) (-Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · simp
  · simp
  · simp [Functor.commShiftIso, Triangle.shiftFunctor]

end ExactShift

section DualTranslation

open Submission.Lib.HS304SheafWitt

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The connecting comparison of a duality, with the same convention as
the opposite-triangle equivalence. -/
def dualConnectingIso (D : Duality C) :
    D.functor ≅ (shiftFunctor C (1 : ℤ)).op ⋙
      (D.functor ⋙ shiftFunctor C (1 : ℤ)) := by
  letI := D.commShift
  exact (Functor.leftUnitor D.functor).symm ≪≫
    Functor.isoWhiskerRight (opShiftFunctorEquivalence C 1).counitIso.symm D.functor ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (shiftFunctor C (1 : ℤ)).op (D.functor.commShiftIso (1 : ℤ))

omit [∀ n : ℤ, (shiftFunctor C n).Additive] in
theorem dualConnectingIso_hom_app (D : Duality C) (X : C) :
    letI := D.commShift
    (dualConnectingIso D).hom.app (op X) =
      D.functor.map ((opShiftFunctorEquivalence C 1).counitIso.inv.app (op X)) ≫
        (D.functor.commShiftIso (1 : ℤ)).hom.app (op (X⟦(1 : ℤ)⟧)) := by
  let := D.commShift
  simp [dualConnectingIso]

omit [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- Dualizing a triangle is its connecting comparison followed by the
shifted dual of the original connecting morphism. -/
theorem dualTriangle_mor₃ (D : Duality C) (T : Triangle C) :
    (D.dualTriangle T).mor₃ =
      (dualConnectingIso D).hom.app (op T.obj₁) ≫ (D.map T.mor₃)⟦(1 : ℤ)⟧' := by
  let := D.commShift
  change D.functor.map
    (((opShiftFunctorEquivalence C 1).counitIso.inv.app (op T.obj₁)) ≫
      T.mor₃.op⟦(1 : ℤ)⟧') ≫
        (D.functor.commShiftIso (1 : ℤ)).hom.app (op T.obj₃) = _
  rw [Functor.map_comp, Category.assoc, dualConnectingIso_hom_app, Category.assoc]
  exact congrArg
    (fun f => D.functor.map
      ((opShiftFunctorEquivalence C 1).counitIso.inv.app (op T.obj₁)) ≫ f)
    (D.functor.commShiftIso_hom_naturality T.mor₃.op (1 : ℤ))

variable [HasZeroObject C] [Pretriangulated C]

/-- The native bidual connecting identity already contains the compatibility
of biduality with one translation. -/
theorem bidual_connecting_shift (D : Duality C) (hD : D.IsExact) (X : C) :
    ((D.eta X).hom)⟦(1 : ℤ)⟧' =
      (D.eta (X⟦(1 : ℤ)⟧)).hom ≫
        (dualConnectingIso D).hom.app (op (D.obj (X⟦(1 : ℤ)⟧))) ≫
        (D.map ((dualConnectingIso D).hom.app (op X)))⟦(1 : ℤ)⟧' := by
  let T := Triangle.mk (0 : X ⟶ 0) (0 : (0 : C) ⟶ X⟦(1 : ℤ)⟧)
    (𝟙 (X⟦(1 : ℤ)⟧))
  have h := hD.2 T
  rw [dualTriangle_mor₃, dualTriangle_mor₃] at h
  simpa [T, Duality.map, Duality.dualTriangle] using h

/-- Translate the actual duality by one; its biduality is obtained from the
connecting comparison, retaining all signs of the opposite convention. -/
def translatedDuality (D : Duality C) (hD : D.IsExact) : Duality C where
  functor := D.functor ⋙ shiftFunctor C (1 : ℤ)
  bidual := NatIso.ofComponents
    (fun X => D.eta X ≪≫ (dualConnectingIso D).app (op (D.obj X))) (by
      intro X Y f
      change f ≫ (D.eta Y).hom ≫ (dualConnectingIso D).hom.app (op (D.obj Y)) =
        ((D.eta X).hom ≫ (dualConnectingIso D).hom.app (op (D.obj X))) ≫
          (D.map ((D.map f)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧'
      have hf : f ≫ (D.eta Y).hom = (D.eta X).hom ≫ D.map (D.map f) :=
        D.bidual.hom.naturality f
      rw [← Category.assoc, hf, Category.assoc, Category.assoc]
      exact congrArg (fun z => (D.eta X).hom ≫ z)
        ((dualConnectingIso D).hom.naturality (D.map f).op))
  coherence := by
    intro X
    change ((D.eta ((D.obj X)⟦(1 : ℤ)⟧)).hom ≫
      (dualConnectingIso D).hom.app (op (D.obj ((D.obj X)⟦(1 : ℤ)⟧)))) ≫
        (D.map ((D.eta X).hom ≫
          (dualConnectingIso D).hom.app (op (D.obj X))))⟦(1 : ℤ)⟧' = 𝟙 _
    rw [D.map_comp, Functor.map_comp]
    have hs := congrArg (fun z => z ≫ (D.map (D.eta X).hom)⟦(1 : ℤ)⟧')
      (bidual_connecting_shift D hD (D.obj X))
    calc
      _ = ((D.eta (D.obj X)).hom)⟦(1 : ℤ)⟧' ≫
          (D.map (D.eta X).hom)⟦(1 : ℤ)⟧' := by
        simpa only [Category.assoc] using hs.symm
      _ = _ := by
        rw [← Functor.map_comp, D.coherence]
        exact (shiftFunctor C (1 : ℤ)).map_id _
  additive := by
    let := D.additive
    infer_instance
  commShift := by
    letI := D.commShift
    letI := signedShiftCommShift (C := C)
    infer_instance

theorem translatedDuality_connecting (D : Duality C) (hD : D.IsExact) (X : C) :
    (dualConnectingIso (translatedDuality D hD)).hom.app (op X) =
      -((dualConnectingIso D).hom.app (op X))⟦(1 : ℤ)⟧' := by
  let := D.commShift
  simp [dualConnectingIso_hom_app, translatedDuality, Functor.commShiftIso]

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C] in
/-- One connecting-shift identity implies the whole bidual triangle square. -/
theorem bidual_square_of_connecting_shift (D : Duality C)
    (hs : ∀ X : C, ((D.eta X).hom)⟦(1 : ℤ)⟧' =
      (D.eta (X⟦(1 : ℤ)⟧)).hom ≫
        (dualConnectingIso D).hom.app (op (D.obj (X⟦(1 : ℤ)⟧))) ≫
        (D.map ((dualConnectingIso D).hom.app (op X)))⟦(1 : ℤ)⟧')
    (T : Triangle C) :
    T.mor₃ ≫ ((D.eta T.obj₁).hom)⟦(1 : ℤ)⟧' =
      (D.eta T.obj₃).hom ≫ (D.dualTriangle (D.dualTriangle T)).mor₃ := by
  have hn : T.mor₃ ≫ (D.eta (T.obj₁⟦(1 : ℤ)⟧)).hom =
      (D.eta T.obj₃).hom ≫ D.map (D.map T.mor₃) :=
    D.bidual.hom.naturality T.mor₃
  have hv : D.map (D.map T.mor₃) ≫
      (dualConnectingIso D).hom.app (op (D.obj (T.obj₁⟦(1 : ℤ)⟧))) =
      (dualConnectingIso D).hom.app (op (D.obj T.obj₃)) ≫
        (D.map ((D.map T.mor₃)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' :=
    (dualConnectingIso D).hom.naturality (D.map T.mor₃).op
  rw [dualTriangle_mor₃, dualTriangle_mor₃]
  change T.mor₃ ≫ ((D.eta T.obj₁).hom)⟦(1 : ℤ)⟧' =
    (D.eta T.obj₃).hom ≫
      (dualConnectingIso D).hom.app (op (D.obj T.obj₃)) ≫
        (D.map ((dualConnectingIso D).hom.app (op T.obj₁) ≫
          (D.map T.mor₃)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧'
  rw [hs, D.map_comp, Functor.map_comp]
  calc
    _ = ((D.eta T.obj₃).hom ≫ D.map (D.map T.mor₃)) ≫
        (dualConnectingIso D).hom.app (op (D.obj (T.obj₁⟦(1 : ℤ)⟧))) ≫
          (D.map ((dualConnectingIso D).hom.app (op T.obj₁)))⟦(1 : ℤ)⟧' := by
      rw [← hn]
      simp only [Category.assoc]
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun z => (D.eta T.obj₃).hom ≫ z ≫
          (D.map ((dualConnectingIso D).hom.app (op T.obj₁)))⟦(1 : ℤ)⟧') hv

/-- The translated biduality retains the connecting-shift identity. -/
theorem translatedDuality_bidually_shift (D : Duality C) (hD : D.IsExact) (X : C) :
    (((translatedDuality D hD).eta X).hom)⟦(1 : ℤ)⟧' =
      ((translatedDuality D hD).eta (X⟦(1 : ℤ)⟧)).hom ≫
        (dualConnectingIso (translatedDuality D hD)).hom.app
          (op ((translatedDuality D hD).obj (X⟦(1 : ℤ)⟧))) ≫
        ((translatedDuality D hD).map
          ((dualConnectingIso (translatedDuality D hD)).hom.app (op X)))⟦(1 : ℤ)⟧' := by
  let := D.additive
  rw [translatedDuality_connecting, translatedDuality_connecting]
  change ((D.eta X).hom ≫
      (dualConnectingIso D).hom.app (op (D.obj X)))⟦(1 : ℤ)⟧' =
    ((D.eta (X⟦(1 : ℤ)⟧)).hom ≫
      (dualConnectingIso D).hom.app (op (D.obj (X⟦(1 : ℤ)⟧)))) ≫
      (-((dualConnectingIso D).hom.app
        (op ((D.obj (X⟦(1 : ℤ)⟧))⟦(1 : ℤ)⟧)))⟦(1 : ℤ)⟧') ≫
      ((D.map (-((dualConnectingIso D).hom.app (op X))⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧'
  have hv : D.map ((dualConnectingIso D).hom.app (op X)) ≫
      (dualConnectingIso D).hom.app (op (D.obj X)) =
      (dualConnectingIso D).hom.app
        (op ((D.obj (X⟦(1 : ℤ)⟧))⟦(1 : ℤ)⟧)) ≫
        (D.map (((dualConnectingIso D).hom.app (op X))⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' :=
    (dualConnectingIso D).hom.naturality ((dualConnectingIso D).hom.app (op X)).op
  have hneg : D.map (-((dualConnectingIso D).hom.app (op X))⟦(1 : ℤ)⟧') =
      -D.map (((dualConnectingIso D).hom.app (op X))⟦(1 : ℤ)⟧') := by
    simp [Duality.map]
  rw [hneg, Functor.map_neg, Functor.map_neg, Preadditive.comp_neg,
    Preadditive.neg_comp, neg_neg]
  calc
    _ = ((D.eta X).hom)⟦(1 : ℤ)⟧' ≫
        ((dualConnectingIso D).hom.app (op (D.obj X)))⟦(1 : ℤ)⟧' :=
      (shiftFunctor C (1 : ℤ)).map_comp _ _
    _ = _ := by
      rw [bidual_connecting_shift D hD X]
      have hvs := congrArg (shiftFunctor C (1 : ℤ)).map hv
      simp only [Functor.map_comp] at hvs
      simpa only [Category.assoc] using
        congrArg (fun z => ((D.eta (X⟦(1 : ℤ)⟧)).hom ≫
          (dualConnectingIso D).hom.app (op (D.obj (X⟦(1 : ℤ)⟧)))) ≫ z) hvs

/-- Exactness of the native duality survives its neighboring translation. -/
theorem translatedDuality_exact (D : Duality C) (hD : D.IsExact) :
    (translatedDuality D hD).IsExact := by
  constructor
  · intro T hT
    let := D.commShift
    let := signedShiftCommShift (C := C)
    have h := signedShift_distinguished (D.dualTriangle T) (hD.1 T hT)
    apply isomorphic_distinguished _ h
    exact (Functor.mapTriangleCompIso D.functor (shiftFunctor C (1 : ℤ))).app
      ((triangleOpEquivalence C).functor.obj (op T))
  · exact bidual_square_of_connecting_shift (translatedDuality D hD)
      (translatedDuality_bidually_shift D hD)

end DualTranslation

end

end Submission.Lib.HS304TranslatedDuality
