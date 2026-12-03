-- Adapted from: here:o028
-- Reused from same-tree o028, session x0406, commit 88ab4c5, WittTranslate.lean.
import Submission.Lib.HS304SheafWitt.Forms

/-!
# Translated dualities

For an exact duality `D` on a pretriangulated category (the carrier
`Submission.Lib.HS304SheafWitt.Duality`), the translated duality is `X ↦ (D X)⟦1⟧`.
Its shift commutation uses the signed commutation of the shift functor with all
shifts, which makes the shift by `n` a triangulated functor; its bidual is
`ε • (η ≫ θ)`, where `θ : D Y ≅ (D (Y⟦1⟧))⟦1⟧` is the comparison hidden in the third
morphism of every dual triangle. The translated duality is again exact, for both
signs `ε`; iterating it gives the dualities `[-r] D` of all Witt degrees.
-/

namespace Submission.Lib.HS304SignatureAlgebra

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

section SignedShift

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- The signed commutation isomorphism `X⟦a⟧⟦n⟧ ≅ X⟦n⟧⟦a⟧`, with sign `(-1)^(a n)`. -/
noncomputable def signedShiftComm (n a : ℤ) :
    shiftFunctor C a ⋙ shiftFunctor C n ≅ shiftFunctor C n ⋙ shiftFunctor C a :=
  NatIso.ofComponents (fun X => (a * n).negOnePow • (shiftFunctorComm C a n).app X)
    (fun f => by
      simp only [Functor.comp_map, Preadditive.smul_iso_hom, Linear.comp_units_smul,
        Linear.units_smul_comp]
      congr 1
      exact (shiftFunctorComm C a n).hom.naturality f)

@[simp]
lemma signedShiftComm_hom_app (n a : ℤ) (X : C) :
    (signedShiftComm n a).hom.app X = (a * n).negOnePow • (shiftFunctorComm C a n).hom.app X :=
  rfl

omit [Preadditive C] in
lemma shiftFunctorComm_zero_left_hom_app (n : ℤ) (X : C) :
    (shiftFunctorComm C 0 n).hom.app X =
      ((shiftFunctorZero C ℤ).hom.app X)⟦n⟧' ≫ (shiftFunctorZero C ℤ).inv.app (X⟦n⟧) := by
  rw [← shiftFunctorComm_symm, Iso.symm_hom, ← cancel_epi ((shiftFunctorComm C n 0).hom.app X),
    Iso.hom_inv_id_app, shiftFunctorComm_zero_hom_app]
  simp

omit [Preadditive C] in
lemma shiftFunctorComm_add_left_hom_app (n a b : ℤ) (X : C) :
    (shiftFunctorComm C (a + b) n).hom.app X =
      ((shiftFunctorAdd C a b).hom.app X)⟦n⟧' ≫ (shiftFunctorComm C b n).hom.app (X⟦a⟧) ≫
        ((shiftFunctorComm C a n).hom.app X)⟦b⟧' ≫ (shiftFunctorAdd C a b).inv.app (X⟦n⟧) := by
  have key := shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app (C := C) n a b X
  rw [← shiftFunctorComm_symm C n (a + b), ← shiftFunctorComm_symm C n b,
    ← shiftFunctorComm_symm C n a]
  simp only [Iso.symm_hom]
  rw [← cancel_epi ((shiftFunctorComm C n (a + b)).hom.app X), Iso.hom_inv_id_app,
    reassoc_of% key]
  simp only [Functor.comp_obj, Iso.hom_inv_id_app_assoc]
  simp [← Functor.map_comp_assoc]

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The shift by `n`, commuting with every shift `a` up to the sign `(-1)^(a n)`. -/
@[instance_reducible]
noncomputable def signedShiftCommShift (n : ℤ) : (shiftFunctor C n).CommShift ℤ where
  commShiftIso a := signedShiftComm n a
  commShiftIso_zero := by
    ext X
    simp [shiftFunctorComm_zero_left_hom_app]
  commShiftIso_add a b := by
    ext X
    simp only [signedShiftComm_hom_app, Functor.CommShift.isoAdd_hom_app, Functor.map_units_smul,
      Linear.comp_units_smul, Linear.units_smul_comp, smul_smul, ← Int.negOnePow_add, add_mul,
      shiftFunctorComm_add_left_hom_app]

/-- Changing the sign of the first two morphisms of a triangle gives an isomorphic
triangle. -/
noncomputable def triangleSignIso {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧)
    (ε : ℤˣ) : Triangle.mk u v w ≅ Triangle.mk (ε • u) (ε • v) w := by
  refine Triangle.isoMk _ _ (Iso.refl X)
    { hom := ε • 𝟙 Y, inv := ε • 𝟙 Y,
      hom_inv_id := by simp [smul_smul, Int.units_mul_self]
      inv_hom_id := by simp [smul_smul, Int.units_mul_self] } (Iso.refl Z) ?_ ?_ ?_
  · simp
  · simp [smul_smul, Int.units_mul_self]
  · simp

variable [HasZeroObject C] [Pretriangulated C]

/-- With the signed commutation, every shift functor is triangulated. -/
lemma signedShift_isTriangulated (n : ℤ) :
    letI := signedShiftCommShift (C := C) n
    (shiftFunctor C n).IsTriangulated := by
  let _ := signedShiftCommShift (C := C) n
  constructor
  intro T hT
  have h := Triangle.shift_distinguished T hT n
  change (Triangle.shiftFunctor C n).obj T ∈ distTriang C at h
  have e1 : (shiftFunctor C n).mapTriangle.obj T = Triangle.mk (T.mor₁⟦n⟧') (T.mor₂⟦n⟧')
      (n.negOnePow • (T.mor₃⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app T.obj₁)) := by
    dsimp only [Functor.mapTriangle]
    congr 1
    change _ ≫ (signedShiftComm n 1).hom.app T.obj₁ = _
    rw [signedShiftComm_hom_app, one_mul, Linear.comp_units_smul]
  have e2 : (Triangle.shiftFunctor C n).obj T = Triangle.mk (n.negOnePow • T.mor₁⟦n⟧')
      (n.negOnePow • T.mor₂⟦n⟧')
      (n.negOnePow • (T.mor₃⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app T.obj₁)) := by
    simp only [Triangle.shiftFunctor_obj]
  rw [e2] at h
  rw [e1]
  exact isomorphic_distinguished _ h _ (triangleSignIso _ _ _ n.negOnePow)

end SignedShift

section Theta

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
variable (D : Duality C)

/-- The shift comparison in the third morphism of a dual triangle:
`D Y ≅ (D (Y⟦1⟧))⟦1⟧`. -/
noncomputable def theta (Y : C) : D.obj Y ≅ (D.obj (Y⟦(1 : ℤ)⟧))⟦(1 : ℤ)⟧ :=
  letI := D.commShift
  D.functor.mapIso ((opShiftFunctorEquivalence C 1).counitIso.symm.app (op Y)) ≪≫
    (D.functor.commShiftIso (1 : ℤ)).app (op (Y⟦(1 : ℤ)⟧))

lemma theta_hom (Y : C) : (theta D Y).hom =
    letI := D.commShift
    D.functor.map ((opShiftFunctorEquivalence C 1).counitIso.inv.app (op Y)) ≫
      (D.functor.commShiftIso (1 : ℤ)).hom.app (op (Y⟦(1 : ℤ)⟧)) := rfl

/-- Naturality of `theta`. -/
lemma theta_naturality {Y Y' : C} (f : Y ⟶ Y') :
    D.map f ≫ (theta D Y).hom = (theta D Y').hom ≫ (D.map (f⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' := by
  let _ := D.commShift
  rw [theta_hom, theta_hom]
  simp only [Duality.map, Category.assoc]
  rw [← Functor.map_comp_assoc, opShiftFunctorEquivalence_counitIso_inv_naturality,
    Functor.map_comp_assoc, Functor.commShiftIso_hom_naturality]
  rfl

lemma eta_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (D.eta Y).hom = (D.eta X).hom ≫ D.map (D.map f) := D.bidual.hom.naturality f

lemma eta_coherence (X : C) : (D.eta (D.obj X)).hom ≫ D.map (D.eta X).hom = 𝟙 _ :=
  D.coherence X

lemma duality_map_neg {X Y : C} (f : X ⟶ Y) : D.map (-f) = -D.map f := by
  let _ := D.additive
  change D.functor.map (-f).op = _
  rw [show (-f).op = -f.op from rfl, Functor.map_neg]

/-- A duality commutes with integral multiples of morphisms. -/
lemma duality_map_units_smul (ε : ℤˣ) {X Y : C} (f : X ⟶ Y) : D.map (ε • f) = ε • D.map f := by
  let _ := D.additive
  change D.functor.map (ε • f).op = _
  rw [show (ε • f).op = ε • f.op from rfl, Functor.map_units_smul]

/-- The third morphism of a dual triangle. -/
lemma dualTriangle_mor₃ (T : Triangle C) :
    (D.dualTriangle T).mor₃ = (theta D T.obj₁).hom ≫ (D.map T.mor₃)⟦(1 : ℤ)⟧' := by
  let _ := D.commShift
  change D.functor.map ((opShiftFunctorEquivalence C 1).counitIso.inv.app (op T.obj₁) ≫
      (T.mor₃.op)⟦(1 : ℤ)⟧') ≫ (D.functor.commShiftIso (1 : ℤ)).hom.app (op T.obj₃) = _
  rw [theta_hom, Functor.map_comp, Category.assoc, Category.assoc,
    Functor.commShiftIso_hom_naturality]
  rfl

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The second exactness condition, written with `theta`. -/
lemma isExact_two_theta (hD : D.IsExact) (T : Triangle C) :
    T.mor₃ ≫ ((D.eta T.obj₁).hom)⟦(1 : ℤ)⟧' = (D.eta T.obj₃).hom ≫
      (theta D (D.obj T.obj₃)).hom ≫
        (D.map ((theta D T.obj₁).hom ≫ (D.map T.mor₃)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' := by
  have h := hD.2 T
  rw [dualTriangle_mor₃, dualTriangle_mor₃] at h
  exact h

/-- The second exactness condition, at a triangle whose third morphism is an identity:
the bidual commutes with the shift by one. -/
lemma eta_shift (hD : D.IsExact) (X : C) :
    ((D.eta X).hom)⟦(1 : ℤ)⟧' = (D.eta (X⟦(1 : ℤ)⟧)).hom ≫
      (theta D (D.obj (X⟦(1 : ℤ)⟧))).hom ≫ (D.map (theta D X).hom)⟦(1 : ℤ)⟧' := by
  have h := isExact_two_theta D hD (Triangle.mk (𝟙 X) (0 : X ⟶ X⟦(1 : ℤ)⟧) (𝟙 (X⟦(1 : ℤ)⟧)))
  simpa using h

end Theta

section Translate

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
variable (D : Duality C)

/-- The bidual of the translated duality: `ε • (η ≫ θ)`. -/
noncomputable def translateBidual (ε : ℤˣ) :
    𝟭 C ≅ (D.functor ⋙ shiftFunctor C (1 : ℤ)).rightOp ⋙ (D.functor ⋙ shiftFunctor C (1 : ℤ)) :=
  NatIso.ofComponents (fun X => ε • (D.eta X ≪≫ theta D (D.obj X))) (by
    intro X Y f
    let _ := D.additive
    simp only [Functor.id_obj, Functor.comp_obj, Functor.rightOp_obj, Functor.id_map,
      Preadditive.smul_iso_hom, Iso.trans_hom, Linear.comp_units_smul, Linear.units_smul_comp,
      Functor.comp_map, Functor.rightOp_map]
    congr 1
    have hη : f ≫ (D.eta Y).hom = (D.eta X).hom ≫ D.map (D.map f) := D.bidual.hom.naturality f
    rw [reassoc_of% hη, theta_naturality, Category.assoc])

lemma translateBidual_hom_app (ε : ℤˣ) (X : C) :
    ((translateBidual D ε).app X).hom = ε • ((D.eta X).hom ≫ (theta D (D.obj X)).hom) := rfl

variable [HasZeroObject C] [Pretriangulated C]

lemma translate_coherence (hD : D.IsExact) (ε : ℤˣ) (X : C) :
    ((translateBidual D ε).app ((D.functor ⋙ shiftFunctor C (1 : ℤ)).obj (op X))).hom ≫
      (D.functor ⋙ shiftFunctor C (1 : ℤ)).map ((translateBidual D ε).app X).hom.op = 𝟙 _ := by
  rw [translateBidual_hom_app, translateBidual_hom_app]
  change (ε • ((D.eta ((D.obj X)⟦(1 : ℤ)⟧)).hom ≫
      (theta D (D.obj ((D.obj X)⟦(1 : ℤ)⟧))).hom)) ≫
      (D.map (ε • ((D.eta X).hom ≫ (theta D (D.obj X)).hom)))⟦(1 : ℤ)⟧' = 𝟙 _
  rw [duality_map_units_smul, Functor.map_units_smul, Linear.units_smul_comp,
    Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul, Duality.map_comp,
    Functor.map_comp, Category.assoc]
  have e := congrArg (· ≫ (D.map (D.eta X).hom)⟦(1 : ℤ)⟧') (eta_shift D hD (D.obj X))
  simp only [Category.assoc] at e
  rw [← e, ← Functor.map_comp]
  have hc := D.coherence X
  change (D.eta (D.obj X)).hom ≫ D.map (D.eta X).hom = 𝟙 _ at hc
  rw [hc, CategoryTheory.Functor.map_id]

/-- The translated duality `X ↦ (D X)⟦1⟧`, with bidual `ε • (η ≫ θ)`. -/
noncomputable def translate (hD : D.IsExact) (ε : ℤˣ) : Duality C where
  functor := D.functor ⋙ shiftFunctor C (1 : ℤ)
  bidual := translateBidual D ε
  coherence := translate_coherence D hD ε
  additive := by
    let _ := D.additive
    infer_instance
  commShift := by
    let _ := D.commShift
    let _ := signedShiftCommShift (C := C) (1 : ℤ)
    infer_instance

lemma translate_obj (hD : D.IsExact) (ε : ℤˣ) (X : C) :
    (translate D hD ε).obj X = (D.obj X)⟦(1 : ℤ)⟧ := rfl

lemma translate_map (hD : D.IsExact) (ε : ℤˣ) {X Y : C} (f : X ⟶ Y) :
    (translate D hD ε).map f = (D.map f)⟦(1 : ℤ)⟧' := rfl

lemma translate_eta_hom (hD : D.IsExact) (ε : ℤˣ) (X : C) :
    ((translate D hD ε).eta X).hom = ε • ((D.eta X).hom ≫ (theta D (D.obj X)).hom) := rfl

/-- The third morphism of a dual triangle for the translated duality. -/
lemma translate_dualTriangle_mor₃ (hD : D.IsExact) (ε : ℤˣ) (T : Triangle C) :
    ((translate D hD ε).dualTriangle T).mor₃ =
      -((theta D T.obj₁).hom ≫ (D.map T.mor₃)⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' := by
  let _ := D.commShift
  let _ := signedShiftCommShift (C := C) (1 : ℤ)
  rw [← dualTriangle_mor₃]
  change (D.functor ⋙ shiftFunctor C (1 : ℤ)).map
      ((triangleOpEquivalence C).functor.obj (op T)).mor₃ ≫
      ((D.functor ⋙ shiftFunctor C (1 : ℤ)).commShiftIso (1 : ℤ)).hom.app (op T.obj₃) =
    -((D.functor.map ((triangleOpEquivalence C).functor.obj (op T)).mor₃ ≫
      (D.functor.commShiftIso (1 : ℤ)).hom.app (op T.obj₃))⟦(1 : ℤ)⟧')
  rw [Functor.commShiftIso_comp_hom_app]
  change _ ≫ _ ≫ (signedShiftComm (C := C) 1 1).hom.app _ = _
  rw [signedShiftComm_hom_app, shiftFunctorComm_eq_refl]
  simp only [Int.reduceMul, Int.negOnePow_one, Iso.refl_hom, NatTrans.id_app, Functor.comp_obj,
    Units.neg_smul, one_smul]
  erw [Preadditive.comp_neg, Preadditive.comp_neg, Category.comp_id]
  exact congrArg Neg.neg ((shiftFunctor C (1 : ℤ)).map_comp _ _).symm

/-- A translated exact duality is exact. -/
lemma translate_isExact (hD : D.IsExact) (ε : ℤˣ) : (translate D hD ε).IsExact := by
  constructor
  · intro T hT
    let _ := D.commShift
    let _ := signedShiftCommShift (C := C) (1 : ℤ)
    have h1 : D.dualTriangle T ∈ distTriang C := hD.1 T hT
    have h2 := (signedShift_isTriangulated (C := C) (1 : ℤ)).map_distinguished _ h1
    exact isomorphic_distinguished _ h2 _
      ((Functor.mapTriangleCompIso D.functor (shiftFunctor C (1 : ℤ))).app
        ((triangleOpEquivalence C).functor.obj (op T)))
  · intro T
    rw [translate_dualTriangle_mor₃, translate_dualTriangle_mor₃, translate_eta_hom,
      translate_eta_hom]
    change T.mor₃ ≫ (ε • ((D.eta T.obj₁).hom ≫ (theta D (D.obj T.obj₁)).hom))⟦(1 : ℤ)⟧' =
      (ε • ((D.eta T.obj₃).hom ≫ (theta D (D.obj T.obj₃)).hom)) ≫
        (-(((theta D ((D.obj T.obj₃)⟦(1 : ℤ)⟧)).hom ≫
          (D.map (-(((theta D T.obj₁).hom ≫ (D.map T.mor₃)⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧')))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧'))
    simp only [duality_map_neg, Functor.map_neg, Preadditive.comp_neg, neg_neg,
      Functor.map_units_smul, Linear.units_smul_comp, Linear.comp_units_smul]
    congr 1
    rw [Functor.map_comp, ← Category.assoc, isExact_two_theta D hD T, Category.assoc,
      Category.assoc, Category.assoc, ← Functor.map_comp, theta_naturality]

end Translate

end Submission.Lib.HS304SignatureAlgebra
