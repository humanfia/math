import Mathlib

/-!
# Objects in the essential image of a full exact functor

Adapted from session x0693's `Density.lean` and `SumTriangles.lean` (o193
branch x0693, commit 73739dc, `Submission/Obl/hs304_dense_witt_doubling/`),
in this same LOT tree; restated here with the shifted-sum hypothesis
`∀ Y, F.essImage (Y ⊞ Y⟦1⟧)` in place of retract density.

* the binary sum of two distinguished triangles is distinguished;
* the essential image of a full triangulated functor is closed under
  isomorphisms, binary biproducts, shifts, cones and cancellation of a
  summand in the image;
* for a distinguished triangle `T`, the stabilized lagrangian object
  `((T₁ ⊞ T₁) ⊞ T₂⟦1⟧) ⊞ (T₃ ⊞ T₁⟦1⟧)` lies in the essential image.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

namespace Dense

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasBinaryBiproducts C]

/-- The binary direct sum of two triangles, with the connecting map into the shifted sum. -/
def sumTriangle (T U : Triangle C) : Triangle C :=
  Triangle.mk (biprod.map T.mor₁ U.mor₁) (biprod.map T.mor₂ U.mor₂)
    (biprod.desc (T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map biprod.inl)
      (U.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map biprod.inr))

/-- The first projection of a sum of triangles. -/
@[simps]
def sumTriangleFst (T U : Triangle C) : sumTriangle T U ⟶ T where
  hom₁ := biprod.fst
  hom₂ := biprod.fst
  hom₃ := biprod.fst
  comm₁ := by simp [sumTriangle]
  comm₂ := by simp [sumTriangle]
  comm₃ := by
    dsimp [sumTriangle]
    ext <;> simp [← Functor.map_comp]

/-- The second projection of a sum of triangles. -/
@[simps]
def sumTriangleSnd (T U : Triangle C) : sumTriangle T U ⟶ U where
  hom₁ := biprod.snd
  hom₂ := biprod.snd
  hom₃ := biprod.snd
  comm₁ := by simp [sumTriangle]
  comm₂ := by simp [sumTriangle]
  comm₃ := by
    dsimp [sumTriangle]
    ext <;> simp [← Functor.map_comp]

/-- The morphism into a sum of triangles given by its two components. -/
@[simps]
def sumTriangleLift {T U V : Triangle C} (f : V ⟶ T) (g : V ⟶ U) :
    V ⟶ sumTriangle T U where
  hom₁ := biprod.lift f.hom₁ g.hom₁
  hom₂ := biprod.lift f.hom₂ g.hom₂
  hom₃ := biprod.lift f.hom₃ g.hom₃
  comm₁ := by dsimp [sumTriangle]; ext <;> simp [f.comm₁, g.comm₁]
  comm₂ := by dsimp [sumTriangle]; ext <;> simp [f.comm₂, g.comm₂]
  comm₃ := by
    dsimp [sumTriangle]
    rw [biprod.lift_desc]
    rw [biprod.lift_eq, Functor.map_add]
    simp only [Preadditive.comp_add, Functor.map_comp, ← Category.assoc,
      f.comm₃, g.comm₃]

/-- The sum of two triangles as a fan over the walking pair. -/
def sumTriangleFan (T U : Triangle C) : Fan (pairFunction T U) :=
  Fan.mk (sumTriangle T U) (fun j => match j with
    | .left => sumTriangleFst T U
    | .right => sumTriangleSnd T U)

/-- The sum of two triangles is their product in the category of triangles. -/
def sumTriangleIsLimit (T U : Triangle C) : IsLimit (sumTriangleFan T U) :=
  Fan.IsLimit.mk _ (fun s => sumTriangleLift (s.proj .left) (s.proj .right))
    (by
      intro s j
      cases j <;> ext <;>
        dsimp [sumTriangleFan, sumTriangleLift, sumTriangleFst, sumTriangleSnd, sumTriangle] <;>
        simp)
    (by
      intro s m hm
      have hl := hm WalkingPair.left
      have hr := hm WalkingPair.right
      ext
      · apply biprod.hom_ext
        · change m.hom₁ ≫ biprod.fst = _
          have h := congrArg (fun f => f.hom₁) hl
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory,
            TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_fst] using h
        · change m.hom₁ ≫ biprod.snd = _
          have h := congrArg (fun f => f.hom₁) hr
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory,
            TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_snd] using h
      · apply biprod.hom_ext
        · change m.hom₂ ≫ biprod.fst = _
          have h := congrArg (fun f => f.hom₂) hl
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory,
            TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_fst] using h
        · change m.hom₂ ≫ biprod.snd = _
          have h := congrArg (fun f => f.hom₂) hr
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory,
            TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_snd] using h
      · apply biprod.hom_ext
        · change m.hom₃ ≫ biprod.fst = _
          have h := congrArg (fun f => f.hom₃) hl
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory,
            TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_fst] using h
        · change m.hom₃ ≫ biprod.snd = _
          have h := congrArg (fun f => f.hom₃) hr
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory,
            TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_snd] using h)

variable [HasZeroObject C] [Pretriangulated C]

/-- Binary direct sums preserve distinguished triangles. -/
theorem sumTriangle_distinguished (T U : Triangle C)
    (hT : T ∈ distTriang C) (hU : U ∈ distTriang C) :
    sumTriangle T U ∈ distTriang C := by
  have h : productTriangle (pairFunction T U) ∈ distTriang C :=
    productTriangle_distinguished _ (fun j => by cases j; exact hT; exact hU)
  exact isomorphic_distinguished _ h _
    ((productTriangle.isLimitFan _).conePointUniqueUpToIso (sumTriangleIsLimit T U)).symm

/-- Reorder the finitely many summands occurring in lagrangian stabilization. -/
def lagrangianObjectShuffle (L X D L₁ L₂ : C) :
    (D ⊞ (X ⊞ L₂)) ⊞ ((L ⊞ L₁) ⊞ (L ⊞ L₁)) ≅
      (((L ⊞ L) ⊞ X) ⊞ (D ⊞ L₁)) ⊞ (L₁ ⊞ L₂) where
  hom := biprod.lift
    (biprod.lift
      (biprod.lift
        (biprod.lift (biprod.snd ≫ biprod.fst ≫ biprod.fst)
          (biprod.snd ≫ biprod.snd ≫ biprod.fst))
        (biprod.fst ≫ biprod.snd ≫ biprod.fst))
      (biprod.lift (biprod.fst ≫ biprod.fst)
        (biprod.snd ≫ biprod.fst ≫ biprod.snd)))
    (biprod.lift (biprod.snd ≫ biprod.snd ≫ biprod.snd)
      (biprod.fst ≫ biprod.snd ≫ biprod.snd))
  inv := biprod.lift
    (biprod.lift (biprod.fst ≫ biprod.snd ≫ biprod.fst)
      (biprod.lift (biprod.fst ≫ biprod.fst ≫ biprod.snd)
        (biprod.snd ≫ biprod.snd)))
    (biprod.lift
      (biprod.lift (biprod.fst ≫ biprod.fst ≫ biprod.fst ≫ biprod.fst)
        (biprod.fst ≫ biprod.snd ≫ biprod.snd))
      (biprod.lift (biprod.fst ≫ biprod.fst ≫ biprod.fst ≫ biprod.snd)
        (biprod.snd ≫ biprod.fst)))
  hom_inv_id := by ext <;> simp [Category.assoc]
  inv_hom_id := by ext <;> simp [Category.assoc]

end Dense

section EssImage

variable {A : Type*} [Category A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]
  (F : A ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]

/-- The essential image is closed under binary biproducts. -/
theorem essImage_biprod {Y Z : C} (hY : F.essImage Y) (hZ : F.essImage Z) :
    F.essImage (Y ⊞ Z) :=
  F.essImage.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished Y Z) hY hZ

/-- The essential image is closed under shifts. -/
theorem essImage_shift (n : ℤ) {Y : C} (hY : F.essImage Y) : F.essImage (Y⟦n⟧) :=
  F.essImage.le_shift n Y hY

/-- The essential image is closed under cones. -/
theorem essImage_obj₃ (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : F.essImage T.obj₁) (h₂ : F.essImage T.obj₂) : F.essImage T.obj₃ :=
  F.essImage.ext_of_isTriangulatedClosed₃ T hT h₁ h₂

/-- A summand lies in the essential image when the sum and the other summand do. -/
theorem essImage_cancel {Y W : C} (hYW : F.essImage (Y ⊞ W)) (hW : F.essImage W) :
    F.essImage Y :=
  F.essImage.ext_of_isTriangulatedClosed₁ _ (binaryBiproductTriangle_distinguished Y W) hYW hW

/-- The stabilized lagrangian object of a distinguished triangle lies in the essential image:
take the cone of the sum of `T.mor₁` and `0 : T₁⟦1⟧ ⟶ T₂⟦1⟧`, then cancel a shifted sum. -/
theorem essImage_lagrangian_object (hshift : ∀ Y : C, F.essImage (Y ⊞ Y⟦(1 : ℤ)⟧))
    (T : Triangle C) (hT : T ∈ distTriang C) :
    F.essImage (((T.obj₁ ⊞ T.obj₁) ⊞ T.obj₂⟦(1 : ℤ)⟧) ⊞ (T.obj₃ ⊞ T.obj₁⟦(1 : ℤ)⟧)) := by
  obtain ⟨Z, g, h, hS⟩ := distinguished_cocone_triangle
    (0 : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₂⟦(1 : ℤ)⟧)
  let S := Triangle.mk (0 : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₂⟦(1 : ℤ)⟧) g h
  have hsum : F.essImage (T.obj₃ ⊞ Z) := essImage_obj₃ F (Dense.sumTriangle T S)
    (Dense.sumTriangle_distinguished T S hT hS) (hshift T.obj₁) (hshift T.obj₂)
  obtain ⟨e, _⟩ := exists_iso_binaryBiproduct_of_distTriang S.rotate
    (rot_of_distTriang S hS) (by simp [S])
  have hK : F.essImage (T.obj₃ ⊞ (T.obj₂⟦(1 : ℤ)⟧ ⊞ T.obj₁⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧)) :=
    F.essImage.prop_of_iso (biprod.mapIso (Iso.refl T.obj₃) e) hsum
  have hL := hshift T.obj₁
  have hLL := essImage_biprod F hL hL
  have hbig := essImage_biprod F hK hLL
  have hfinal := F.essImage.prop_of_iso
    (Dense.lagrangianObjectShuffle T.obj₁ (T.obj₂⟦(1 : ℤ)⟧) T.obj₃
      (T.obj₁⟦(1 : ℤ)⟧) (T.obj₁⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧)) hbig
  exact essImage_cancel F hfinal (hshift (T.obj₁⟦(1 : ℤ)⟧))

end EssImage

end
end Submission.Obl.hs304_shift_dense_double_relation_reflection
