import Mathlib

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_dense_witt_doubling

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasBinaryBiproducts C]

noncomputable section

/-- The binary direct sum of two triangles, with the connecting map into the shifted sum. -/
def sumTriangle (T U : Triangle C) : Triangle C :=
  Triangle.mk (biprod.map T.mor₁ U.mor₁) (biprod.map T.mor₂ U.mor₂)
    (biprod.desc (T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map biprod.inl)
      (U.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map biprod.inr))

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

def sumTriangleFan (T U : Triangle C) : Fan (pairFunction T U) :=
  Fan.mk (sumTriangle T U) (fun j => match j with
    | .left => sumTriangleFst T U
    | .right => sumTriangleSnd T U)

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
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory, TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_fst] using h
        · change m.hom₁ ≫ biprod.snd = _
          have h := congrArg (fun f => f.hom₁) hr
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory, TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_snd] using h
      · apply biprod.hom_ext
        · change m.hom₂ ≫ biprod.fst = _
          have h := congrArg (fun f => f.hom₂) hl
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory, TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_fst] using h
        · change m.hom₂ ≫ biprod.snd = _
          have h := congrArg (fun f => f.hom₂) hr
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory, TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_snd] using h
      · apply biprod.hom_ext
        · change m.hom₃ ≫ biprod.fst = _
          have h := congrArg (fun f => f.hom₃) hl
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory, TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_fst] using h
        · change m.hom₃ ≫ biprod.snd = _
          have h := congrArg (fun f => f.hom₃) hr
          dsimp [sumTriangleFan, sumTriangleFst, sumTriangleSnd, sumTriangle, triangleCategory, TriangleMorphism.comp] at h
          dsimp [sumTriangleLift]
          simpa only [biprod.lift_snd] using h)


variable [HasZeroObject C] [Pretriangulated C]

/-- Finite direct sums preserve distinguished triangles. -/
theorem sumTriangle_distinguished (T U : Triangle C)
    (hT : T ∈ distTriang C) (hU : U ∈ distTriang C) :
    sumTriangle T U ∈ distTriang C := by
  have h : productTriangle (pairFunction T U) ∈ distTriang C :=
    productTriangle_distinguished _ (fun j => by cases j; exact hT; exact hU)
  exact isomorphic_distinguished _ h _
    ((productTriangle.isLimitFan _).conePointUniqueUpToIso (sumTriangleIsLimit T U)).symm

end
end Submission.Obl.hs304_dense_witt_doubling
