import Submission.Obl.hs304_shift_dense_double_relation_reflection.PreimageClass
import Submission.Obl.hs304_shift_dense_double_relation_reflection.EssImage
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Stabilization

/-!
# Stable reflection of the neutral relation

Let `b` be a target form on `Y` with a lagrangian `L → Y → D L → L⟦1⟧`.
The doubled stabilized form `S(b) = (b ⊥ b) ⊥ H(Y⟦1⟧)`, further stabilized by
`P(L) = H(L) ⊥ H(L⟦1⟧)`, has the lagrangian

  `((L ⊞ L) ⊞ Y⟦1⟧) ⊞ (D L ⊞ L⟦1⟧)`

(the sum of `L ⊞ L`, the first lagrangian of `H(Y⟦1⟧)`, the second lagrangian
of `H(L)` and the first lagrangian of `H(L⟦1⟧)`). Under shifted-sum density
this object lies in the essential image, and so does the lagrangian `L ⊞ L⟦1⟧`
of `P(L)`. Hence the source class of the lift of `S(b)` vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₁ u₁ v₂ u₂

section Stabilizer

variable {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] {D : Duality C}

/-- The stabilizer `H(l) ⊥ H(l⟦1⟧)` attached to a lagrangian object `l`. -/
def neutralStabilizer (D : Duality C) (l : C) : D.Form :=
  Form.orthSum (Form.hyperbolic D l) (Form.hyperbolic D (l⟦(1 : ℤ)⟧))

/-- The underlying object of the stabilizer is a sum of `l ⊞ l⟦1⟧` and its dual. -/
def neutralStabilizerObjIso (D : Duality C) (l : C) :
    (l ⊞ l⟦(1 : ℤ)⟧) ⊞ D.obj (l ⊞ l⟦(1 : ℤ)⟧) ≅ (neutralStabilizer D l).obj :=
  biprod.mapIso (Iso.refl _) (dualBiprodIso D l (l⟦(1 : ℤ)⟧)) ≪≫
    Form.interchangeIso l (l⟦(1 : ℤ)⟧) (D.obj l) (D.obj (l⟦(1 : ℤ)⟧))

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The lagrangian `l ⊞ l⟦1⟧` of the stabilizer. -/
def neutralStabilizerLagrangian (D : Duality C) (l : C) :
    (neutralStabilizer D l).Lagrangian :=
  Form.Lagrangian.sum (Form.hypLagrangianFst l) (Form.hypLagrangianFst (l⟦(1 : ℤ)⟧))

theorem neutralStabilizerLagrangian_obj (D : Duality C) (l : C) :
    (neutralStabilizerLagrangian D l).obj = (l ⊞ l⟦(1 : ℤ)⟧) := rfl

/-- The lagrangian `((l ⊞ l) ⊞ Y⟦1⟧) ⊞ (D l ⊞ l⟦1⟧)` of the doubled stabilized form of `b`,
further stabilized by `H(l) ⊥ H(l⟦1⟧)`. -/
def stabilizedLagrangian (b : D.Form) (L : b.Lagrangian) :
    (Form.orthSum (Form.stabilizedDouble b) (neutralStabilizer D L.obj)).Lagrangian :=
  Form.Lagrangian.sum
    (Form.Lagrangian.sum (Form.Lagrangian.sum L L) (Form.hypLagrangianFst (b.obj⟦(1 : ℤ)⟧)))
    (Form.Lagrangian.sum (Form.hypLagrangianSnd L.obj) (Form.hypLagrangianFst (L.obj⟦(1 : ℤ)⟧)))

theorem stabilizedLagrangian_obj (b : D.Form) (L : b.Lagrangian) :
    (stabilizedLagrangian b L).obj =
      (((L.obj ⊞ L.obj) ⊞ b.obj⟦(1 : ℤ)⟧) ⊞ (D.obj L.obj ⊞ L.obj⟦(1 : ℤ)⟧)) := rfl

end Stabilizer

section Reflection

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasBinaryBiproducts A]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]
  {DA : Duality A} {DC : Duality C}
  (G : ExactDualityFunctor DA DC) [G.functor.Full] [G.functor.Faithful]

/-- Under shifted-sum density, the stabilizer of any object lies in the essential image. -/
theorem essImage_neutralStabilizer (hshift : ∀ Y : C, G.functor.essImage (Y ⊞ Y⟦(1 : ℤ)⟧))
    (l : C) : G.functor.essImage (neutralStabilizer DC l).obj := by
  letI := G.commShift
  letI : G.functor.IsTriangulated := ⟨G.distinguished⟩
  exact G.functor.essImage.prop_of_iso (neutralStabilizerObjIso DC l)
    (essImage_biprod G.functor (hshift l) (essImage_dual G.toDualityFunctor (hshift l)))

/-- The source class of the stabilizer vanishes. -/
theorem preimageClass_neutralStabilizer
    (hshift : ∀ Y : C, G.functor.essImage (Y ⊞ Y⟦(1 : ℤ)⟧)) (l : C)
    (h : G.functor.essImage (neutralStabilizer DC l).obj) :
    preimageClass G.toDualityFunctor (neutralStabilizer DC l) h = 0 :=
  preimageClass_lagrangian G h (neutralStabilizerLagrangian DC l) (hshift l)

/-- **Stable reflection of neutrality.** If a target form `b` is neutral, the source class of
the lift of its doubled stabilized form `(b ⊥ b) ⊥ H(b.obj⟦1⟧)` vanishes. -/
theorem preimageClass_stabilizedDouble_neutral
    (hshift : ∀ Y : C, G.functor.essImage (Y ⊞ Y⟦(1 : ℤ)⟧))
    (b : DC.Form) (hb : b.IsNeutral) (hS : G.functor.essImage (Form.stabilizedDouble b).obj) :
    preimageClass G.toDualityFunctor (Form.stabilizedDouble b) hS = 0 := by
  obtain ⟨L⟩ := hb
  letI := G.commShift
  letI : G.functor.IsTriangulated := ⟨G.distinguished⟩
  letI := G.additive
  have hP := essImage_neutralStabilizer G hshift L.obj
  have hSP : G.functor.essImage
      (Form.orthSum (Form.stabilizedDouble b) (neutralStabilizer DC L.obj)).obj :=
    essImage_biprod G.functor hS hP
  have h₁ := preimageClass_orthSum G.toDualityFunctor hS hP hSP
  have h₂ := preimageClass_lagrangian G hSP (stabilizedLagrangian b L)
    (essImage_lagrangian_object G.functor hshift _ L.distinguished)
  rw [h₂, preimageClass_neutralStabilizer G hshift L.obj hP, add_zero] at h₁
  exact h₁.symm

end Reflection

end
end Submission.Obl.hs304_shift_dense_double_relation_reflection
