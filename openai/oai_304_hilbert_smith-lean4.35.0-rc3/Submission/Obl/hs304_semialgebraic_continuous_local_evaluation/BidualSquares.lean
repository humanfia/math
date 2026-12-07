import Submission.Lib.HS304CategoricalForms.TriangularFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_semialgebraic_continuous_local_evaluation

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
open scoped ZeroObject

noncomputable section

variable {C : Type 1} [Category.{1} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (D : Duality C) [D.functor.CommShift ℤ]

/-- The connecting square depends only on the first and third objects and the
connecting arrow. This form is convenient when extending through localization. -/
def BidualConnecting {X Z : C} (f : Z ⟶ X⟦(1 : ℤ)⟧) : Prop :=
  f ≫ (shiftFunctor C (1 : ℤ)).map (D.eta X).hom =
    (D.eta Z).hom ≫
      (D.dualTriangle (D.dualTriangle
        (Triangle.mk (0 : X ⟶ 0) (0 : (0 : C) ⟶ Z) f))).mor₃

/-- This statement does not depend on the first two arrows of a triangle. -/
theorem bidualConnecting_iff (S : Triangle C) :
    BidualConnecting D S.mor₃ ↔
      S.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta S.obj₁).hom =
        (D.eta S.obj₃).hom ≫ (D.dualTriangle (D.dualTriangle S)).mor₃ := Iff.rfl

/-- Naturality of the double dual triangle controls any change of its
connecting source, without requiring that the triangle be distinguished. -/
theorem doubleDual_connecting_natural {X Y Z Z' : C}
    (a : X ⟶ Y) (b : Y ⟶ Z) (f : Z ⟶ X⟦(1 : ℤ)⟧)
    (g : Z' ⟶ X⟦(1 : ℤ)⟧) (u : Z ⟶ Z') (hu : u ≫ g = f) :
    (D.dualTriangle (D.dualTriangle (Triangle.mk a b f))).mor₃ =
      D.map (D.map u) ≫
        (D.dualTriangle (D.dualTriangle (Triangle.mk a (b ≫ u) g))).mor₃ := by
  let S := Triangle.mk a b f
  let S' := Triangle.mk a (b ≫ u) g
  let α : S ⟶ S' :=
    { hom₁ := 𝟙 X
      hom₂ := 𝟙 Y
      hom₃ := u
      comm₁ := by change a ≫ 𝟙 Y = 𝟙 X ≫ a; simp
      comm₂ := by change b ≫ u = 𝟙 Y ≫ (b ≫ u); simp
      comm₃ := by
        change f ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 X) = u ≫ g
        rw [(shiftFunctor C (1 : ℤ)).map_id, Category.comp_id]
        exact hu.symm }
  let β := D.dualTriangleFunctor.map (D.dualTriangleFunctor.map α.op).op
  have h := β.comm₃
  change _ ≫ (shiftFunctor C (1 : ℤ)).map (D.map (D.map (𝟙 X))) =
    D.map (D.map u) ≫ _ at h
  simp only [D.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- Checking the bidual square on one invertible connecting arrow suffices
for every connecting arrow with the same first object. -/
theorem bidualConnecting_of_iso {X Z₀ : C} (g : Z₀ ⟶ X⟦(1 : ℤ)⟧) [IsIso g]
    (hg : BidualConnecting D g) {Z : C} (f : Z ⟶ X⟦(1 : ℤ)⟧) :
    BidualConnecting D f := by
  let u : Z ⟶ Z₀ := f ≫ inv g
  have hu : u ≫ g = f := by simp [u]
  have hd := doubleDual_connecting_natural D (0 : X ⟶ 0) (0 : (0 : C) ⟶ Z)
    f g u hu
  change f ≫ (shiftFunctor C (1 : ℤ)).map (D.eta X).hom = _
  rw [hd]
  change f ≫ (shiftFunctor C (1 : ℤ)).map (D.eta X).hom =
    (D.eta Z).hom ≫ D.map (D.map u) ≫
      (D.dualTriangle (D.dualTriangle
        (Triangle.mk (0 : X ⟶ 0) (0 : (0 : C) ⟶ Z₀) g))).mor₃
  let δ := (D.dualTriangle (D.dualTriangle
    (Triangle.mk (0 : X ⟶ 0) (0 : (0 : C) ⟶ Z₀) g))).mor₃
  calc
    _ = (u ≫ g) ≫ (shiftFunctor C (1 : ℤ)).map (D.eta X).hom := by rw [hu]
    _ = u ≫ (g ≫ (shiftFunctor C (1 : ℤ)).map (D.eta X).hom) := Category.assoc _ _ _
    _ = u ≫ ((D.eta Z₀).hom ≫ δ) := congrArg (fun z => u ≫ z) hg
    _ = (u ≫ (D.eta Z₀).hom) ≫ δ := (Category.assoc _ _ _).symm
    _ = ((D.eta Z).hom ≫ D.map (D.map u)) ≫ δ :=
      congrArg (fun z => z ≫ δ) (D.bidual_naturality u)
    _ = _ := Category.assoc _ _ _

section Images

variable {B : Type 1} [Category.{1} B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  (E : Duality B) [E.functor.CommShift ℤ]
  (F : DualityFunctor D E) [F.functor.CommShift ℤ] [F.Exact] [D.Exact]

/-- Exact duality transport carries the bidual square onto every image triangle,
even before exactness of the target duality has been established. -/
theorem bidual_square_on_image (S : Triangle C) :
    (F.functor.mapTriangle.obj S).mor₃ ≫
        (shiftFunctor B (1 : ℤ)).map (E.eta (F.functor.obj S.obj₁)).hom =
      (E.eta (F.functor.obj S.obj₃)).hom ≫
        (E.dualTriangle (E.dualTriangle (F.functor.mapTriangle.obj S))).mor₃ := by
  let c₁ := F.dualTriangleComparison S
  let c₂ := F.dualTriangleComparison (D.dualTriangle S)
  let k := F.functor.mapTriangle.mapIso (D.bidualTriangleIso S) ≪≫ c₂ ≪≫
    (E.dualTriangleFunctor.mapIso c₁.op).symm
  have hk₁ : k.hom.hom₁ = (E.eta (F.functor.obj S.obj₁)).hom := by
    change F.functor.map (D.eta S.obj₁).hom ≫
      (F.compare (D.obj S.obj₁)).hom ≫ E.map (F.compare S.obj₁).inv = _
    rw [← Category.assoc, F.coherent S.obj₁, Category.assoc, ← E.map_comp,
      Iso.inv_hom_id, E.map_id, Category.comp_id]
  have hk₃ : k.hom.hom₃ = (E.eta (F.functor.obj S.obj₃)).hom := by
    change F.functor.map (D.eta S.obj₃).hom ≫
      (F.compare (D.obj S.obj₃)).hom ≫ E.map (F.compare S.obj₃).inv = _
    rw [← Category.assoc, F.coherent S.obj₃, Category.assoc, ← E.map_comp,
      Iso.inv_hom_id, E.map_id, Category.comp_id]
  have h := k.hom.comm₃
  rw [hk₁, hk₃] at h
  exact h

end Images

end
end Submission.Obl.hs304_semialgebraic_continuous_local_evaluation
