-- Adapted from: here:o200
-- Finite coefficient and reflection helpers developed by x0769.
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false

namespace Submission.Lib.HS304FiniteCoefficientForms

open CategoryTheory

noncomputable section

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {G X Y : C}
  (i : ι → (G ⟶ X)) (p : ι → (X ⟶ G))
  (j : κ → (G ⟶ Y)) (q : κ → (Y ⟶ G))
  (hX : ∑ a, p a ≫ i a = 𝟙 X) (hY : ∑ b, q b ≫ j b = 𝟙 Y)

include i p j q hX hY

/-- Finite split resolutions of source and target recover a morphism from
its entries between copies of the generator. -/
theorem finiteGenerator_expansion (f : X ⟶ Y) :
    f = ∑ a, ∑ b, p a ≫ (i a ≫ f ≫ q b) ≫ j b := by
  calc
    f = (𝟙 X) ≫ f ≫ (𝟙 Y) := by simp
    _ = (∑ a, p a ≫ i a) ≫ f ≫ (∑ b, q b ≫ j b) := by rw [hX, hY]
    _ = _ := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [Finset.sum_comm]

theorem finiteGenerator_hom_ext {f g : X ⟶ Y}
    (h : ∀ a b, i a ≫ f ≫ q b = i a ≫ g ≫ q b) : f = g := by
  rw [finiteGenerator_expansion i p j q hX hY f,
    finiteGenerator_expansion i p j q hX hY g]
  simp only [h]

/-- Fullness on the generator extends to every pair of objects with finite
split resolutions by copies of it. -/
theorem finiteGenerator_map_surjective (F : C ⥤ B) [F.Additive]
    (hG : Function.Surjective (F.map (X := G) (Y := G))) :
    Function.Surjective (F.map (X := X) (Y := Y)) := by
  intro f
  choose a ha using fun x y => hG (F.map (i x) ≫ f ≫ F.map (q y))
  refine ⟨∑ x, ∑ y, p x ≫ a x y ≫ j y, ?_⟩
  have hFX : ∑ a, F.map (p a) ≫ F.map (i a) = 𝟙 (F.obj X) := by
    simpa only [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using congrArg F.map hX
  have hFY : ∑ b, F.map (q b) ≫ F.map (j b) = 𝟙 (F.obj Y) := by
    simpa only [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using congrArg F.map hY
  calc
    _ = ∑ x, ∑ y, F.map (p x) ≫ (F.map (i x) ≫ f ≫ F.map (q y)) ≫ F.map (j y) := by
      simp only [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_comp, ha]
    _ = f := (finiteGenerator_expansion (fun x => F.map (i x)) (fun x => F.map (p x))
      (fun y => F.map (j y)) (fun y => F.map (q y)) hFX hFY f).symm

/-- Faithfulness on the generator extends across the same finite split
resolutions. No linearity or choice of coordinates in the target is needed. -/
theorem finiteGenerator_map_injective (F : C ⥤ B)
    (hG : Function.Injective (F.map (X := G) (Y := G))) :
    Function.Injective (F.map (X := X) (Y := Y)) := by
  intro f g hfg
  apply finiteGenerator_hom_ext i p j q hX hY
  intro a b
  apply hG
  simpa only [CategoryTheory.Functor.map_comp] using
    congrArg (fun z => F.map (i a) ≫ z ≫ F.map (q b)) hfg

end
end Submission.Lib.HS304FiniteCoefficientForms
