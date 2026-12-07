import Submission.Obl.hs304_dense_witt_doubling.SumTriangles
import Submission.Lib.HS304SheafWitt.Forms

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_dense_witt_doubling

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]

noncomputable section

/-- A retract has an actual complement in a pretriangulated category. -/
theorem retract_has_complement {X Y : C} (r : Retract X Y) :
    ∃ Z : C, Nonempty (Y ≅ X ⊞ Z) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle r.i
  have hz : h = 0 := Triangle.mor₃_eq_zero_of_mono₁ _ hT (by dsimp; infer_instance)
  obtain ⟨e, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT hz
  exact ⟨Z, ⟨e⟩⟩

/-- The zero summand can be removed by its canonical projection. -/
def biprodZeroIso (X : C) : X ⊞ (0 : C) ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    apply biprod.hom_ext
    · simp
    · exact (isZero_zero C).eq_of_tgt _ _
  inv_hom_id := by simp

variable (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]

/-- Closure under cones turns summand density into the shifted doubling property. -/
theorem prop_sum_shift_of_dense [P.IsTriangulatedClosed₃]
    (hdense : ∀ X : C, ∃ Y : C, P (X ⊞ Y)) (X : C) :
    P (X ⊞ X⟦(1 : ℤ)⟧) := by
  obtain ⟨Y, hY⟩ := hdense X
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle (0 : X ⟶ X)
  let T := Triangle.mk (0 : X ⟶ X) g h
  have hs : P (Z ⊞ (0 : C)) :=
    P.ext_of_isTriangulatedClosed₃ (sumTriangle T (contractibleTriangle Y))
      (sumTriangle_distinguished _ _ hT (contractible_distinguished Y)) hY hY
  have hZ : P Z := P.prop_of_iso (biprodZeroIso Z) hs
  obtain ⟨e, _⟩ := exists_iso_binaryBiproduct_of_distTriang T.rotate
    (rot_of_distTriang _ hT) (by simp [T])
  exact P.prop_of_iso e hZ

/-- Retract density suffices for the shifted doubling property. -/
theorem prop_sum_shift_of_retract_dense [P.IsTriangulatedClosed₃]
    (hdense : ∀ X : C, ∃ Y : C, P Y ∧ Nonempty (Retract X Y)) (X : C) :
    P (X ⊞ X⟦(1 : ℤ)⟧) := by
  apply prop_sum_shift_of_dense P ?_ X
  intro X
  obtain ⟨Y, hY, ⟨r⟩⟩ := hdense X
  obtain ⟨Z, ⟨e⟩⟩ := retract_has_complement r
  exact ⟨Z, P.prop_of_iso e hY⟩

variable {A : Type*} [Category A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]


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

/-- Objects of the replete essential image, with the isomorphism directed into the image. -/
def Good (F : A ⥤ C) (Y : C) : Prop := ∃ X : A, Nonempty (Y ≅ F.obj X)

theorem good_iff_essImage (F : A ⥤ C) (Y : C) : Good F Y ↔ F.essImage Y := by
  constructor <;> rintro ⟨X, ⟨e⟩⟩ <;> exact ⟨X, ⟨e.symm⟩⟩

theorem good_obj (F : A ⥤ C) (X : A) : Good F (F.obj X) := ⟨X, ⟨Iso.refl _⟩⟩

theorem good_of_iso (F : A ⥤ C) {X Y : C} (e : X ≅ Y) (hX : Good F X) :
    Good F Y := by
  obtain ⟨Z, ⟨i⟩⟩ := hX
  exact ⟨Z, ⟨e.symm ≪≫ i⟩⟩

section Functor
variable (F : A ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]

/-- Objects in the essential image are closed under binary sums. -/
theorem good_biprod (Y Z : C) (hY : Good F Y) (hZ : Good F Z) : Good F (Y ⊞ Z) := by
  rw [good_iff_essImage] at hY hZ ⊢
  exact F.essImage.ext_of_isTriangulatedClosed₂ _
    (binaryBiproductTriangle_distinguished Y Z) hY hZ

theorem good_shift (n : ℤ) (Y : C) (hY : Good F Y) : Good F (Y⟦n⟧) := by
  rw [good_iff_essImage] at hY ⊢
  exact F.essImage.le_shift n Y hY

theorem good_obj₃ (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : Good F T.obj₁) (h₂ : Good F T.obj₂) : Good F T.obj₃ := by
  rw [good_iff_essImage] at h₁ h₂ ⊢
  exact F.essImage.ext_of_isTriangulatedClosed₃ T hT h₁ h₂

/-- A summand can be cancelled when the sum and the complementary summand are in the image. -/
theorem good_cancel (Y W : C) (hYW : Good F (Y ⊞ W)) (hW : Good F W) : Good F Y := by
  rw [good_iff_essImage] at hYW hW ⊢
  exact F.essImage.ext_of_isTriangulatedClosed₁ _
    (binaryBiproductTriangle_distinguished Y W) hYW hW

theorem good_add_shift
    (hdense : ∀ Y : C, ∃ X : A, Nonempty (Retract Y (F.obj X))) (Y : C) :
    Good F (Y ⊞ Y⟦(1 : ℤ)⟧) := by
  rw [good_iff_essImage]
  apply prop_sum_shift_of_retract_dense F.essImage ?_ Y
  intro Z
  obtain ⟨X, hX⟩ := hdense Z
  exact ⟨F.obj X, F.obj_mem_essImage X, hX⟩

/-- The negative shift version follows by applying the positive shift result one degree earlier. -/
theorem good_add_neg_shift
    (hdense : ∀ Y : C, ∃ X : A, Nonempty (Retract Y (F.obj X))) (Y : C) :
    Good F (Y ⊞ Y⟦(-1 : ℤ)⟧) := by
  apply good_of_iso F
    (biprod.mapIso (Iso.refl (Y⟦(-1 : ℤ)⟧))
      ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by decide)).app Y) ≪≫
      biprod.braiding _ _)
  exact good_add_shift F hdense (Y⟦(-1 : ℤ)⟧)


/-- The stabilized lagrangian of a doubled form also lies in the image. The argument
uses a cone followed by cancellation of a shifted direct sum. -/
theorem good_lagrangian_object
    (hdense : ∀ Y : C, ∃ X : A, Nonempty (Retract Y (F.obj X)))
    (T : Triangle C) (hT : T ∈ distTriang C) :
    Good F (((T.obj₁ ⊞ T.obj₁) ⊞ T.obj₂⟦(1 : ℤ)⟧) ⊞
      (T.obj₃ ⊞ T.obj₁⟦(1 : ℤ)⟧)) := by
  obtain ⟨Z, g, h, hS⟩ := distinguished_cocone_triangle
    (0 : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₂⟦(1 : ℤ)⟧)
  let S := Triangle.mk (0 : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₂⟦(1 : ℤ)⟧) g h
  have hsum : Good F (T.obj₃ ⊞ Z) := good_obj₃ F (sumTriangle T S)
    (sumTriangle_distinguished T S hT hS)
    (good_add_shift F hdense T.obj₁) (good_add_shift F hdense T.obj₂)
  obtain ⟨e, _⟩ := exists_iso_binaryBiproduct_of_distTriang S.rotate
    (rot_of_distTriang S hS) (by simp [S])
  have hK : Good F (T.obj₃ ⊞ (T.obj₂⟦(1 : ℤ)⟧ ⊞ T.obj₁⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧)) :=
    good_of_iso F (biprod.mapIso (Iso.refl T.obj₃) e) hsum
  have hL := good_add_shift F hdense T.obj₁
  have hLL := good_biprod F _ _ hL hL
  have hbig := good_biprod F _ _ hK hLL
  have hfinal := good_of_iso F
    (lagrangianObjectShuffle T.obj₁ (T.obj₂⟦(1 : ℤ)⟧) T.obj₃
      (T.obj₁⟦(1 : ℤ)⟧) (T.obj₁⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧)) hbig
  exact good_cancel F _ _ hfinal (good_add_shift F hdense (T.obj₁⟦(1 : ℤ)⟧))

theorem essImage_lagrangian_object
    (hdense : ∀ Y : C, ∃ X : A, Nonempty (Retract Y (F.obj X)))
    (T : Triangle C) (hT : T ∈ distTriang C) :
    F.essImage (((T.obj₁ ⊞ T.obj₁) ⊞ T.obj₂⟦(1 : ℤ)⟧) ⊞
      (T.obj₃ ⊞ T.obj₁⟦(1 : ℤ)⟧)) :=
  (good_iff_essImage F _).mp (good_lagrangian_object F hdense T hT)

end Functor

section Native
variable (DA : Submission.Lib.HS304SheafWitt.Duality A)
  (DC : Submission.Lib.HS304SheafWitt.Duality C)
  (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor DA DC)

/-- Every object plus its shift lies in the essential image of a full exact dense functor. -/
theorem essImage_sum_shift [F.functor.Full]
    (hdense : ∀ Y : C, ∃ X : A, Nonempty (Retract Y (F.functor.obj X))) (Y : C) :
    F.functor.essImage (Y ⊞ Y⟦(1 : ℤ)⟧) := by
  letI := F.commShift
  letI : F.functor.IsTriangulated := ⟨F.distinguished⟩
  apply prop_sum_shift_of_retract_dense F.functor.essImage ?_ Y
  intro Z
  obtain ⟨X, hX⟩ := hdense Z
  exact ⟨F.functor.obj X, F.functor.obj_mem_essImage X, hX⟩

end Native
end
end Submission.Obl.hs304_dense_witt_doubling
