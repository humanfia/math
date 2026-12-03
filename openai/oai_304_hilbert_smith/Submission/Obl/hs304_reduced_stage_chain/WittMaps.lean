import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Lib.HS304WittKernel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false

/-!
# Equalities of native Witt maps from isometries of mapped forms

Stated for abstract categories, so that concrete instances only need unifying once.
-/

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt

noncomputable section

section Generic

variable {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
  [Preadditive C₁] [Preadditive C₂] [Preadditive C₃] [Preadditive C₄]
  [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift C₃ ℤ] [HasShift C₄ ℤ]
  [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject C₃] [HasZeroObject C₄]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
  [∀ n : ℤ, (shiftFunctor C₃ n).Additive] [∀ n : ℤ, (shiftFunctor C₄ n).Additive]
  [Pretriangulated C₁] [Pretriangulated C₂] [Pretriangulated C₃] [Pretriangulated C₄]
  [HasBinaryBiproducts C₁] [HasBinaryBiproducts C₂] [HasBinaryBiproducts C₃]
  [HasBinaryBiproducts C₄]
  {D₁ : Duality C₁} {D₂ : Duality C₂} {D₃ : Duality C₃} {D₄ : Duality C₄}

/-- Two Witt maps agree when the mapped forms are isometric. -/
theorem nativeMap_eq_of_isometry (F G : ExactDualityFunctor D₁ D₂)
    (e : ∀ X : D₁.Form, (F.toDualityFunctor.mapForm X).Isometry (G.toDualityFunctor.mapForm X))
    (x : WittGroup D₁) : nativeMapWittGroup F x = nativeMapWittGroup G x := by
  obtain ⟨X, rfl⟩ := Submission.Lib.HS304WittKernel.wittClass_surjective D₁ x
  rw [nativeMapWittGroup_class, nativeMapWittGroup_class]
  exact nativeWittClass_isometry D₂ (e X)

/-- A composite of Witt maps is a third Witt map when the mapped forms are isometric. -/
theorem nativeMap_comp_eq_of_isometry (F : ExactDualityFunctor D₁ D₂)
    (G : ExactDualityFunctor D₂ D₃) (K : ExactDualityFunctor D₁ D₃)
    (e : ∀ X : D₁.Form, (G.toDualityFunctor.mapForm (F.toDualityFunctor.mapForm X)).Isometry
      (K.toDualityFunctor.mapForm X))
    (x : WittGroup D₁) : nativeMapWittGroup G (nativeMapWittGroup F x) = nativeMapWittGroup K x := by
  obtain ⟨X, rfl⟩ := Submission.Lib.HS304WittKernel.wittClass_surjective D₁ x
  rw [nativeMapWittGroup_class, nativeMapWittGroup_class, nativeMapWittGroup_class]
  exact nativeWittClass_isometry D₃ (e X)

/-- As before, with the isometry only after a full faithful inclusion. -/
theorem nativeMap_comp_eq_of_isometry_after (F : ExactDualityFunctor D₁ D₂)
    (G : ExactDualityFunctor D₂ D₃) (K : ExactDualityFunctor D₁ D₃) (J : ExactDualityFunctor D₃ D₄)
    [J.functor.Full] [J.functor.Faithful]
    (e : ∀ X : D₁.Form, (J.toDualityFunctor.mapForm
        (G.toDualityFunctor.mapForm (F.toDualityFunctor.mapForm X))).Isometry
      (J.toDualityFunctor.mapForm (K.toDualityFunctor.mapForm X)))
    (x : WittGroup D₁) : nativeMapWittGroup G (nativeMapWittGroup F x) = nativeMapWittGroup K x :=
  nativeMap_comp_eq_of_isometry F G K
    (fun X => nativeReflectIsometry J.toDualityFunctor (e X)) x

/-- Classes with isometric images under a full faithful functor agree. -/
theorem wittClass_eq_of_isometry_after (J : ExactDualityFunctor D₁ D₂)
    [J.functor.Full] [J.functor.Faithful] {X Y : D₁.Form}
    (e : (J.toDualityFunctor.mapForm X).Isometry (J.toDualityFunctor.mapForm Y)) :
    wittClass D₁ X = wittClass D₁ Y :=
  nativeWittClass_isometry D₁ (nativeReflectIsometry J.toDualityFunctor e)

end Generic

section Algebra

variable {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]

/-- A map with a section whose composite is bijective, and onto which every element
is reached through the section, is bijective. -/
theorem bijective_of_section (aug : G₁ →+ G₂) (sec : G₂ →+ G₁)
    (hb : Function.Bijective (aug.comp sec)) (hs : ∀ x, ∃ y, x = sec y) :
    Function.Bijective aug := by
  refine ⟨fun x x' hxx' => ?_, fun z => ?_⟩
  · obtain ⟨y, rfl⟩ := hs x
    obtain ⟨y', rfl⟩ := hs x'
    exact congrArg sec (hb.1 hxx')
  · obtain ⟨y, hy⟩ := hb.2 z
    exact ⟨sec y, hy⟩

/-- A map is onto when its composite with one section is another section reaching everything. -/
theorem surjective_of_sections (n : G₁ →+ G₂) (sec₁ : G₃ →+ G₁) (sec₂ : G₃ →+ G₂)
    (h : ∀ y, n (sec₁ y) = sec₂ y) (hs : ∀ x, ∃ y, x = sec₂ y) : Function.Surjective n := by
  intro x
  obtain ⟨y, rfl⟩ := hs x
  exact ⟨sec₁ y, h y⟩

/-- `e = a + b'` and `c + b' = 0` give `e = a - c`. -/
theorem eq_sub_of_add_eq (e a b' c : G₁) (h1 : e = a + b') (h2 : c + b' = 0) : e = a - c := by
  rw [h1, sub_eq_add_neg, eq_neg_of_add_eq_zero_right h2]

/-- A map is injective when a later map sends it to an injective one. -/
theorem injective_of_comp_eq (f : G₁ →+ G₂) (g : G₂ →+ G₃) (h : G₁ →+ G₃)
    (hfg : ∀ y, g (f y) = h y) (hh : Function.Injective h) : Function.Injective f :=
  fun y y' hyy' => hh (by rw [← hfg, ← hfg, hyy'])

end Algebra

end
end Submission.Obl.hs304_reduced_stage_chain
