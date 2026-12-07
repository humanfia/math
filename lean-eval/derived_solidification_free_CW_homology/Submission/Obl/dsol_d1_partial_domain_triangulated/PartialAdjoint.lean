import Mathlib

/-!
# The domain of the partial left adjoint of a triangulated functor is triangulated

Let `F : D ⥤ C` be a triangulated functor between pretriangulated categories.
The objects `X : C` such that `F ⋙ coyoneda.obj (op X)` is corepresentable
(Mathlib's `F.leftAdjointObjIsDefined`) form a triangulated subcategory of `C`:

* it contains `0` (corepresented by `0`);
* it is stable under shifts (if `U` corepresents `X`, then `U⟦n⟧` corepresents `X⟦n⟧`);
* given a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` where `X₁` and `X₂` are
  corepresented by `U₁` and `U₂`, the map `X₁ ⟶ X₂` induces `u : U₁ ⟶ U₂`; a cone `W`
  of `u` corepresents `X₃` (five lemma on the long exact `Hom(-, Y)` sequences).

We phrase corepresentability through universal arrows `η : X ⟶ F.obj U`
(`IsUniversalArrow`), i.e. morphisms such that `b ↦ η ≫ F.map b` is a bijection
`(U ⟶ Y) → (X ⟶ F.obj Y)` for all `Y`.
-/

namespace Submission.Obl.dsol_d1_partial_domain_triangulated

open CategoryTheory Category Limits Preadditive Pretriangulated ZeroObject Opposite

section

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (F : D ⥤ C)

/-- A morphism `η : X ⟶ F.obj U` is a universal arrow if every morphism `X ⟶ F.obj Y`
factors uniquely as `η ≫ F.map b` with `b : U ⟶ Y`. -/
def IsUniversalArrow {X : C} {U : D} (η : X ⟶ F.obj U) : Prop :=
  ∀ Y : D, Function.Bijective (fun b : U ⟶ Y => η ≫ F.map b)

/-- `F.leftAdjointObjIsDefined X` holds iff there is a universal arrow from `X` to `F`. -/
lemma leftAdjointObjIsDefined_iff_exists_isUniversalArrow (X : C) :
    F.leftAdjointObjIsDefined X ↔ ∃ (U : D) (η : X ⟶ F.obj U), IsUniversalArrow F η := by
  rw [Functor.leftAdjointObjIsDefined_iff]
  constructor
  · rintro ⟨⟨U, ⟨e⟩⟩⟩
    refine ⟨U, e.homEquiv (𝟙 U), fun Y => ?_⟩
    have h : ∀ b : U ⟶ Y, e.homEquiv (𝟙 U) ≫ F.map b = e.homEquiv b := fun b => by
      rw [e.homEquiv_eq b]
      rfl
    constructor
    · intro b b' hbb'
      apply e.homEquiv.injective
      simp only at hbb'
      rw [← h b, ← h b', hbb']
    · intro z
      refine ⟨e.homEquiv.symm z, ?_⟩
      simp only
      rw [h]
      exact e.homEquiv.apply_symm_apply z
  · rintro ⟨U, η, hη⟩
    exact ⟨U, ⟨{ homEquiv := fun {Y} => Equiv.ofBijective _ (hη Y)
                 homEquiv_comp := fun g f => by simp }⟩⟩

/-- Shifting a universal arrow gives a universal arrow. -/
lemma IsUniversalArrow.shift [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ]
    {X : C} {U : D} {η : X ⟶ F.obj U} (hη : IsUniversalArrow F η) (n : ℤ) : IsUniversalArrow F (η⟦n⟧' ≫ (F.commShiftIso n).inv.app U) := by
  intro Y
  let ε : (Y⟦-n⟧)⟦n⟧ ≅ Y := (shiftFunctorCompIsoId D (-n) n (neg_add_cancel n)).app Y
  let k : (F.obj (Y⟦-n⟧))⟦n⟧ ≅ F.obj Y :=
    ((F.commShiftIso n).app (Y⟦-n⟧)).symm ≪≫ F.mapIso ε
  let e₁ : (U ⟶ Y⟦-n⟧) → (U⟦n⟧ ⟶ Y) := fun c => c⟦n⟧' ≫ ε.hom
  have he₁ : Function.Bijective e₁ := by
    have h1 : Function.Bijective (fun c : U ⟶ Y⟦-n⟧ => c⟦n⟧') :=
      ⟨(shiftFunctor D n).map_injective, (shiftFunctor D n).map_surjective⟩
    have h2 : Function.Bijective (fun c : U⟦n⟧ ⟶ (Y⟦-n⟧)⟦n⟧ => c ≫ ε.hom) :=
      Function.bijective_iff_has_inverse.2
        ⟨fun c => c ≫ ε.inv, fun c => by simp, fun c => by simp⟩
    exact h2.comp h1
  rw [← Function.Bijective.of_comp_iff _ he₁]
  have : ((fun b : U⟦n⟧ ⟶ Y => (η⟦n⟧' ≫ (F.commShiftIso n).inv.app U) ≫ F.map b) ∘ e₁) =
      (fun z => z ≫ k.hom) ∘ (fun w : X ⟶ F.obj (Y⟦-n⟧) => w⟦n⟧') ∘
        (fun c => η ≫ F.map c) := by
    funext c
    simp [e₁, k, ε]
  rw [this]
  refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ (hη _))
  · exact Function.bijective_iff_has_inverse.2
      ⟨fun z => z ≫ k.inv, fun z => by simp, fun z => by simp⟩
  · exact ⟨(shiftFunctor C n).map_injective, (shiftFunctor C n).map_surjective⟩

/-- The zero morphism `0 ⟶ F.obj 0` is a universal arrow. -/
lemma isUniversalArrow_zero [HasZeroObject C] [HasZeroMorphisms C] [HasZeroObject D]
    [HasZeroMorphisms D] : IsUniversalArrow F (0 : (0 : C) ⟶ F.obj 0) := fun _ =>
  ⟨fun a b _ => (isZero_zero D).eq_of_src a b,
    fun _ => ⟨0, (isZero_zero C).eq_of_src _ _⟩⟩

end

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : D ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]

/-- Given a distinguished triangle `T` such that `T.obj₁` and `T.obj₂` have universal arrows
to `F`, then so does `T.obj₃`. -/
lemma exists_isUniversalArrow_obj₃ (T : Triangle C) (hT : T ∈ distTriang C)
    {U₁ U₂ : D} {η₁ : T.obj₁ ⟶ F.obj U₁} {η₂ : T.obj₂ ⟶ F.obj U₂}
    (h₁ : IsUniversalArrow F η₁) (h₂ : IsUniversalArrow F η₂) :
    ∃ (W : D) (η₃ : T.obj₃ ⟶ F.obj W), IsUniversalArrow F η₃ := by
  obtain ⟨u, hu⟩ := (h₁ U₂).2 (T.mor₁ ≫ η₂)
  simp only at hu
  obtain ⟨W, v, w, hTU⟩ := distinguished_cocone_triangle u
  obtain ⟨η₃, hη₃₁, hη₃₂⟩ := complete_distinguished_triangle_morphism T
    (F.mapTriangle.obj (Triangle.mk u v w)) hT (F.map_distinguished _ hTU) η₁ η₂ hu.symm
  simp only [Functor.mapTriangle_obj, Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃,
    Triangle.mk_mor₁, Triangle.mk_mor₂, Triangle.mk_mor₃] at hη₃₁ hη₃₂
  have hθ₁ := h₁.shift F 1
  have hθ₂ := h₂.shift F 1
  have key₁ : T.mor₃ ≫ (η₁⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app U₁) =
      η₃ ≫ F.map w := by
    rw [← assoc, hη₃₂]
    simp
  have key₂ : T.mor₁⟦(1 : ℤ)⟧' ≫ (η₂⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app U₂) =
      (η₁⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app U₁) ≫ F.map (u⟦(1 : ℤ)⟧') := by
    rw [← assoc, ← Functor.map_comp, ← hu]
    simp
  refine ⟨W, η₃, fun Y => ⟨?_, ?_⟩⟩
  · -- injectivity
    intro a a' haa'
    simp only at haa'
    rw [← sub_eq_zero]
    have h0 : η₃ ≫ F.map (a - a') = 0 := by
      rw [F.map_sub, comp_sub, haa', sub_self]
    generalize a - a' = a'' at h0 ⊢
    have h1 : v ≫ a'' = 0 := by
      apply (h₂ Y).1
      simp only [Functor.map_comp, Functor.map_zero, comp_zero]
      rw [← assoc, ← hη₃₁, assoc, h0, comp_zero]
    obtain ⟨b, rfl⟩ : ∃ b : U₁⟦(1 : ℤ)⟧ ⟶ Y, a'' = w ≫ b :=
      Triangle.yoneda_exact₃ _ hTU a'' h1
    have h2 : T.mor₃ ≫ ((η₁⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app U₁) ≫ F.map b) =
        0 := by
      rw [← assoc, key₁, assoc, ← Functor.map_comp]
      exact h0
    obtain ⟨d, hd⟩ : ∃ d : T.obj₂⟦(1 : ℤ)⟧ ⟶ F.obj Y,
        (η₁⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app U₁) ≫ F.map b =
          (-T.mor₁⟦(1 : ℤ)⟧') ≫ d :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) _ h2
    obtain ⟨e, rfl⟩ := (hθ₂ Y).2 d
    have h3 : b = -(u⟦(1 : ℤ)⟧' ≫ e) := by
      apply (hθ₁ Y).1
      simp only at hd ⊢
      rw [hd, Functor.map_neg, comp_neg, Functor.map_comp, ← assoc _ (F.map _), ← key₂,
        Preadditive.neg_comp]
      simp only [assoc]
    have h4 : w ≫ u⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hTU
    rw [h3, comp_neg, ← assoc, h4, zero_comp, neg_zero]
  · -- surjectivity
    intro c
    obtain ⟨b, hb⟩ := (h₂ Y).2 (T.mor₂ ≫ c)
    simp only at hb
    have h1 : u ≫ b = 0 := by
      apply (h₁ Y).1
      simp only [Functor.map_comp, Functor.map_zero, comp_zero]
      rw [← assoc, hu, assoc, hb, ← assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp]
    obtain ⟨a', ha'⟩ : ∃ a' : W ⟶ Y, b = v ≫ a' := Triangle.yoneda_exact₂ _ hTU b h1
    have h2 : T.mor₂ ≫ (η₃ ≫ F.map a' - c) = 0 := by
      rw [comp_sub, ← assoc, hη₃₁, assoc, ← Functor.map_comp, ← ha', hb, sub_self]
    obtain ⟨d, hd⟩ : ∃ d : T.obj₁⟦(1 : ℤ)⟧ ⟶ F.obj Y, η₃ ≫ F.map a' - c = T.mor₃ ≫ d :=
      Triangle.yoneda_exact₃ _ hT _ h2
    obtain ⟨e, rfl⟩ := (hθ₁ Y).2 d
    refine ⟨a' - w ≫ e, ?_⟩
    simp only at hd ⊢
    rw [Functor.map_sub, comp_sub, Functor.map_comp, ← assoc η₃, ← key₁, assoc, ← hd]
    abel

/-- The domain of definition of the partial left adjoint of a triangulated functor
is a triangulated subcategory. -/
theorem leftAdjointObjIsDefined_isTriangulated :
    (F.leftAdjointObjIsDefined).IsTriangulated := by
  have hiff := leftAdjointObjIsDefined_iff_exists_isUniversalArrow F
  have : F.leftAdjointObjIsDefined.IsStableUnderShift ℤ := ⟨fun n => ⟨fun X hX => by
    obtain ⟨U, η, hη⟩ := (hiff X).1 hX
    exact (hiff _).2 ⟨_, _, hη.shift F n⟩⟩⟩
  have : F.leftAdjointObjIsDefined.IsTriangulatedClosed₃ := ⟨fun T hT h₁ h₂ => by
    obtain ⟨U₁, η₁, hη₁⟩ := (hiff _).1 h₁
    obtain ⟨U₂, η₂, hη₂⟩ := (hiff _).1 h₂
    obtain ⟨W, η₃, hη₃⟩ := exists_isUniversalArrow_obj₃ F T hT hη₁ hη₂
    exact ObjectProperty.le_isoClosure _ _ ((hiff _).2 ⟨W, η₃, hη₃⟩)⟩
  have : F.leftAdjointObjIsDefined.ContainsZero :=
    ⟨⟨0, isZero_zero C, (hiff 0).2 ⟨0, 0, isUniversalArrow_zero F⟩⟩⟩
  have : F.leftAdjointObjIsDefined.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃
  exact {}

end Submission.Obl.dsol_d1_partial_domain_triangulated
