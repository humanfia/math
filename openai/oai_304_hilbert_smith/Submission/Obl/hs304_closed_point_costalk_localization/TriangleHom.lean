import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SingleTrianglePlus

set_option autoImplicit false

namespace Submission.Obl.hs304_closed_point_costalk_localization

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

section triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- The two relevant terms of the contravariant Hom sequence of a triangle. -/
lemma triangleHom_subsingleton (T : Triangle C) (hT : T ∈ distTriang C) (B : C)
    (hzero : Subsingleton (T.obj₂ ⟶ B⟦(1 : ℤ)⟧))
    (hsurj : Function.Surjective (fun f : T.obj₂ ⟶ B => T.mor₁ ≫ f)) :
    Subsingleton (T.obj₃ ⟶ B⟦(1 : ℤ)⟧) := by
  suffices h : ∀ f : T.obj₃ ⟶ B⟦(1 : ℤ)⟧, f = 0 by
    exact ⟨fun f g => (h f).trans (h g).symm⟩
  intro f
  obtain ⟨g, hg⟩ := T.yoneda_exact₃ hT f (hzero.elim _ _)
  obtain ⟨g₀, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective g
  obtain ⟨k, rfl⟩ := hsurj g₀
  rw [hg, Functor.map_comp, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, zero_comp]

/-- The preceding triangle argument with the literal degrees `t - 1` and `t`. -/
lemma triangleHom_subsingleton_shift (T : Triangle C) (hT : T ∈ distTriang C)
    (A : C) (t : ℤ) (hzero : Subsingleton (T.obj₂ ⟶ A⟦t⟧))
    (hsurj : Function.Surjective (fun f : T.obj₂ ⟶ A⟦t - 1⟧ => T.mor₁ ≫ f)) :
    Subsingleton (T.obj₃ ⟶ A⟦t⟧) := by
  let e : A⟦t⟧ ≅ (A⟦t - 1⟧)⟦(1 : ℤ)⟧ :=
    (shiftFunctorAdd' C (t - 1) 1 t (by omega)).app A
  have hz : Subsingleton (T.obj₂ ⟶ (A⟦t - 1⟧)⟦(1 : ℤ)⟧) :=
    ⟨fun f g => by
      apply (cancel_mono e.inv).1
      exact hzero.elim _ _⟩
  have hp := triangleHom_subsingleton T hT (A⟦t - 1⟧) hz hsurj
  exact ⟨fun f g => by
    apply (cancel_mono e.hom).1
    exact hp.elim _ _⟩

end triangulated

variable {C : Type*} [Category* C]

/-- Surjectivity of restriction transfers to precomposition when the first object
is supported in the open and the first arrow restricts to an isomorphism. -/
lemma precomp_surjective_of_restriction {D : Type*} [Category* D] (F : C ⥤ D)
    {K A B : C} (a : K ⟶ A) [IsIso (F.map a)]
    (hK : Function.Bijective (F.map : (K ⟶ B) → _))
    (hA : Function.Surjective (F.map : (A ⟶ B) → _)) :
    Function.Surjective (fun f : A ⟶ B => a ≫ f) := by
  intro g
  obtain ⟨f, hf⟩ := hA (inv (F.map a) ≫ F.map g)
  refine ⟨f, hK.1 ?_⟩
  rw [Functor.map_comp, hf, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- A natural isomorphism transports surjectivity on a literal Hom map. -/
lemma map_surjective_of_natIso {D : Type*} [Category* D] {F G : C ⥤ D}
    (e : F ≅ G) {A B : C} (h : Function.Surjective (F.map : (A ⟶ B) → _)) :
    Function.Surjective (G.map : (A ⟶ B) → _) := by
  intro g
  obtain ⟨f, hf⟩ := h ((e.app A).hom ≫ g ≫ (e.app B).inv)
  refine ⟨f, ?_⟩
  apply (cancel_epi (e.app A).hom).1
  change e.hom.app A ≫ G.map f = e.hom.app A ≫ g
  rw [← e.hom.naturality f, hf]
  simp

end
end Submission.Obl.hs304_closed_point_costalk_localization
