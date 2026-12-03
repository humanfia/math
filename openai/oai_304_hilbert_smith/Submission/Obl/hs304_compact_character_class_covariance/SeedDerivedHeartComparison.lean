-- Adapted from o215/x1007, commit72a5091 (leaf commit7ecb9aa4), Submission/Obl/hs304_canonical_orbit_spectral_forms/DerivedHeartComparison.lean.
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Linear.LinearFunctor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory

noncomputable section

section Adjunction

variable {C D C' D' : Type*}
  [Category* C] [Category* D] [Category* C'] [Category* D']
  {L : C ⥤ D} {F : D ⥤ C} (a : L ⊣ F)
  {L' : C' ⥤ D'} {R : D' ⥤ C'} (b : L' ⊣ R)
  (S : C ⥤ C') (T : D ⥤ D') [T.Full] [T.Faithful]
  (e : S ⋙ L' ≅ L ⋙ T)

/-- Restrict an adjunction to fully faithfully embedded ordinary objects.
No exactness of the right adjoint is required. -/
def heartHomEquiv (B : C) (A : D) :
    (S.obj B ⟶ R.obj (T.obj A)) ≃ (B ⟶ F.obj A) :=
  ((b.homEquiv (S.obj B) (T.obj A)).symm.trans
    ((Iso.homCongr (e.app B) (Iso.refl (T.obj A))).trans
      (((Functor.FullyFaithful.ofFullyFaithful T).homEquiv).symm.trans
        (a.homEquiv B A))))

theorem heartHomEquiv_apply {B : C} {A : D}
    (g : S.obj B ⟶ R.obj (T.obj A)) :
    heartHomEquiv a b S T e B A g =
      a.homEquiv B A
        (T.preimage ((e.app B).inv ≫ (b.homEquiv (S.obj B) (T.obj A)).symm g)) := by
  simp [heartHomEquiv, Iso.homCongr, Functor.FullyFaithful.homEquiv,
    Functor.FullyFaithful.ofFullyFaithful]

theorem heartHomEquiv_naturality_left {B B' : C} (f : B' ⟶ B) {A : D}
    (g : S.obj B ⟶ R.obj (T.obj A)) :
    heartHomEquiv a b S T e B' A (S.map f ≫ g) =
      f ≫ heartHomEquiv a b S T e B A g := by
  rw [heartHomEquiv_apply, heartHomEquiv_apply]
  rw [b.homEquiv_naturality_left_symm]
  change a.homEquiv B' A (T.preimage ((e.app B').inv ≫ L'.map (S.map f) ≫ _)) = _
  have he : (e.app B').inv ≫ L'.map (S.map f) =
      T.map (L.map f) ≫ (e.app B).inv := (e.inv.naturality f).symm
  rw [← Category.assoc, he, Category.assoc]
  change a.homEquiv B' A (T.preimage (T.map (L.map f) ≫ _)) = _
  rw [T.preimage_comp, T.preimage_map, a.homEquiv_naturality_left]

theorem heartHomEquiv_naturality_right {B : C} {A A' : D} (f : A ⟶ A')
    (g : S.obj B ⟶ R.obj (T.obj A)) :
    heartHomEquiv a b S T e B A' (g ≫ R.map (T.map f)) =
      heartHomEquiv a b S T e B A g ≫ F.map f := by
  rw [heartHomEquiv_apply, heartHomEquiv_apply]
  rw [b.homEquiv_naturality_right_symm]
  change a.homEquiv B A' (T.preimage ((e.app B).inv ≫ _ ≫ T.map f)) = _
  rw [← Category.assoc, T.preimage_comp, T.preimage_map,
    a.homEquiv_naturality_right]

/-- The comparison from an ordinary right-adjoint value to the ambient one,
specified by adjunction and coefficient one. -/
def heartComparison (A : D) :
    S.obj (F.obj A) ⟶ R.obj (T.obj A) :=
  (heartHomEquiv a b S T e (F.obj A) A).symm (𝟙 (F.obj A))

theorem heartComparison_factor {A : D} {B : C}
    (f : S.obj B ⟶ R.obj (T.obj A)) :
    S.map (heartHomEquiv a b S T e B A f) ≫ heartComparison a b S T e A = f := by
  apply (heartHomEquiv a b S T e B A).injective
  rw [heartHomEquiv_naturality_left]
  simp [heartComparison]

theorem heartComparison_naturality {A A' : D} (f : A ⟶ A') :
    S.map (F.map f) ≫ heartComparison a b S T e A' =
      heartComparison a b S T e A ≫ R.map (T.map f) := by
  apply (heartHomEquiv a b S T e (F.obj A) A').injective
  rw [heartHomEquiv_naturality_left, heartHomEquiv_naturality_right]
  simp [heartComparison]

/-- The ordinary endomorphism detected by an ambient endomorphism at a
single embedded object. -/
def heartEnd (A : D) (u : End (R.obj (T.obj A))) : End (F.obj A) :=
  heartHomEquiv a b S T e (F.obj A) A (heartComparison a b S T e A ≫ u)

theorem heartEnd_factor (A : D) (u : End (R.obj (T.obj A))) :
    S.map (heartEnd a b S T e A u) ≫ heartComparison a b S T e A =
      heartComparison a b S T e A ≫ u :=
  heartComparison_factor a b S T e _

/-- An intertwining equation between ambient endomorphisms restricts to
the ordinary right-adjoint values. -/
theorem heartEnd_naturality {A A' : D} (f : A ⟶ A')
    (u : End (R.obj (T.obj A))) (v : End (R.obj (T.obj A')))
    (h : R.map (T.map f) ≫ v = u ≫ R.map (T.map f)) :
    F.map f ≫ heartEnd a b S T e A' v =
      heartEnd a b S T e A u ≫ F.map f := by
  unfold heartEnd
  rw [← heartHomEquiv_naturality_left, ← heartHomEquiv_naturality_right]
  congr 1
  rw [← Category.assoc, heartComparison_naturality, Category.assoc, h]
  simp only [Category.assoc]

/-- A natural ambient endomorphism restricts to the ordinary right adjoint.
This uses only the exact left-adjoint single-object comparison. -/
def heartNatEnd (θ : T ⋙ R ⟶ T ⋙ R) : F ⟶ F where
  app A := heartEnd a b S T e A (θ.app A)
  naturality := by
    intro A A' f
    exact heartEnd_naturality a b S T e f _ _ (θ.naturality f)

/-- Scalarity of the recovered endomorphism determines the action on every
morphism from an embedded ordinary object. -/
theorem heartEnd_morphism_eq_smul {k : Type*} [Semiring k]
    [Preadditive C] [Preadditive C'] [Linear k C] [Linear k C'] [S.Linear k]
    {A : D} (u : End (R.obj (T.obj A))) (c : k)
    (hc : heartEnd a b S T e A u = c • 𝟙 (F.obj A))
    {B : C} (g : S.obj B ⟶ R.obj (T.obj A)) : g ≫ u = c • g := by
  have hu := heartEnd_factor a b S T e A u
  rw [hc, S.map_smul, S.map_id, Linear.smul_comp, Category.id_comp] at hu
  calc
    g ≫ u = (S.map (heartHomEquiv a b S T e B A g) ≫
        heartComparison a b S T e A) ≫ u := by rw [heartComparison_factor]
    _ = S.map (heartHomEquiv a b S T e B A g) ≫
        (c • heartComparison a b S T e A) := by rw [Category.assoc, ← hu]
    _ = c • g := by rw [Linear.comp_smul, heartComparison_factor]

end Adjunction

end
end Submission.Obl.hs304_compact_character_class_covariance
