import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory

/-- A natural endomorphism is determined by one distinguished vector if
every vector is represented by a roof over it with injective denominator. -/
theorem natEnd_eq_scalar_of_roofs {R : Type*} [CommRing R]
    {C : Type*} [Category* C] (F : C ⥤ ModuleCat R) (B : C) (u : F.obj B)
    (hroof : ∀ (A : C) (x : F.obj A),
      ∃ (M : C) (s : M ⟶ B) (t : M ⟶ A) (v : F.obj M),
        Function.Injective (F.map s).hom ∧ (F.map s).hom v = u ∧ (F.map t).hom v = x)
    (τ : F ⟶ F) (r : R) (hr : (τ.app B).hom u = r • u) :
    ∀ A : C, τ.app A = r • 𝟙 (F.obj A) := by
  intro A
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (τ.app A).hom x = r • x
  obtain ⟨M, s, t, v, hs, hsu, htx⟩ := hroof A x
  have hv : (τ.app M).hom v = r • v := hs (by
    have hn := congrArg (fun k => k.hom v) (τ.naturality s)
    change (τ.app B).hom ((F.map s).hom v) =
      (F.map s).hom ((τ.app M).hom v) at hn
    rw [hsu, hr] at hn
    simpa only [map_smul, hsu] using hn.symm)
  have hn := congrArg (fun k => k.hom v) (τ.naturality t)
  change (τ.app A).hom ((F.map t).hom v) =
    (F.map t).hom ((τ.app M).hom v) at hn
  simpa only [htx, hv, map_smul] using hn

/-- If core roofs span the values of a functor and their denominators act
injectively, scalar naturality on the roof target propagates everywhere.
The vector over the roof target may vary with the representative. -/
theorem natEnd_eq_scalar_of_spanning_roofs {R : Type*} [CommRing R]
    {C : Type*} [Category* C] (F : C ⥤ ModuleCat R) (B : C)
    (hroof : ∀ (A : C) (x : F.obj A),
      ∃ (M : C) (s : M ⟶ B) (t : M ⟶ A) (v : F.obj M),
        Function.Injective (F.map s).hom ∧ (F.map t).hom v = x)
    (τ : F ⟶ F) (r : R) (hr : ∀ w : F.obj B, (τ.app B).hom w = r • w) :
    ∀ A : C, τ.app A = r • 𝟙 (F.obj A) := by
  intro A
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (τ.app A).hom x = r • x
  obtain ⟨M, s, t, v, hs, htx⟩ := hroof A x
  have hv : (τ.app M).hom v = r • v := hs (by
    have hn := congrArg (fun k => k.hom v) (τ.naturality s)
    change (τ.app B).hom ((F.map s).hom v) =
      (F.map s).hom ((τ.app M).hom v) at hn
    rw [hr] at hn
    simpa only [map_smul] using hn.symm)
  have hn := congrArg (fun k => k.hom v) (τ.naturality t)
  change (τ.app A).hom ((F.map t).hom v) =
    (F.map t).hom ((τ.app M).hom v) at hn
  simpa only [htx, hv, map_smul] using hn

end Submission.Obl.hs304_compact_character_class_covariance
