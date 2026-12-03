import Mathlib

/-!
# Higher derived functors of exact functors

An additive exact functor has vanishing positive right-derived functors,
computed from Mathlib's actual injective resolutions.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open CategoryTheory CategoryTheory.Limits

/-- Positive right-derived functors of an exact additive functor vanish. -/
theorem rightDerived_isZero_of_exact {C D : Type*} [Category C] [Category D]
    [Abelian C] [HasInjectiveResolutions C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (X : C) (n : ℕ) :
    IsZero ((F.rightDerived (n + 1)).obj X) := by
  let I := injectiveResolution X
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj F (n + 1))
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp)
    (by simp only [CochainComplex.next]; rfl)).mpr
  exact (I.exact_succ n).map F

/-- For an exact functor the canonical total right-derived comparison is
already an isomorphism on every bounded below complex. This concerns
Mathlib's actual bounded below derived functor, as well as the separate
positive-derived-functor vanishing statement above. -/
theorem rightDerivedFunctorPlusUnit_isIso_of_exact {C D : Type*}
    [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (K : CochainComplex.Plus C) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, hn⟩ := K.property
  letI : K.obj.IsStrictlyGE n := hn
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  haveI : QuasiIso i.hom := hi
  haveI : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hi
  have hFi : CochainComplex.Plus.quasiIso D (F.mapCochainComplexPlus.map i) := by
    change QuasiIso ((F.mapHomologicalComplex _).map i.hom)
    infer_instance
  haveI : IsIso ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map i) := by
    change IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i))
    exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D) _ hFi
  haveI : IsIso ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).map i) := by
    dsimp
    infer_instance
  apply (isIso_comp_right_iff (F.rightDerivedFunctorPlusUnit.app K)
    ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).map i)).mp
  rw [← F.rightDerivedFunctorPlusUnit.naturality i]
  infer_instance

end Submission.Lib.HS304CoefficientSheaf
