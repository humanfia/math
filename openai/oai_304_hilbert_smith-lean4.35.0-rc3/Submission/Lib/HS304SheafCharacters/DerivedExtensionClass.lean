-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.QuasiIsoExtensionClass
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Computing total right-derived functors on an extension class

The comparison to Mathlib's actual bounded below right-derived functor
is an isomorphism on bounded below complexes in an extension class.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- The actual total right-derived unit is invertible on bounded below
complexes whose terms belong to a class stable under injective resolutions. -/
theorem rightDerivedFunctorPlusUnit_isIso_of_extensionClass
    (F : C ⥤ D) [F.Additive] (P : C → Prop)
    (hiso : ∀ {A B : C}, (A ≅ B) → P A → P B)
    (hinj : ∀ A : C, Injective A → P A)
    (hsum : ∀ A B : C, P A → P B → P (A ⊞ B))
    (hquot : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hmap : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → (S.map F).ShortExact)
    (K : CochainComplex.Plus C) (hK : ∀ n : ℤ, P (K.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨b, hb⟩ := K.property
  have : K.obj.IsStrictlyGE b := hb
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K b
  have : QuasiIso i.hom := hi
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hi
  have hFi : CochainComplex.Plus.quasiIso D (F.mapCochainComplexPlus.map i) := by
    change QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom)
    have : L.obj.IsStrictlyGE b := hL
    have : ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj.IsStrictlyGE b := by
      change CochainComplex.IsStrictlyGE
        (((InjectiveObject.ι C).mapHomologicalComplex _).obj L.obj) b
      infer_instance
    apply map_quasiIso_of_extensionClass F P
      (fun A hA => hinj A hA.injective) hiso hsum hquot hmap i.hom b hK
    intro n
    exact hinj _ (inferInstanceAs (Injective ((InjectiveObject.ι C).obj (L.obj.X n))))
  have : IsIso ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D) _ hFi
  have : IsIso ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).map i) := by
    dsimp
    infer_instance
  apply (isIso_comp_right_iff (F.rightDerivedFunctorPlusUnit.app K)
    ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).map i)).mp
  rw [← F.rightDerivedFunctorPlusUnit.naturality i]
  infer_instance

end

end Submission.Lib.HS304SheafCharacters
