import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_gen_free_resolution.Resolution
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-!
# `Submission.dsol_gen_free_resolution`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.dsol_gen_free_resolution`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/dsol_gen_free_resolution/`
belong to this obligation.
-/

open CategoryTheory HomologicalComplex
open Submission.Obl.dsol_gen_free_resolution

theorem Submission.dsol_gen_free_resolution : ∀ M : LightCondAb, ∃ K : CochainComplex LightCondAb ℤ, CochainComplex.IsStrictlyLE K 0 ∧ Nonempty (CategoryTheory.Iso (DerivedCategory.Q.obj K) ((DerivedCategory.singleFunctor LightCondAb 0).obj M)) ∧ ∀ n : ℤ, ∃ (J : Type) (S : J → LightProfinite.{0}) (ι : ∀ j : J, Quiver.Hom ((LightCondensed.free ℤ).obj (S j).toCondensed) (K.X n)), Nonempty (CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.Cofan.mk (K.X n) ι)) := by
  classical
  intro M
  have := chainResolutionπ_quasiIso M
  let K := (chainResolution M).extend ComplexShape.embeddingDownNat
  refine ⟨K, inferInstance, ?_, ?_⟩
  · exact ⟨asIso (DerivedCategory.Q.map
      (extendMap (chainResolutionπ M) ComplexShape.embeddingDownNat)) ≪≫
      DerivedCategory.Q.mapIso
        (extendSingleIso ComplexShape.embeddingDownNat M 0 0 (by simp))⟩
  · intro n
    change FreeCoproduct (K.X n)
    by_cases hn : ∃ i : ℕ, ComplexShape.embeddingDownNat.f i = n
    · obtain ⟨i, hi⟩ := hn
      exact (chainResolution_free M i).of_iso
        ((chainResolution M).extendXIso ComplexShape.embeddingDownNat hi).symm
    · exact freeCoproduct_of_isZero
        ((chainResolution M).isZero_extend_X ComplexShape.embeddingDownNat n
          (by simpa only [not_exists] using hn))
