import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_mapping_path_dress_bicomplex.Dress
import Submission.Obl.hs304_dress_column_homology_chains
import Submission.Obl.hs304_dress_row_homology_chains

open CategoryTheory
set_option linter.unusedVariables false

/-!
# `Submission.hs304_mapping_path_dress_bicomplex`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_mapping_path_dress_bicomplex`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_mapping_path_dress_bicomplex/`
belong to this obligation.
-/

theorem Submission.hs304_mapping_path_dress_bicomplex : ∀ (X B : TopCat.{0}) (x : X) (b : B) (f : C(X, B)), f x = b → SimplyConnectedSpace X → ∃ D : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ), (∀ p q : ℕ, Nonempty (((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (q)).mapHomologicalComplex (ComplexShape.down ℕ)).obj (D)).homology (p)) ≅ (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (p)).obj ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (q)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Path b b))))).obj (X)))) ∧ (∀ p q : ℕ, 0 < p → Subsingleton ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (q)).mapHomologicalComplex (ComplexShape.down ℕ)).obj (HomologicalComplex₂.flip D)).homology (p))) ∧ (∀ n : ℕ, Nonempty (((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (n)).mapHomologicalComplex (ComplexShape.down ℕ)).obj (HomologicalComplex₂.flip D)).homology (0)) ≅ (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (n)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of {z : X × C(↥unitInterval, B) // z.2 0 = f z.1 ∧ z.2 1 = b})))) := by
  intro X B x b f hfx hX
  let π := Submission.Obl.hs304_mapping_path_dress_bicomplex.mappingPathProjection X B f b
  let V := Submission.Obl.hs304_mapping_path_dress_bicomplex.fiberwiseSimplicial π
  refine ⟨Submission.Obl.hs304_mapping_path_dress_bicomplex.dressComplex π, ?_, ?_, ?_⟩
  · intro p q
    obtain ⟨e⟩ := Submission.hs304_dress_column_homology_chains X B x b f hfx hX V (fun _ => Homeomorph.refl _) (by intro n m g v; exact ⟨rfl, rfl⟩) q
    exact ⟨(HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) p).mapIso e⟩
  · intro p q hp
    obtain ⟨e⟩ := Submission.hs304_dress_row_homology_chains (Submission.Obl.hs304_mapping_path_dress_bicomplex.MappingPathFiber X B f b) X π V (fun _ => Homeomorph.refl _) (by intro n m g v; exact ⟨rfl, rfl⟩) q
    have hz := (ChainComplex.alternatingConst_exactAt
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (Submission.Obl.hs304_mapping_path_dress_bicomplex.MappingPathFiber X B f b)))
      p (Nat.ne_of_gt hp)).isZero_homology
    exact ModuleCat.subsingleton_of_isZero (hz.of_iso
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
        (ComplexShape.down ℕ) p).mapIso e))
  · intro n
    obtain ⟨e⟩ := Submission.hs304_dress_row_homology_chains (Submission.Obl.hs304_mapping_path_dress_bicomplex.MappingPathFiber X B f b) X π V (fun _ => Homeomorph.refl _) (by intro n m g v; exact ⟨rfl, rfl⟩) n
    exact ⟨(HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) 0).mapIso e ≪≫ ChainComplex.alternatingConstHomologyZero _⟩
