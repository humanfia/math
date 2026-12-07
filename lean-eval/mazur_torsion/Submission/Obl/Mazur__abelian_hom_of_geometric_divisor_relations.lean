import Mathlib
import ChallengeDeps
import Submission.Lib.GeometricDivisors
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations.Dominant
import Submission.Lib.DominantDivisorFamily
open AlgebraicGeometry CategoryTheory
open Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations
theorem Submission.Mazur.abelian_hom_of_geometric_divisor_relations : ∀ (X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℚ))), AlgebraicGeometry.Smooth X.hom → AlgebraicGeometry.IsProper X.hom → AlgebraicGeometry.GeometricallyIntegral X.hom → ∀ (c : Quiver.Hom (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (CommRingCat.of ℚ)))) X) (A B : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (a : Quiver.Hom X A.group.X) (f : Quiver.Hom X B.group.X), CategoryTheory.CategoryStruct.comp c a = CategoryTheory.MonObj.one → CategoryTheory.CategoryStruct.comp c f = CategoryTheory.MonObj.one → Function.Surjective (Submission.Lib.GeometricDivisors.value A a) → Submission.Lib.GeometricDivisors.relations A a ⊆ Submission.Lib.GeometricDivisors.relations B f → ∃! h : Quiver.Hom A.group.X B.group.X, CategoryTheory.IsMonHom h ∧ CategoryTheory.CategoryStruct.comp a h = f := by
  intro X hs hp hi c A B a f ha hf hsurj hrel
  obtain ⟨F, hF⟩ := exists_dominant_family ha hf hsurj
  have := F.smooth
  have := F.irred
  have : IsIntegral F.V.left := (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨GeometricallyIrreducible.irreducibleSpace_of_subsingleton F.V.hom,
      Submission.Lib.AbelianHomExtension.reduced_smooth_over_domain ℚ F.V.hom⟩
  have := A.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian A.group.X.hom
  have : LocallyOfFiniteType (F.q.left ≫ A.group.X.hom) := by rw [F.q.w]; infer_instance
  have := locallyOfFiniteType_of_comp F.q.left A.group.X.hom
  exact Submission.Lib.DominantDivisorFamily.factor_of_dominant_divisor_family ha hf hrel
    F.q F.E F.eval_q F.r F.eval_r
