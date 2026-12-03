-- Adapted from: here:o040
import Submission.Lib.HS304Transgression.CochainEvaluation
import Submission.Lib.HS304Transgression.FieldCohomology

/-!
# Comparison with the literal singular homology functor

This connects the simplicial cochains carrying the cup product with the
full dual complex used by the field universal-coefficient isomorphism.
-/

namespace Submission.Lib.HS304Transgression.CupProduct

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K] (X : SSet.{0})

noncomputable abbrev cochainComplex : CochainComplex (ModuleCat.{0} K) ℕ :=
  AlgebraicTopology.AlternatingCofaceMapComplex.obj (cosimplicialCochains K X)

/-- The actual simplicial cochain complex is the full dual complex of
Mathlib's simplicial chains. -/
noncomputable def cochainComplexIso :
    FieldCohomology.dualComplex K (X.chainComplex (ModuleCat.of K K)) ≅
      cochainComplex K X := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (cochainEquiv K X n).toModuleIso) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  dsimp only [cochainComplex, AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  rw [CochainComplex.of_d]
  change (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicialCochains K X) i)
      (evaluateCochain K X i φ) =
    evaluateCochain K X (i + 1)
      (φ.comp ((X.chainComplex (ModuleCat.of K K)).d (i + 1) i).hom)
  rw [← differential_eq_objD]
  exact (evaluate_boundary K X i φ).symm

/-- Field universal coefficients for the cochain complex carrying the
explicit Alexander--Whitney product. -/
noncomputable def cochainHomologyIso (n : ℕ) :
    (cochainComplex K X).homology n ≅
      ModuleCat.of K (Module.Dual K ((X.chainComplex (ModuleCat.of K K)).homology n)) :=
  (HomologicalComplex.homologyFunctor (ModuleCat K) (.up ℕ) n).mapIso
      (cochainComplexIso K X).symm ≪≫
    FieldCohomology.dualHomologyIso K (X.chainComplex (ModuleCat.of K K)) n

theorem cochainHomology_isZero_iff (n : ℕ) :
    IsZero ((cochainComplex K X).homology n) ↔
      IsZero ((X.chainComplex (ModuleCat.of K K)).homology n) := by
  rw [(cochainHomologyIso K X n).isZero_iff, ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  exact Module.subsingleton_dual_iff K

/-- The comparison concludes in the literal rational/field singular
homology functor, at every degree and without finite-dimensionality. -/
theorem singular_cochainHomology_isZero_iff (Y : TopCat.{0}) (n : ℕ) :
    IsZero ((cochainComplex K (TopCat.toSSet.obj Y)).homology n) ↔
      IsZero ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} K) n).obj
        (ModuleCat.of K K)).obj Y)) :=
  cochainHomology_isZero_iff K (TopCat.toSSet.obj Y) n

end Submission.Lib.HS304Transgression.CupProduct
