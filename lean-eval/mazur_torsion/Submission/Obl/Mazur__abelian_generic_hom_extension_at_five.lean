import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Lib.PrimeChartNormalization
import Submission.Lib.AbelianHomExtension
set_option linter.unusedVariables false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj
open Submission.Lib.ModularCuspChart Submission.Lib.AbelianHomExtension
theorem Submission.Mazur.abelian_generic_hom_extension_at_five : ∀ (J A : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (h : Quiver.Hom ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).mapGrp.obj J.group) ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).mapGrp.obj A.group)), ∃ π : Quiver.Hom J.group.X A.group.X, (CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).map π = h.hom.hom := by
  intro J A h
  have : IsDiscreteValuationRing BaseRing :=
    Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ)))
  let q : F.obj J.group.X ⟶ F.obj A.group.X := h.hom.hom
  have : IsMonHom q := h.hom.isMonHom_hom
  obtain ⟨π, _, hπ⟩ := extend_abelian_hom_over_dvr BaseRing ℚ J A q
  exact ⟨π, hπ⟩
