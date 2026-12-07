import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__abelian_generic_hom_extension_at_five
import Submission.Obl.Mazur__prime_level_chart_compactification
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
import Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
import Submission.Obl.Mazur__prime_chart_generic_albanese_factor.GenericJacobian
set_option linter.unusedVariables false
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.GeometricDivisors
open Submission.Obl.Mazur__prime_chart_generic_albanese_factor
theorem Submission.Mazur.prime_chart_generic_albanese_factor : ∀ (p : ℕ), Nat.Prime p → 13 < p → ∀ (J : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (a : Quiver.Hom (Submission.Lib.ModularCuspChart.chart p) J.group.X), Submission.Lib.PointedAlbanese.IsAlbanese (Submission.Lib.ModularCuspChart.infinity p) J a → ∀ (B : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (f : Quiver.Hom ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).obj (Submission.Lib.ModularCuspChart.chart p)) B.group.X), CategoryTheory.CategoryStruct.comp ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).map (Submission.Lib.ModularCuspChart.infinity p)) f = CategoryTheory.CategoryStruct.comp (CategoryTheory.CartesianMonoidalCategory.toUnit _) CategoryTheory.MonObj.one → ∃ h : Quiver.Hom ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).mapGrp.obj J.group) B.group, CategoryTheory.CategoryStruct.comp ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).map a) h.hom.hom = f := by
  intro p hp hlarge J a ha B f hf
  let k := Submission.Lib.PrimeChartGenericFiber.genericInclusion
  obtain ⟨C, i, hi, hs, hproper, hgi⟩ :=
    Submission.Mazur.prime_level_chart_compactification p hp hlarge
  let s := infinity p ≫ i
  let X := (Over.pullback k).obj C
  have : SmoothOfRelativeDimension 1 X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd C.hom k))
  have : IsProper X.hom := inferInstanceAs (IsProper (Limits.pullback.snd C.hom k))
  have : GeometricallyIntegral X.hom :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd C.hom k))
  obtain ⟨P, u, hpoint, hsurj, hprincipal⟩ :=
    Submission.Mazur.curve_picard_model_on_geometric_divisors_at_five C s
  have hu : IsAlbanese (pullSection k s) (baseChange k P) u := by
    refine ⟨hpoint, ?_⟩
    intro D g hg
    apply Submission.Mazur.abelian_hom_of_geometric_divisor_relations X
      (SmoothOfRelativeDimension.smooth 1 X.hom) inferInstance inferInstance (pullSection k s) (baseChange k P) D u g hpoint hg hsurj
    exact fun d hd => Submission.Mazur.principal_divisor_sum_in_abelian_variety X D g d
      (hprincipal d hd)
  exact factor_of_generic_jacobian i (infinity p) ha P u hu
    (Submission.Mazur.abelian_scheme_neron_extension_for_curves_at_five C hs hproper hgi P)
    B f hf
