import Mathlib
import ChallengeDeps
import Submission.Lib.GeometricDivisors
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Lib.PrimeChartGenericFiber
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialAtlas
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DistinctParameters
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CoordinateValues
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.CurvePicardDiagonal
open FrameSections HilbertChart
attribute [local instance] Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
attribute [local instance] EtaleChart.Chart.scalars EtaleChart.Chart.finiteType
private theorem nonspecial_points_at_five (C : Over base) [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] [GeometricallyIntegral C.hom] (c : Section C) (P : PencilCover C.hom)
    (H : EtaleChart.Chart C.hom) :
    HasNonspecialPoints P H.affineOpen H.coord_unramified H.coord_flat := by
  intro k _ _ _
  obtain ⟨d,hd⟩ := exists_pointClass c
  let q := H.affineIso.hom ≫ H.q
  have := H.finite
  have := H.surjective
  have : Surjective q := inferInstanceAs (Surjective (H.affineIso.hom ≫ H.q))
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (H.affineIso.hom ≫ H.q))
  have hq : Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := BaseRing) H.coordinate).toRingHom) =
      q ≫ EtaleChart.lineInclusion H.h := by rw [H.coord_map]; exact (Category.assoc ..).symm
  obtain ⟨n,⟨f⟩⟩ := TupleLocus.exists_parameterPoint (k := k) (W := H.affineOpen) (P := P)
    (d := d) (hd := hd) (a := H.coordinate) H.coord_unramified H.coord_flat
    (CoordinateValues.distinct (k := k) H.coordinate H.h H.reduction_ne q hq)
  obtain ⟨p,_,hn⟩ := H.affineOpen.point_of_map P H.coord_unramified H.coord_flat f
  exact ⟨n,p,hn⟩
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five in
theorem Submission.Mazur.curve_picard_model_on_geometric_divisors_at_five : ∀ (C : CategoryTheory.Over Submission.Lib.ModularCuspChart.base) [AlgebraicGeometry.SmoothOfRelativeDimension 1 C.hom] [AlgebraicGeometry.IsProper C.hom] [AlgebraicGeometry.GeometricallyIntegral C.hom] (c : Submission.Lib.ModularCuspChart.Section C), ∃ (J : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (a : Quiver.Hom ((CategoryTheory.Over.pullback Submission.Lib.PrimeChartGenericFiber.genericInclusion).obj C) (Submission.Lib.GeometricDivisors.baseChange Submission.Lib.PrimeChartGenericFiber.genericInclusion J).group.X), CategoryTheory.CategoryStruct.comp (Submission.Lib.GeometricDivisors.pullSection Submission.Lib.PrimeChartGenericFiber.genericInclusion c) a = CategoryTheory.MonObj.one ∧ Function.Surjective (Submission.Lib.GeometricDivisors.value (Submission.Lib.GeometricDivisors.baseChange Submission.Lib.PrimeChartGenericFiber.genericInclusion J) a) ∧ ∀ Dv ∈ Submission.Lib.GeometricDivisors.relations (Submission.Lib.GeometricDivisors.baseChange Submission.Lib.PrimeChartGenericFiber.genericInclusion J) a, @Submission.Lib.GeometricDivisors.IsPrincipal ℚ _ _ (inferInstanceAs (AlgebraicGeometry.GeometricallyIntegral (CategoryTheory.Limits.pullback.snd C.hom Submission.Lib.PrimeChartGenericFiber.genericInclusion))) (inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd C.hom Submission.Lib.PrimeChartGenericFiber.genericInclusion))) Dv := by
  intro C _ _ _ c
  let := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  obtain ⟨P,H,hm,hw⟩ := EtaleChart.Chart.exists_at_five C c
  exact model_of_initial_points C c P H hm hw (nonspecial_points_at_five C c P H)
