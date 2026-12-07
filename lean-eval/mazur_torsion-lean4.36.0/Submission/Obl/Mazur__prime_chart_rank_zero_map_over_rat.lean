import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Lib.CuspidalTorsion
import Submission.Obl.Mazur__prime_level_chart_compactification
import Submission.Obl.Mazur__prime_cusp_difference_multiple_principal
import Submission.Obl.Mazur__prime_cusp_difference_nonprincipal
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
import Submission.Obl.Mazur__prime_chart_rank_zero_map_over_rat.DivisorPoints
import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
import Submission.Obl.Mazur__simple_prime_level_torsion_factor_finite
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.GeometricDivisors Submission.Lib.PrimeChartGenericFiber
namespace Submission.Obl.Mazur__prime_chart_rank_zero_map_over_rat
/-- Restricting a nonidentity map to a dense open preserves nonvanishing. -/
theorem nonzero_on_dense_open {S : Scheme} {U C : Over S} (i : U ⟶ C) [IsDominant i.left]
    [IsReduced C.left] {B : AbelianScheme S} {b : C ⟶ B.group.X} (hb : b ≠ 1) :
    i ≫ b ≠ 1 := by
  intro he
  apply hb
  have := B.proper
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated B.group.X.hom (by simp) i.left
  change (i ≫ b).left = (i ≫ (1 : C ⟶ B.group.X)).left
  rw [he, comp_one]
end Submission.Obl.Mazur__prime_chart_rank_zero_map_over_rat
open Submission.Obl.Mazur__prime_chart_rank_zero_map_over_rat in
theorem Submission.Mazur.prime_chart_rank_zero_map_over_rat : ∀ (p : ℕ), Nat.Prime p → 13 < p → ∃ (B : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (f : Quiver.Hom ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).obj (Submission.Lib.ModularCuspChart.chart p)) B.group.X), CategoryTheory.CategoryStruct.comp ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).map (Submission.Lib.ModularCuspChart.infinity p)) f = CategoryTheory.CategoryStruct.comp (CategoryTheory.CartesianMonoidalCategory.toUnit _) CategoryTheory.MonObj.one ∧ f ≠ CategoryTheory.CategoryStruct.comp (CategoryTheory.CartesianMonoidalCategory.toUnit _) CategoryTheory.MonObj.one ∧ Finite (Quiver.Hom (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (CommRingCat.of ℚ)))) B.group.X) := by
  intro p hp hp13
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, j, hj, hsm, hpr, hgi⟩ :=
    Submission.Mazur.prime_level_chart_compactification p hp hp13
  let F := Over.pullback genericInclusion
  let C := F.obj M
  let i := F.map j
  have : IsOpenImmersion i.left := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (Submission.Lib.GroupHomExtension.base_change_square
      genericInclusion j).flip hj
  have : SmoothOfRelativeDimension 1 C.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd M.hom genericInclusion))
  have : IsProper C.hom := inferInstanceAs (IsProper (pullback.snd M.hom genericInclusion))
  have : GeometricallyIntegral C.hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd M.hom genericInclusion))
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  let s := pullSection genericInclusion (infinity p)
  let x := s ≫ i
  let y := pullSection genericInclusion (Submission.Lib.PrimeChartCusps.zeroCusp p) ≫ i
  have : Nonempty (F.obj (chart p)).left :=
    ⟨s.left (IsLocalRing.closedPoint ℚ)⟩
  have : IsDominant i.left :=
    ⟨(IsOpenImmersion.isOpen_range i.left).dense (Set.range_nonempty _)⟩
  have hmul := Submission.Mazur.prime_cusp_difference_multiple_principal p C i inferInstance
  have hnon := Submission.Mazur.prime_cusp_difference_nonprincipal p hp13 C i inferInstance
  obtain ⟨P, a, hbase, hgen, hker⟩ :=
    Submission.Mazur.curve_picard_model_on_geometric_divisors_at_five M (infinity p ≫ j)
  let J := baseChange genericInclusion P
  have ha : x ≫ a = MonObj.one := by
    simpa [x, s, i, F, pullSection, Category.assoc] using hbase
  have hrel : relations J a = {D | IsPrincipal D} := by
    ext D
    exact ⟨hker D, Submission.Mazur.principal_divisor_sum_in_abelian_variety C J a D⟩
  obtain ⟨ℓ, hℓ, hdvd, hJℓ⟩ := prime_torsion_of_relations J a hrel x y (p - 1)
    (by omega) hmul hnon
  obtain ⟨B, h, hne, hsimple, hBℓ⟩ :=
    Submission.Mazur.abelian_prime_torsion_simple_quotient J ℓ hℓ hJℓ
  let f := i ≫ a ≫ h.hom.hom
  have hpoint : F.map (infinity p) ≫ f = 1 := by
    apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
    have hx : x ≫ a = 1 := ha.trans (one_eq_one _)
    simpa [x, s, pullSection, f, Category.assoc] using
      (show (x ≫ a) ≫ h.hom.hom = 1 by rw [hx, one_comp])
  have hf : f ≠ 1 := nonzero_on_dense_open i
    (nonzero_of_divisor_generation a hgen h hne)
  exact ⟨B, f, hpoint, hf, Submission.Mazur.simple_prime_level_torsion_factor_finite
    p ℓ hp hℓ hdvd B f hpoint hf hsimple hBℓ⟩
