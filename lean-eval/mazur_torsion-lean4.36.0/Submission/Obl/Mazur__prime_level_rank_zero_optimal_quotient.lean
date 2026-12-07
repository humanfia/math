import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__prime_chart_rank_zero_map_over_rat
import Submission.Obl.Mazur__prime_chart_generic_albanese_factor
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
import Submission.Obl.Mazur__abelian_generic_hom_extension_at_five
import Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient.GenericHom
import Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient.RationalPoints
import Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient.RelativeDimension
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
namespace Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient
/-- Base change of an abelian scheme, with the group law induced by pullback. -/
noncomputable def pullbackAbelianScheme {S T : Scheme} (g : T ⟶ S) (J : AbelianScheme S) :
    AbelianScheme T where
  group := (Over.pullback g).mapGrp.obj J.group
  smooth := by
    have := J.smooth
    exact inferInstanceAs (Smooth (Limits.pullback.snd J.group.X.hom g))
  proper := by
    have := J.proper
    exact inferInstanceAs (IsProper (Limits.pullback.snd J.group.X.hom g))
  connected := by
    have := J.connected
    exact inferInstanceAs (GeometricallyConnected (Limits.pullback.snd J.group.X.hom g))
  commutative := by
    have := J.commutative
    exact Functor.isCommMonObj_obj (F := Over.pullback g) (M := J.group.X)
private noncomputable abbrev rationalPointOfBase : Spec (.of ℚ) ⟶ base :=
  Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ))
open scoped CategoryTheory.Obj in
private theorem isMonHom_extension {J A : AbelianScheme base} (π : J.group.X ⟶ A.group.X)
    (v : (Over.pullback rationalPointOfBase).mapGrp.obj J.group ⟶
      (Over.pullback rationalPointOfBase).mapGrp.obj A.group)
    (hv : (Over.pullback rationalPointOfBase).map π = v.hom.hom) :
    IsMonHom π := by
  have : IsSchemeTheoreticallyDominant rationalPointOfBase := generic_point_schematically_dense BaseRing ℚ
  have := J.smooth
  have := A.proper
  have : IsMonHom ((Over.pullback rationalPointOfBase).map π) := by
    rw [show (Over.pullback rationalPointOfBase).map π = v.hom.hom from hv]
    exact v.hom.isMonHom_hom
  exact isMonHom_of_base_change rationalPointOfBase π
end Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient
open Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient
theorem Submission.Mazur.prime_level_rank_zero_optimal_quotient : ∀ (p : ℕ), Nat.Prime p → 13 < p → ∀ (J : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (a : Quiver.Hom (Submission.Lib.ModularCuspChart.chart p) J.group.X), Submission.Lib.PointedAlbanese.IsAlbanese (Submission.Lib.ModularCuspChart.infinity p) J a → ∃ (A : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (π : Quiver.Hom J.group.X A.group.X) (d : ℕ), CategoryTheory.IsMonHom π ∧ AlgebraicGeometry.SmoothOfRelativeDimension (d + 1) A.group.X.hom ∧ AlgebraicGeometry.GeometricallyConnected ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).map π).left ∧ Finite (Quiver.Hom (CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))) A.group.X) := by
  intro p hp hlevel J a ha
  let g := rationalPointOfBase
  let F := Over.pullback g
  let V := pullbackAbelianScheme g J
  obtain ⟨B, f, hpointed, hf, hB⟩ := Submission.Mazur.prime_chart_rank_zero_map_over_rat p hp hlevel
  obtain ⟨h, hfactor⟩ := Submission.Mazur.prime_chart_generic_albanese_factor
    p hp hlevel J a ha B f hpointed
  have hne : h.hom.hom ≠ toUnit _ ≫ MonObj.one := by
    intro heq
    apply hf
    rw [← hfactor, heq]
    exact comp_toUnit_assoc (F.map a) (MonObj.one (X := B.group.X))
  obtain ⟨D, q, m, d, _, hconn, hm, hdim⟩ :=
    Submission.Mazur.abelian_hom_connected_finite_factor V B h hne
  have hsurj : Surjective q.hom.hom.left := inferInstance
  obtain ⟨A, ⟨e⟩⟩ := Submission.Mazur.abelian_quotient_good_reduction_at_five J D q hsurj
  let v : F.mapGrp.obj J.group ⟶ F.mapGrp.obj A.group := q ≫ e.inv
  obtain ⟨π, hv⟩ := Submission.Mazur.abelian_generic_hom_extension_at_five J A v
  let e' : F.obj A.group.X ≅ D.group.X := (Grp.forget _).mapIso e
  have hπ : F.map π ≫ e'.hom = q.hom.hom := by
    rw [show F.map π = v.hom.hom from hv]
    have hvq : v ≫ e.hom = q := e.eq_comp_inv.mp rfl
    exact congrArg (fun u => (Grp.forget _).map u) hvq
  refine ⟨A, π, d, isMonHom_extension π v hv, ?_, ?_, ?_⟩
  · apply abelianScheme_dimension_of_base_change A g
    change SmoothOfRelativeDimension (d + 1) (F.obj A.group.X).hom
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso
      (P := @SmoothOfRelativeDimension.{0} (d + 1))
    rw [← e'.hom.w]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (P := @SmoothOfRelativeDimension (d + 1)) e'.hom.left D.group.X.hom).mpr hdim
  · have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected.{0})
    apply (MorphismProperty.cancel_right_of_respectsIso (P := @GeometricallyConnected)
      (F.map π).left e'.hom.left).mp
    rwa [← Over.comp_left, hπ]
  · have : IsFinite (e'.hom ≫ m.hom.hom).left := by
      rw [Over.comp_left]
      infer_instance
    exact finite_points_of_finite_generic_map g A.group.X (e'.hom ≫ m.hom.hom)
