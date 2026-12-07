import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__abelian_five_torsion_finite_flat
import Submission.Obl.Mazur__generic_five_torsion_surjective_of_connected
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
import Submission.Obl.Mazur__smooth_of_generic_optimal_at_five.AtFive
namespace Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory
open Submission.Lib.AbelianSchemeTorsion Submission.Lib.PointedAlbanese
universe u
/-- The equalizer inherits commutativity and is killed by its defining multiple. -/
theorem torsion_properties {S : Scheme.{u}} (A : AbelianScheme S) (n : ℕ) :
    IsCommMonObj (subgroup n A).X ∧ KilledBy n (subgroup n A) := by
  let := A.commutative
  let p := (𝟙 A.group : A.group ⟶ A.group) ^ n
  let i := equalizer.ι p 1
  have hi : Mono i.hom.hom := (Grp.forget _).map_mono i
  change IsCommMonObj (equalizer p 1).X ∧
    (𝟙 (equalizer p 1).X : (equalizer p 1).X ⟶ (equalizer p 1).X) ^ n = 1
  constructor
  · constructor
    apply (cancel_mono i.hom.hom).mp
    simp [IsMonHom.mul_hom, ← BraidedCategory.braiding_naturality_assoc]
  · apply (cancel_mono i.hom.hom).mp
    rw [pow_comp, Category.id_comp, one_comp]
    have h : i ^ n = 1 := by
      simpa only [p, comp_pow, Category.comp_id, comp_one] using equalizer.condition p 1
    simpa using congrArg (fun f : equalizer p 1 ⟶ A.group ↦ f.hom.hom) h
end Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
open AlgebraicGeometry CategoryTheory
open Submission.Lib.AbelianSchemeTorsion Submission.Lib.ModularCuspChart
open Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
theorem Submission.Mazur.smooth_of_generic_optimal_at_five : ∀ (J A : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (π : Quiver.Hom J.group.X A.group.X), CategoryTheory.IsMonHom π → AlgebraicGeometry.GeometricallyConnected ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).map π).left → AlgebraicGeometry.Smooth π.left := by
  intro J A π hπ hconn
  let u := map 5 π hπ
  obtain ⟨hJfinite, hJflat⟩ := abelian_five_torsion_finite_flat J
  obtain ⟨hAfinite, hAflat⟩ := abelian_five_torsion_finite_flat A
  obtain ⟨hJcomm, hJkilled⟩ := torsion_properties J 5
  obtain ⟨hAcomm, hAkilled⟩ := torsion_properties A 5
  obtain ⟨hflat, hsurj⟩ := raynaud_faithfully_flat_at_five _ _ u hJcomm hAcomm
    hJkilled hAkilled hJfinite hJflat hAfinite hAflat
    (generic_five_torsion_surjective_of_connected J A π hπ hconn)
  exact smooth_of_surjective_closed_identity J A π
    (identity_tangent_surjective_of_flat_five_torsion J A π hπ hflat hsurj)
