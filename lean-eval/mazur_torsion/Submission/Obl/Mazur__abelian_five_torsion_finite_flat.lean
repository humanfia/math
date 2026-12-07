import Mathlib
import ChallengeDeps
import Submission.Lib.AbelianSchemeTorsion
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Lib.GroupSchemePower
import Submission.Lib.PrimeChartNormalization
import Submission.Obl.Mazur__abelian_five_torsion_finite_flat.Dvr
namespace Submission.Obl.Mazur__abelian_five_torsion_finite_flat
open AlgebraicGeometry CategoryTheory Limits MonObj
open scoped CategoryTheory.Obj
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.AbelianHomExtension Submission.Lib.GroupHomExtension
open Submission.Lib.GroupSchemePower
set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by five is surjective on the rational fiber, and its proper
image contains the closure of that fiber in the integral model. -/
theorem surjective_five (A : AbelianScheme base) : Surjective (multiplication A 5).left := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ))
  let F := Over.pullback j
  let G := F.obj A.group.X
  have := A.proper
  have := A.smooth
  have := A.connected
  have hcomp : IsProper ((multiplication A 5).left ≫ A.group.X.hom) := by
    rw [Over.w]
    exact A.proper
  have := IsProper.of_comp (multiplication A 5).left A.group.X.hom
  have := generic_point_schematically_dense BaseRing ℚ
  have : IsDominant j := inferInstanceAs (IsDominant (Spec.map _))
  have : IsProper G.hom := inferInstanceAs (IsProper (pullback.snd _ j))
  have : Smooth G.hom := inferInstanceAs (Smooth (pullback.snd _ j))
  have : GeometricallyConnected G.hom := inferInstanceAs (GeometricallyConnected (pullback.snd _ j))
  let : GrpObj G := F.grpObjObj (G := A.group.X)
  have := integral_smooth_connected_group ℚ G
  have h := surjective_power_of_irreducible G 5 (by norm_num)
  have : Surjective (F.map (multiplication A 5)).left := by
    have e := map_pow F.homMonoidHom (𝟙 A.group.X : A.group.X ⟶ A.group.X) 5
    change F.map (multiplication A 5) = F.map (𝟙 A.group.X) ^ 5 at e
    rw [e, F.map_id]
    exact h
  exact surjective_of_dense_base_change j (multiplication A 5)
end Submission.Obl.Mazur__abelian_five_torsion_finite_flat
open Submission.Obl.Mazur__abelian_five_torsion_finite_flat
theorem Submission.Mazur.abelian_five_torsion_finite_flat :
    ∀ (A : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base),
      AlgebraicGeometry.IsFinite (Submission.Lib.AbelianSchemeTorsion.subgroup 5 A).X.hom ∧
      AlgebraicGeometry.Flat (Submission.Lib.AbelianSchemeTorsion.subgroup 5 A).X.hom := by
  intro A
  have := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have := surjective_five A
  exact finite_flat_torsion_of_surjective Submission.Lib.ModularCuspChart.BaseRing A 5
