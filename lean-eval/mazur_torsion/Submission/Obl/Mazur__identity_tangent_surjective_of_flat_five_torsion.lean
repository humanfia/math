import Mathlib
import ChallengeDeps
import Submission.Lib.AbelianSchemeTorsion
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Lib.RelativeTangent
import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Smooth
import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Tangent
set_option linter.unusedVariables false
open Submission.Lib.ModularCuspChart IsLocalRing
open Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
private theorem maximalIdeal_baseRing : maximalIdeal BaseRing = Ideal.span {(5 : BaseRing)} := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let v := Rat.padicValuation 5
  have hval : v (5 : ℚ) = WithZero.exp (-1 : ℤ) := Rat.padicValuation_self 5
  have : v.IsNontrivial := ⟨5, by simp [hval], by
    rw [hval, ← WithZero.exp_zero, ne_eq, WithZero.exp_injective.eq_iff]
    decide⟩
  apply Valuation.IsUniformizer.is_generator (v := v)
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range ⟨(5 : ℚ), hval⟩]
  exact hval
theorem Submission.Mazur.identity_tangent_surjective_of_flat_five_torsion : ∀ (J A : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (π : Quiver.Hom J.group.X A.group.X) (hπ : CategoryTheory.IsMonHom π), AlgebraicGeometry.Flat (Submission.Lib.AbelianSchemeTorsion.map 5 π hπ).hom.hom.left → AlgebraicGeometry.Surjective (Submission.Lib.AbelianSchemeTorsion.map 5 π hπ).hom.hom.left → Submission.Lib.RelativeTangent.SurjectiveOnRelativeTangent π.left A.group.X.hom ((@CategoryTheory.MonObj.one _ _ _ J.group.X _).left (IsLocalRing.closedPoint Submission.Lib.ModularCuspChart.BaseRing)) := by
  intro J A π hπ hflat hsurj
  exact tangent_of_smooth_division π hπ 5 (by norm_num) maximalIdeal_baseRing
    (smooth_division π hπ hflat hsurj)
