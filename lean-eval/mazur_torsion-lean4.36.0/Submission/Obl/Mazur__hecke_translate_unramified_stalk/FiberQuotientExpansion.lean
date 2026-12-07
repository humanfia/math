import Submission.Obl.Mazur__hecke_translate_unramified_stalk.CuspFrobenius
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusQuotient
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.CurvePowers
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartField
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits MonObj IsLocalRing
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspVelocity
open Submission.Lib.GeometricDivisors Submission.Lib.AbelSumDetection Submission.Lib.CuspCotangentMap
open Submission.Lib.AbelSumDetection.SpecialChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
theorem cusp_residue_char : CharP k 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr
  change (5 : k) = 0
  rw [← map_ofNat r 5, residue_eq_zero_iff]
  apply (Valuation.mem_maximalIdeal_iff ℚ (Rat.padicValuation 5)).mpr
  change Rat.padicValuation 5 (5 : ℚ) < 1
  rw [show Rat.padicValuation 5 (5 : ℚ) = WithZero.exp (-1 : ℤ) from Rat.padicValuation_self 5,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  decide
/-- Vanishing of all invariant expansions forces p-th powers on the closed chart. -/
theorem powers_of_vanishing_expansions {p : ℕ} [Fact p.Prime] {A : AbelianScheme base}
    (a : chart p ⟶ A.group.X) [IsIntegral (U p).left] [SmoothOfRelativeDimension 1 (U p).hom]
    (hz : ∀ u, invariantExpansion a u = 0) : sectionsArePowers 5 ((Over.pullback i).map a) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have := cusp_residue_char
  have := Submission.Obl.Mazur__normalized_finite_j_open_smooth.perfect_base_residue
  let K := (U p).left.functionField
  let : Algebra k K := ((algebraMap (B p) K).comp (algebraMap k (B p))).toAlgebra
  have : IsScalarTower k (B p) K := IsScalarTower.of_algebraMap_eq' rfl
  exact powers_of_generic_differential 5 (U p) _ _
    (generic_differential_zero_of_stalk _ (c p) (K := k) (quotient_stalk_differential_zero a hz))
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
