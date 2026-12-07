import Submission.Tower.FixedCyclicCubicBase
import Submission.Tower.CoreInfiniteQuotient
import Submission.Tower.Cohomology.SharpNumericalEndpointBounds
import Submission.Tower.AdmissibleTower

/-!
# Exact-target reduction to the degree-two Wingberg endpoint alone
-/

set_option linter.style.haveILetI false

namespace Submission.Tower

open NumberField
open SharpNumericalEndpointBounds

/-- Once the two-dimensional degree-two rational endpoint is established for
totally real cubic fields, every remaining step yields the exact challenge
statement.  The degree-one endpoint and the rank-preserving killed quotient
are supplied by the checked group-theoretic development. -/
theorem erdos_unit_distance_of_cubic_ratModInt_degreeTwo_numerical_bounds
    (hwingberg : CubicRatModIntDegreeTwoNumericalBounds) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  classical
  letI : Fact (Nat.Prime 3) := Nat.fact_prime_three
  rcases exists_fixed_cyclic_cubic_base with
    ⟨F, M, hFieldF, hFieldM, hCharZeroF, hCharZeroM,
      hNumberFieldF, hNumberFieldM, hTotallyRealF, hTotallyRealM,
      hGaloisQF, hGaloisQM, hAlgebraFM, hGaloisFM,
      hcubic, _hdegree, _hdisc, _helem, _hpgroup, _hunramified,
      hgenerator, _holdNumeric, hgamma⟩
  letI : Field F := hFieldF
  letI : Field M := hFieldM
  letI : CharZero F := hCharZeroF
  letI : CharZero M := hCharZeroM
  letI : NumberField F := hNumberFieldF
  letI : NumberField M := hNumberFieldM
  letI : NumberField.IsTotallyReal F := hTotallyRealF
  letI : NumberField.IsTotallyReal M := hTotallyRealM
  letI : IsGalois ℚ F := hGaloisQF
  letI : IsGalois ℚ M := hGaloisQM
  letI : Algebra F M := hAlgebraFM
  letI : IsGalois F M := hGaloisFM
  have hrelation :=
    relation_bound_of_cubicRatModIntDegreeTwoNumericalBounds
      hwingberg F hcubic
  obtain ⟨q, Q, hqInjective, hqPrime, hqMod4, hqSplits,
      hQInfinite, hKilled⟩ :=
    exists_infinite_auxiliary_quotient_of_core_relation_bound
      F FixedPrimeNumerics.t (ExplicitPrimeFamily.ell - 1)
      hcubic (by norm_num [ExplicitPrimeFamily.ell]) hgenerator
      hrelation.1 hrelation.2 FixedPrimeNumerics.fixed_core_gs_numeric
  exact erdos_unit_distance_of_infinite_unramified_quotient
    F FixedPrimeNumerics.t
    (by rw [FixedPrimeNumerics.t_eq]; positivity)
    q hqPrime hqInjective hqMod4 hqSplits Q hQInfinite hKilled hgamma

end Submission.Tower
