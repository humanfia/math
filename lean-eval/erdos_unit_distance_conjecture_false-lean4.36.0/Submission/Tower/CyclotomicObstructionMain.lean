import Submission.Tower.Cohomology.CyclotomicObstructionRankBound
import Submission.Tower.FixedMainReduction

namespace Submission.Tower

set_option linter.style.haveILetI false

/-- The cyclotomic obstruction-color bound supplies the last relation-rank
input to the fixed construction, yielding the exact unit-distance theorem. -/
theorem erdos_unit_distance_of_cyclotomic_obstruction :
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
      hcubic, _hdegree, hdisc, helem, hpgroup, hunramified,
      _hgenerator, _hnumeric, hgamma⟩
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
  have hrelationBound :=
    ModThreeFiniteQuotientRank.fixed_global_relation_bound
      F hcubic hdisc
  obtain ⟨q, Q, hqInjective, hqPrime, hqMod4, hqSplits,
      hQInfinite, hKilled⟩ :=
    exists_infinite_auxiliary_quotient_of_absolute_relation_bound
      F M 67454 (ExplicitPrimeFamily.ell - 1) FixedPrimeNumerics.t
      hcubic hunramified hpgroup helem
      (by norm_num [ExplicitPrimeFamily.ell])
      hrelationBound.1 hrelationBound.2
      FixedPrimeNumerics.fixed_obstruction_relation_gs_numeric
  exact erdos_unit_distance_of_infinite_unramified_quotient
    F FixedPrimeNumerics.t
    (by rw [FixedPrimeNumerics.t_eq]; positivity)
    q hqPrime hqInjective hqMod4 hqSplits Q hQInfinite hKilled hgamma

end Submission.Tower
