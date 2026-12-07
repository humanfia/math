import Submission.Helpers
import Submission.Roth.Algebraic
import Submission.Roth.Approximation
import Submission.Roth.IndexLemma

namespace Submission.Roth

theorem exceptionalPairs_finite_of_no_parameterSeparatedTuple_at_bound
    (x : ℝ) (h_irr : Irrational x) {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon)
    (initialBound : ℕ)
    (hcontradiction : ParameterSeparatedTuple x parameters initialBound → False) :
    (exceptionalPairs x parameters.delta).Finite := by
  by_contra hfinite
  apply hcontradiction
  exact parameterSeparatedTuple x parameters h_irr initialBound hfinite

/-- Reduction from a supplied finiteness theorem at the truncated exponent to
the exact exceptional-pair finiteness statement. This elementary wrapper does
not implement the remaining auxiliary-polynomial or Roth--Dyson argument. -/
theorem finite_approximation_pairs_of_core
    (x : ℝ) (h_irr : Irrational x) (h_alg : IsAlgebraic ℤ x)
    (epsilon : ℝ) (h_epsilon : 0 < epsilon)
    (core : ∀ (f : Polynomial ℤ), f ≠ 0 → Polynomial.aeval x f = 0 →
      2 ≤ f.natDegree →
      ∀ parameters : Parameters f.natDegree epsilon,
        (exceptionalPairs x parameters.delta).Finite) :
    (exceptionalPairs x epsilon).Finite := by
  obtain ⟨f, hf_ne, hf_root, hf_degree⟩ :=
    Submission.Helpers.exists_integerPolynomial_of_irrational_algebraic
      x h_irr h_alg
  let parameters := Classical.choice
    (Parameters.exists_of_pos (degree := f.natDegree) h_epsilon)
  exact finite_exceptionalPairs_of_le_exponent x parameters.delta_le_epsilon
    (core f hf_ne hf_root hf_degree parameters)

/-- The same reduction with the infinite-case output made explicit: after the
parameter package is fixed, the remaining core only has to refute the
parameter-separated exceptional tuple constructed in `Approximation.lean`. -/
theorem finite_approximation_pairs_of_separatedTuple_contradiction
    (x : ℝ) (h_irr : Irrational x) (h_alg : IsAlgebraic ℤ x)
    (epsilon : ℝ) (h_epsilon : 0 < epsilon)
    (core : ∀ (f : Polynomial ℤ), f ≠ 0 → Polynomial.aeval x f = 0 →
      2 ≤ f.natDegree →
      ∀ parameters : Parameters f.natDegree epsilon,
        ∃ initialBound, 2 ≤ initialBound ∧
          (ParameterSeparatedTuple x parameters initialBound → False)) :
    (exceptionalPairs x epsilon).Finite := by
  obtain ⟨f, hf_ne, hf_root, hf_degree⟩ :=
    Submission.Helpers.exists_integerPolynomial_of_irrational_algebraic
      x h_irr h_alg
  let parameters := Classical.choice
    (Parameters.exists_of_pos (degree := f.natDegree) h_epsilon)
  obtain ⟨initialBound, _, hcontradiction⟩ :=
    core f hf_ne hf_root hf_degree parameters
  apply finite_exceptionalPairs_of_le_exponent x parameters.delta_le_epsilon
  exact exceptionalPairs_finite_of_no_parameterSeparatedTuple_at_bound
    x h_irr parameters initialBound hcontradiction

theorem parameter_exceptionalPairs_finite
    (x : ℝ) (h_irr : Irrational x) (h_alg : IsAlgebraic ℤ x)
    (algebraicData : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters algebraicData.polynomial.natDegree epsilon) :
    (exceptionalPairs x parameters.delta).Finite := by
  by_contra hfinite
  let initialBound := dysonInitialBound x h_alg algebraicData parameters
  let tupleData := balancedTupleData x parameters h_irr initialBound
    (dysonInitialBound_two_le x h_alg algebraicData parameters) hfinite
  obtain ⟨coefficient, polynomial, hcoefficient, hpolynomial,
      _hpolynomial_ne, hnorm, _halgebraicIndex, hrationalIndex⟩ :=
    exists_balancedTransferredAuxiliaryPolynomial x h_alg algebraicData parameters
      (transferInitialBound_le_dysonInitialBound x h_alg algebraicData parameters)
      tupleData
  subst polynomial
  exact (not_hasIndexAtLeast_of_dyson_height x h_alg algebraicData parameters
    tupleData coefficient hcoefficient hnorm) hrationalIndex

theorem roth_finite_approximation_pairs
    (x : ℝ) (h_irr : Irrational x) (h_alg : IsAlgebraic ℤ x)
    (epsilon : ℝ) (h_epsilon : 0 < epsilon) :
    (exceptionalPairs x epsilon).Finite := by
  obtain ⟨polynomial, hpolynomial_ne, hpolynomial_root, hdegree⟩ :=
    Submission.Helpers.exists_integerPolynomial_of_irrational_algebraic
      x h_irr h_alg
  let algebraicData := uniformAlgebraicDataOfPolynomial x h_alg polynomial
    hpolynomial_ne hpolynomial_root hdegree
  let parameters := Classical.choice
    (Parameters.exists_of_pos (degree := polynomial.natDegree) h_epsilon)
  apply finite_exceptionalPairs_of_le_exponent x parameters.delta_le_epsilon
  exact parameter_exceptionalPairs_finite x h_irr h_alg algebraicData parameters

end Submission.Roth
