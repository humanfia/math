import Submission.Tower.FixedCyclicCubicBase
import Submission.Tower.FixedInfiniteQuotient
import Submission.Tower.ShafarevichKummerBound
import Submission.Tower.Cohomology.WingbergEndpointControl
import Submission.Tower.Cohomology.RationalEndpointCoordinates
import Submission.Tower.Cohomology.RationalEndpointBounds
import Submission.Tower.Cohomology.RationalFiniteQuotientEndpointBounds
import Submission.Tower.Cohomology.RationalNumericalEndpointBounds
import Submission.Tower.AdmissibleTower

/-!
The complete fixed construction, reduced to a totally-real cubic relation
bound.  Two exact global-duality interfaces imply that bound: the direct
Shafarevich--Koch injection and the dimension-only Wingberg--Bockstein short
exact sequence.
-/

namespace Submission.Tower

open NumberField
open ShafarevichKummerBound
open WingbergNumericalBridge
open RationalEndpointCoordinates
open RationalEndpointBounds
open RationalFiniteQuotientEndpointBounds
open RationalNumericalEndpointBounds

set_option linter.style.haveILetI false

noncomputable section

local instance (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Module (ZMod 3) (UnramifiedKummer.kummerThreeAdd R K) :=
  UnramifiedKummer.kummerThreeAdd.module R K

/-- The precise global-duality input still missing from pinned Mathlib.  The
fixed construction only needs its totally-real cubic specialization. -/
def CubicUnramifiedKummerDuality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    Module.finrank ℚ F = 3 →
      ∃ relationsToKummerDual :
          Relations (MaxUnramifiedProPGaloisGroup F 3) →ₗ[ZMod 3]
            Module.Dual (ZMod 3)
              (UnramifiedKummer.kummerThreeAdd (𝓞 F) F),
        Function.Injective relationsToKummerDual

/-- The numerical form of the sole remaining arithmetic input. -/
def CubicUnramifiedRelationBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    Module.finrank ℚ F = 3 →
      H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
        relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
          Nat.clog 3 (NumberField.classNumber F) + 2

/-- The coarser relation estimate used by the ramification-cokernel route.
Unlike `CubicUnramifiedRelationBound`, this is requested only for the exact
fixed discriminant certificate, since the numerical constant is not uniform
over all cubic fields. -/
def FixedCubicAbsoluteRelationBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    Module.finrank ℚ F = 3 →
      (NumberField.discr F).natAbs =
        (∏ i, ExplicitPrimeFamily.r i) ^ 2 →
      H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
        relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤ 67448

/-- The fixed coarse relation estimate is already sufficient for the exact
challenge theorem.  All prime selection, quotient infinitude, tower,
lattice, and geometry arguments below this interface are unconditional. -/
theorem erdos_unit_distance_of_fixed_absolute_relation_bound
    (hrelation : FixedCubicAbsoluteRelationBound) :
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
  have hrelationBound := hrelation F hcubic hdisc
  obtain ⟨q, Q, hqInjective, hqPrime, hqMod4, hqSplits,
      hQInfinite, hKilled⟩ :=
    exists_infinite_auxiliary_quotient_of_absolute_relation_bound
      F M 67448 (ExplicitPrimeFamily.ell - 1) FixedPrimeNumerics.t
      hcubic hunramified hpgroup helem
      (by norm_num [ExplicitPrimeFamily.ell])
      hrelationBound.1 hrelationBound.2
      FixedPrimeNumerics.fixed_absolute_relation_gs_numeric
  exact erdos_unit_distance_of_infinite_unramified_quotient
    F FixedPrimeNumerics.t
    (by rw [FixedPrimeNumerics.t_eq]; positivity)
    q hqPrime hqInjective hqMod4 hqSplits Q hQInfinite hKilled hgamma

/-- Once the cubic relation bound is proved, every remaining arithmetic,
group-theoretic, tower, lattice, and planar-counting step composes to the exact
challenge statement. -/
theorem erdos_unit_distance_of_cubic_unramified_relation_bound
    (hrelation : CubicUnramifiedRelationBound) :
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
      hcubic, _hdegree, _hdisc, helem, hpgroup, hunramified,
      _hgenerator, hnumeric, hgamma⟩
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
  have hrelationBound := hrelation F hcubic
  obtain ⟨q, Q, hqInjective, hqPrime, hqMod4, hqSplits,
      hQInfinite, hKilled⟩ :=
    exists_infinite_auxiliary_quotient_of_relation_bound
      F M (ExplicitPrimeFamily.ell - 1) FixedPrimeNumerics.t
      hcubic hunramified hpgroup helem
      (by norm_num [ExplicitPrimeFamily.ell])
      hrelationBound.1 hrelationBound.2 hnumeric
  exact erdos_unit_distance_of_infinite_unramified_quotient
    F FixedPrimeNumerics.t
    (by rw [FixedPrimeNumerics.t_eq]; positivity)
    q hqPrime hqInjective hqMod4 hqSplits Q hQInfinite hKilled hgamma

/-- The direct Shafarevich--Koch injection implies the numerical relation
bound used by the fixed construction. -/
theorem erdos_unit_distance_of_cubic_unramified_kummer_duality
    (hduality : CubicUnramifiedKummerDuality) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  apply erdos_unit_distance_of_cubic_unramified_relation_bound
  intro F _ _ _ hcubic
  obtain ⟨relationsToKummerDual, hdualityInjective⟩ :=
    hduality F hcubic
  exact cubicTotallyReal_relation_bound_of_kummer_duality_injection
    F hcubic (MaxUnramifiedProPGaloisGroup F 3)
    relationsToKummerDual hdualityInjective

/-- The exact Wingberg--Bockstein sequence is an alternative sufficient
global-duality input for the complete fixed construction. -/
theorem erdos_unit_distance_of_cubic_wingberg_bockstein_exact
    (hwingberg : CubicWingbergBocksteinExact) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  apply erdos_unit_distance_of_cubic_unramified_relation_bound
  intro F _ _ _ hcubic
  exact relation_bound_of_cubicWingbergBocksteinExact
    hwingberg F hcubic

/-- For the final numerical estimate, it is enough to inject the two dual
integral-cohomology endpoints into the universal-norm quotient and the
class-group three-torsion.  Endpoint surjectivity is not needed. -/
theorem erdos_unit_distance_of_cubic_wingberg_endpoint_control
    (hwingberg : CubicWingbergEndpointControl) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  apply erdos_unit_distance_of_cubic_unramified_relation_bound
  intro F _ _ _ hcubic
  exact relation_bound_of_cubicWingbergEndpointControl
    hwingberg F hcubic

/-- Equivalently, it is enough to construct the two arithmetic endpoint
injections after the checked dimension shifts to discrete `ℚ/ℤ`
cohomology. -/
theorem erdos_unit_distance_of_cubic_ratModInt_endpoint_control
    (hwingberg : CubicRatModIntEndpointControl) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) :=
  erdos_unit_distance_of_cubic_wingberg_endpoint_control
    (cubicWingbergEndpointControl_of_ratModInt hwingberg)

/-- Equivalently again, the degree-one arithmetic input may be stated on
concrete locally constant `ℚ/ℤ`-valued characters modulo threefold lifts;
only the degree-two Schur-multiplier endpoint remains in cohomological
coordinates. -/
theorem erdos_unit_distance_of_cubic_ratModInt_character_endpoint_control
    (hwingberg : CubicRatModIntCharacterEndpointControl) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) :=
  erdos_unit_distance_of_cubic_wingberg_endpoint_control
    (cubicWingbergEndpointControl_of_ratModIntCharacter hwingberg)

/-- The degree-one character injection can be weakened further to
finite-dimensionality and the direct class-number logarithm bound.  Together
with the degree-two universal-norm injection, this still yields the exact
challenge theorem. -/
theorem erdos_unit_distance_of_cubic_ratModInt_character_endpoint_bounds
    (hwingberg : CubicRatModIntCharacterEndpointBounds) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  apply erdos_unit_distance_of_cubic_unramified_relation_bound
  intro F _ _ _ hcubic
  exact relation_bound_of_cubicWingbergEndpointBounds
    (cubicWingbergEndpointBounds_of_ratModIntCharacter hwingberg)
    F hcubic

/-- It is enough at degree one to bound the rank of characters modulo three
on every finite quotient.  The checked finite-family descent promotes those
bounds to the required global character bound. -/
theorem erdos_unit_distance_of_cubic_ratModInt_finiteQuotient_endpoint_bounds
    (hwingberg : CubicRatModIntFiniteQuotientEndpointBounds) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) :=
  erdos_unit_distance_of_cubic_ratModInt_character_endpoint_bounds
    (cubicCharacterEndpointBounds_of_finiteQuotient hwingberg)

/-- At degree one it is enough to bound the cardinality of the
abelianization of every finite quotient by the base-field class number.
Finite abelian duality and finite-family descent supply all subsequent
character-space bounds. -/
theorem erdos_unit_distance_of_cubic_ratModInt_finiteAbelianization_endpoint_bounds
    (hwingberg : CubicRatModIntFiniteAbelianizationEndpointBounds) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) :=
  erdos_unit_distance_of_cubic_ratModInt_finiteQuotient_endpoint_bounds
    (cubicFiniteQuotientEndpointBounds_of_finiteAbelianization hwingberg)

/-- The degree-one input may be stated in the standard field-theoretic form:
every finite everywhere-unramified abelian extension has Galois-group
cardinality at most the class number.  The fixed-field realization of finite
quotient abelianizations supplies the previous interface. -/
theorem erdos_unit_distance_of_cubic_ratModInt_classField_endpoint_bounds
    (hwingberg : CubicRatModIntClassFieldEndpointBounds) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) :=
  erdos_unit_distance_of_cubic_ratModInt_finiteAbelianization_endpoint_bounds
    (cubicFiniteAbelianizationEndpointBounds_of_classField hwingberg)

/-- Weakest checked arithmetic interface: at degree two only
finite-dimensionality and a dimension bound by two are needed; at degree one
the input is the standard field-theoretic unramified abelian class-number
bound.  No explicit endpoint injection is required. -/
theorem erdos_unit_distance_of_cubic_ratModInt_classField_numerical_bounds
    (hwingberg : CubicRatModIntClassFieldNumericalEndpointBounds) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  apply erdos_unit_distance_of_cubic_unramified_relation_bound
  intro F _ _ _ hcubic
  exact relation_bound_of_cubicWingbergEndpointDimensionBounds
    (cubicWingbergEndpointDimensionBounds_of_ratModIntNumerical
      (cubicRatModIntNumericalEndpointBounds_of_classField hwingberg))
    F hcubic

/-- It is enough to prove the two arithmetic Wingberg endpoint
identifications: the Bockstein maps, their dual exact sequence, and the
continuous-cohomology middle comparison are all constructed upstream. -/
theorem erdos_unit_distance_of_cubic_wingberg_endpoints
    (hwingberg : CubicWingbergEndpoints) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) :=
  erdos_unit_distance_of_cubic_wingberg_endpoint_control
    (cubicWingbergEndpointControl_of_endpoints hwingberg)

end

end Submission.Tower
