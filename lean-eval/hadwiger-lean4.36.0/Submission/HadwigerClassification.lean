import Submission.CutTreeHalfspaceClipping
import Submission.IntrinsicVolumes
import Submission.KlainCosineEdgeCases
import Submission.KlainCenteredCosineRecovery
import Submission.KlainFiniteDegreeSmoothing
import Submission.KlainFiniteCosineInversion
import Submission.KlainFiniteCosineHarmonicAction
import Submission.KlainFiniteHarmonicInversion
import Submission.KlainHarmonicEquatorialAverage
import Submission.KlainInvariantPolynomialDescent
import Submission.KlainSpherePoleIntegration
import Submission.KlainFiniteLpRegularization
import Submission.KlainPolytopeSegmentCertificate
import Submission.KlainSimplexCancellation
import Submission.KlainPolytopeTriangulation
import Submission.KlainSymmetricApproximation
import Submission.PolytopeApproximation
import Submission.PolytopeCutDecomposition
import Submission.RankInduction
import Submission.SimpleValuationOne
import Submission.SimplexHalfspaceClipping
import Submission.SimplexParameterizedEdgeSplit
import Submission.SimplexRefinement
import Submission.SteinerTheory
import Submission.ZeroDimensional

open LeanEval.ConvexGeometry

namespace Submission

theorem hadwiger_classification_base : Module.finrank ℝ (valuations 0) = 1 :=
  hadwiger_zero

noncomputable def valuationBasisOfSpan {n : ℕ} (v : Fin (n + 1) → valuations n)
    (hli : LinearIndependent ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    Module.Basis (Fin (n + 1)) ℝ (valuations n) :=
  Module.Basis.mk hli (by rw [hspan])

theorem finrank_valuations_of_basis {n : ℕ} (v : Fin (n + 1) → valuations n)
    (hli : LinearIndependent ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    Module.finrank ℝ (valuations n) = n + 1 := by
  rw [Module.finrank_eq_card_basis (valuationBasisOfSpan v hli hspan), Fintype.card_fin]

theorem normalizedSimpleClassification_one :
    NormalizedSimpleClassification 1 := by
  intro f hsimple hcube body
  obtain ⟨coefficient, hcoefficient⟩ :=
    simpleValuation_eq_smul_volume_one f hsimple
  change f = coefficient • volumeValuation 1 at hcoefficient
  have hcoefficientZero : coefficient = 0 := by
    have hcubeValue := hcube
    rw [hcoefficient] at hcubeValue
    simpa using hcubeValue
  rw [hcoefficient, hcoefficientZero, zero_smul]
  rfl

theorem normalizedSimpleClassification_all (n : ℕ) :
    NormalizedSimpleClassification n := by
  induction n using Nat.twoStepInduction with
  | zero =>
      exact normalizedSimpleClassification_zero
  | one =>
      exact normalizedSimpleClassification_one
  | more dimension _ hnext =>
      exact normalizedSimpleClassification_add_two hnext

theorem simpleValuation_eq_smul_volume (n : ℕ) (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ)) :
    ∃ coefficient : ℝ,
      f = coefficient • intrinsicValuation n (Fin.last n) := by
  let coefficient :=
    (f : ConvexBody (E n) → ℝ) (coordinateUnitCube n)
  refine ⟨coefficient, ?_⟩
  apply Subtype.ext
  funext body
  have hnormalized :=
    normalizedSimpleClassification_all n
      (normalizeSimpleValuation f)
      (normalizeSimpleValuation_isSimple f hsimple)
      (normalizeSimpleValuation_cube f)
      body
  rw [normalizeSimpleValuation_apply] at hnormalized
  change
    (f : ConvexBody (E n) → ℝ) body =
      coefficient *
        intrinsicVolumeCandidate n (Fin.last n) body
  rw [intrinsicVolumeCandidate_top]
  exact sub_eq_zero.mp hnormalized

theorem hadwiger_classification (n : ℕ) :
    Module.finrank ℝ (valuations n) = n + 1 := by
  induction n with
  | zero =>
      exact hadwiger_zero
  | succ dimension inductionHypothesis =>
      exact hadwiger_succ_of_simple_classification
        dimension
        (simpleValuation_eq_smul_volume (dimension + 1))
        inductionHypothesis

end Submission
