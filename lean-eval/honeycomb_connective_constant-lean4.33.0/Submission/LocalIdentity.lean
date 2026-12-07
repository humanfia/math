import Submission.LocalPair
import Submission.PolygonWinding

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.LocalIdentity

open Submission.MidEdge Submission.Geometry Submission.Observable Submission.LocalPartition
  Submission.LocalConfiguration Submission.LocalTriplet Submission.LocalBijection
  Submission.LocalPair Submission.LocalCancellation Submission.Strip
  Submission.PolygonWinding

noncomputable instance (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) :
    Fintype (AvoidingLocalWalk domain startEdge vertex) := Fintype.ofFinite _

lemma startTripletConfiguration_contribution (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (triplet : StartLocalTriplet startEdge vertex) :
    localConfigurationContribution domain startEdge vertex
        (startTripletConfiguration domain startEdge vertex vertexMem triplet) =
      localDisplacement vertex triplet.2 *
        (if triplet.2 = startEdge.direction then 1
          else walkWeight startEdge (oneEdgeWalk vertex.side triplet.2)) := by
  rcases triplet with ⟨trivial, target⟩
  have trivialDirection := trivialTarget_eq_startDirection startEdge vertex trivial
  by_cases target_eq : target = trivial.1
  · subst target
    simp [startTripletConfiguration, localConfigurationContribution, trivialDirection]
  · have target_ne_start : target ≠ startEdge.direction := by
      rw [← trivialDirection]
      exact target_eq
    simp [startTripletConfiguration, localConfigurationContribution, localWalkContribution,
      target_eq, target_ne_start]

theorem startLocalTriplet_sum_eq_zero (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) :
    ∑ triplet : StartLocalTriplet startEdge vertex,
      localConfigurationContribution domain startEdge vertex
        (startTripletConfiguration domain startEdge vertex vertexMem triplet) = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro trivial _
  rw [show (∑ target : Fin 3,
      localConfigurationContribution domain startEdge vertex
        (startTripletConfiguration domain startEdge vertex vertexMem (trivial, target))) =
      ∑ target : Fin 3, localDisplacement vertex target *
        (if target = startEdge.direction then 1
          else walkWeight startEdge (oneEdgeWalk vertex.side target)) by
    apply Finset.sum_congr rfl
    intro target _
    exact startTripletConfiguration_contribution domain startEdge vertex vertexMem
      (trivial, target)]
  rw [← startEdge_endpoint_eq_of_trivial startEdge vertex trivial]
  exact start_triplet_cancellation startEdge vertex.side

lemma avoidingTripletConfiguration_contribution (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (triplet : AvoidingLocalTriplet domain startEdge vertex) :
    localConfigurationContribution domain startEdge vertex
        (avoidingTripletConfiguration domain startEdge vertex vertexMem startBoundary triplet) =
      walkTripletContribution vertex startEdge triplet.1.2.1
        triplet.1.2.1.endDirection triplet.2 := by
  rcases triplet with ⟨base, target⟩
  by_cases target_eq : target = base.2.1.endDirection
  · subst target
    simp [avoidingTripletConfiguration, localConfigurationContribution,
      avoidingLocalWalk_base_tripletContribution]
  · rw [avoidingLocalWalk_extension_tripletContribution domain startEdge vertex base target
      target_eq]
    simp [avoidingTripletConfiguration, localConfigurationContribution, localWalkContribution,
      target_eq]

theorem avoidingLocalTriplet_sum_eq_zero (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge) :
    ∑ triplet : AvoidingLocalTriplet domain startEdge vertex,
      localConfigurationContribution domain startEdge vertex
        (avoidingTripletConfiguration domain startEdge vertex vertexMem startBoundary triplet) = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro base _
  rw [show (∑ target : Fin 3,
      localConfigurationContribution domain startEdge vertex
        (avoidingTripletConfiguration domain startEdge vertex vertexMem startBoundary
          (base, target))) =
      ∑ target : Fin 3,
        walkTripletContribution vertex startEdge base.2.1 base.2.1.endDirection target by
    apply Finset.sum_congr rfl
    intro target _
    exact avoidingTripletConfiguration_contribution domain startEdge vertex vertexMem
      startBoundary (base, target)]
  exact avoidingLocalWalk_triplet_cancellation domain startEdge vertex base

theorem localConfiguration_sum_eq_zero_of_orientation (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (orientationLaws : ∀ pair : FinalLoopLocalWalk domain startEdge vertex,
      FinalLoopOrientationLaw domain startEdge vertex pair) :
    ∑ configuration : AugmentedLocalConfiguration domain startEdge vertex,
      localConfigurationContribution domain startEdge vertex configuration = 0 := by
  let equivalence := localCancellationFiberEquiv domain startEdge vertex vertexMem startBoundary
  rw [← Fintype.sum_equiv equivalence
    (fun fiber => localConfigurationContribution domain startEdge vertex (equivalence fiber))
    (localConfigurationContribution domain startEdge vertex) (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [show (∑ triplet : StartLocalTriplet startEdge vertex,
      localConfigurationContribution domain startEdge vertex (equivalence (.inl triplet))) = 0 by
    exact startLocalTriplet_sum_eq_zero domain startEdge vertex vertexMem]
  rw [show (∑ triplet : AvoidingLocalTriplet domain startEdge vertex,
      localConfigurationContribution domain startEdge vertex
        (equivalence (.inr (.inl triplet)))) = 0 by
    exact avoidingLocalTriplet_sum_eq_zero domain startEdge vertex vertexMem startBoundary]
  rw [show (∑ pair : FinalLoopLocalWalk domain startEdge vertex,
      localConfigurationContribution domain startEdge vertex
        (equivalence (.inr (.inr pair)))) = 0 by
    change ∑ pair : FinalLoopLocalWalk domain startEdge vertex,
      localWalkContribution domain startEdge vertex pair.1 = 0
    exact finalLoopContribution_sum_eq_zero domain startEdge vertex fun pair =>
      finalLoopPairingLaw_of_orientation domain startEdge vertex pair (orientationLaws pair)]
  simp

theorem localObservableSum_eq_zero_of_orientation (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (orientationLaws : ∀ pair : FinalLoopLocalWalk domain startEdge vertex,
      FinalLoopOrientationLaw domain startEdge vertex pair) :
    localObservableSum domain startEdge vertex = 0 := by
  rw [localObservableSum_eq_configuration_sum]
  exact localConfiguration_sum_eq_zero_of_orientation domain startEdge vertex vertexMem
    startBoundary orientationLaws

theorem localObservableSum_eq_zero_of_not_mismatched (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (notMismatched : ∀ pair : FinalLoopLocalWalk domain startEdge vertex,
      ¬FinalLoopHasMismatchedOrientation domain startEdge vertex pair) :
    localObservableSum domain startEdge vertex = 0 := by
  apply localObservableSum_eq_zero_of_orientation domain startEdge vertex vertexMem startBoundary
  intro pair
  exact finalLoopOrientationLaw_of_not_mismatched domain startEdge vertex pair
    (notMismatched pair)

theorem finiteStrip_localObservableSum_eq_zero (width height : ℕ)
    (height_pos : 1 ≤ height) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ (finiteStrip width height).vertices) :
    localObservableSum (finiteStrip width height) distinguishedStartEdge vertex = 0 := by
  apply localObservableSum_eq_zero_of_not_mismatched
  · exact vertexMem
  · exact distinguishedStartEdge_boundary width height height_pos
  · exact finiteStrip_finalLoop_not_mismatched vertex

end Submission.LocalIdentity
