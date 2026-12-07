import Submission.LocalTriplet

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.LocalBijection

open Submission.Helpers Submission.MidEdge Submission.Observable Submission.WalkOperations
  Submission.LocalPartition Submission.LocalConfiguration Submission.LocalTriplet

lemma endpoint_eq_of_incidentEdge_eq (vertex : HoneycombVertex) (direction : Fin 3)
    (edge : HoneycombEdge) (edge_eq : incidentEdge vertex direction = edge) :
    edge.endpoint vertex.side = vertex := by
  subst edge
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [HoneycombEdge.endpoint, HoneycombEdge.trueEndpoint,
      HoneycombEdge.falseEndpoint, incidentEdge, step]

lemma contained_startVertex_eq_boundary_endpoint {n : ℕ} (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex) (direction : Fin 3)
    (edge_eq : incidentEdge vertex direction = startEdge)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (walk : MidEdgeWalkData n) (walkContained : WalkContainedIn domain startEdge walk) :
    walk.startVertex startEdge = vertex := by
  have endpoint_eq := endpoint_eq_of_incidentEdge_eq vertex direction startEdge edge_eq
  have startMem : walk.startVertex startEdge ∈ domain.vertices := by
    simpa [MidEdgeWalkData.startVertex, vertexAtFrom] using walkContained 0
  unfold MidEdgeWalkData.startVertex
  by_cases startSide : walk.startAtTrueEndpoint = vertex.side
  · rw [startSide, endpoint_eq]
  · have otherSide : walk.startAtTrueEndpoint = !vertex.side :=
      Bool.eq_not_of_ne startSide
    change startEdge.endpoint walk.startAtTrueEndpoint ∈ domain.vertices at startMem
    rw [otherSide] at startMem ⊢
    rw [← endpoint_eq] at vertexMem
    unfold FiniteDomain.IsBoundaryEdge at startBoundary
    cases vertexSide : vertex.side <;>
      simp only [vertexSide, Bool.not_false, Bool.not_true, HoneycombEdge.endpoint,
        ↓reduceIte] at vertexMem startMem ⊢
    · have falseMem : startEdge.falseEndpoint ∈ domain.vertices := by
        simpa [HoneycombEdge.endpoint] using vertexMem
      have trueNotMem : startEdge.trueEndpoint ∉ domain.vertices := by
        simpa [falseMem] using startBoundary
      exact (trueNotMem startMem).elim
    · have trueMem : startEdge.trueEndpoint ∈ domain.vertices := by
        simpa [HoneycombEdge.endpoint] using vertexMem
      have falseNotMem : startEdge.falseEndpoint ∉ domain.vertices := by
        simpa [trueMem] using startBoundary
      exact (falseNotMem startMem).elim

lemma avoidingLocalWalk_targetEdge_ne_start (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (base : AvoidingLocalWalk domain startEdge vertex) (target : Fin 3) :
    incidentEdge vertex target ≠ startEdge := by
  intro edge_eq
  have start_eq := contained_startVertex_eq_boundary_endpoint domain startEdge vertex target
    edge_eq vertexMem startBoundary base.2.1
    (mem_domainMidEdgeWalksTo_iff.mp base.2.2.1).2.1
  exact base.2.2.2 0 start_eq

abbrev StartLocalTriplet (startEdge : HoneycombEdge) (vertex : HoneycombVertex) :=
  LocalTrivialConfiguration startEdge vertex × Fin 3

abbrev AvoidingLocalTriplet (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) :=
  AvoidingLocalWalk domain startEdge vertex × Fin 3

abbrev FinalLoopLocalWalk (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) :=
  {configuration : LocalWalkConfiguration domain startEdge vertex //
    configuration.2.2.1.endVertex startEdge ≠ vertex ∧
      ¬WalkAvoidsVertex startEdge configuration.2.2.1 vertex}

abbrev LocalCancellationFiber (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) :=
  StartLocalTriplet startEdge vertex ⊕
    (AvoidingLocalTriplet domain startEdge vertex ⊕
      FinalLoopLocalWalk domain startEdge vertex)

lemma trivialTarget_eq_startDirection (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (trivial : LocalTrivialConfiguration startEdge vertex) :
    trivial.1 = startEdge.direction := by
  simpa using congrArg HoneycombEdge.direction trivial.2

lemma startEdge_endpoint_eq_of_trivial (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (trivial : LocalTrivialConfiguration startEdge vertex) :
    startEdge.endpoint vertex.side = vertex := by
  exact endpoint_eq_of_incidentEdge_eq vertex trivial.1 startEdge trivial.2

def startTripletConfiguration (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (vertexMem : vertex ∈ domain.vertices)
    (triplet : StartLocalTriplet startEdge vertex) :
    AugmentedLocalConfiguration domain startEdge vertex := by
  by_cases target_eq : triplet.2 = triplet.1.1
  · exact .inl triplet.1
  · apply Sum.inr
    let length : Fin domain.vertices.card :=
      ⟨0, Finset.card_pos.mpr ⟨vertex, vertexMem⟩⟩
    have startVertexMem : startEdge.endpoint vertex.side ∈ domain.vertices := by
      rw [startEdge_endpoint_eq_of_trivial startEdge vertex triplet.1]
      exact vertexMem
    have target_ne_start : triplet.2 ≠ startEdge.direction := by
      rw [← trivialTarget_eq_startDirection startEdge vertex triplet.1]
      exact target_eq
    exact ⟨triplet.2, length,
      ⟨oneEdgeWalk vertex.side triplet.2,
        by
          simpa [length, startEdge_endpoint_eq_of_trivial startEdge vertex triplet.1] using
            oneEdgeWalk_mem_domainMidEdgeWalksTo domain startEdge vertex.side triplet.2
              startVertexMem target_ne_start⟩⟩

def avoidingTripletConfiguration (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (vertexMem : vertex ∈ domain.vertices)
    (startBoundary : domain.IsBoundaryEdge startEdge)
    (triplet : AvoidingLocalTriplet domain startEdge vertex) :
    AugmentedLocalConfiguration domain startEdge vertex := by
  apply Sum.inr
  by_cases target_eq : triplet.2 = triplet.1.2.1.endDirection
  · exact avoidingLocalWalkConfiguration domain startEdge vertex triplet.1
  · let length : Fin domain.vertices.card :=
      ⟨triplet.1.1 + 1,
        avoidingLocalWalk_extension_length_lt domain startEdge vertex vertexMem triplet.1
          triplet.2 target_eq
          (avoidingLocalWalk_targetEdge_ne_start domain startEdge vertex vertexMem startBoundary
            triplet.1 triplet.2)⟩
    exact ⟨triplet.2, length,
      ⟨extendWalk triplet.1.2.1 triplet.2,
        avoidingLocalWalk_extension_mem domain startEdge vertex vertexMem triplet.1 triplet.2
          target_eq
          (avoidingLocalWalk_targetEdge_ne_start domain startEdge vertex vertexMem startBoundary
            triplet.1 triplet.2)⟩⟩

def localCancellationFiberConfiguration (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge) :
    LocalCancellationFiber domain startEdge vertex →
      AugmentedLocalConfiguration domain startEdge vertex
  | .inl triplet => startTripletConfiguration domain startEdge vertex vertexMem triplet
  | .inr (.inl triplet) =>
      avoidingTripletConfiguration domain startEdge vertex vertexMem startBoundary triplet
  | .inr (.inr finalLoop) => .inr finalLoop.1

lemma endpointSelector_eq (edge : HoneycombEdge) (vertex : HoneycombVertex)
    (selector : Bool) (sideEndpoint : edge.endpoint vertex.side = vertex)
    (selectorEndpoint : edge.endpoint selector = vertex) :
    selector = vertex.side := by
  by_contra selectors_ne
  have selector_eq : selector = !vertex.side := Bool.eq_not_of_ne selectors_ne
  rw [selector_eq] at selectorEndpoint
  cases vertexSide : vertex.side <;>
    simp only [vertexSide, Bool.not_false, Bool.not_true, HoneycombEdge.endpoint,
      ↓reduceIte] at sideEndpoint selectorEndpoint
  · have sidesEqual := congrArg HoneycombVertex.side (selectorEndpoint.trans sideEndpoint.symm)
    simp [HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint,
      Submission.CycleTopology.step_side] at sidesEqual
  · have sidesEqual := congrArg HoneycombVertex.side (selectorEndpoint.trans sideEndpoint.symm)
    simp [HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint,
      Submission.CycleTopology.step_side] at sidesEqual

lemma zeroWalk_eq_oneEdgeWalk (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (target : Fin 3) (walk : MidEdgeWalkData 0)
    (startVertex_eq : walk.startVertex startEdge = vertex)
    (sideEndpoint : startEdge.endpoint vertex.side = vertex)
    (endDirection_eq : walk.endDirection = target) :
    walk = oneEdgeWalk vertex.side target := by
  cases walk with
  | mk selector directions endDirection =>
      have selector_eq : selector = vertex.side := by
        apply endpointSelector_eq startEdge vertex selector sideEndpoint
        simpa [MidEdgeWalkData.startVertex] using startVertex_eq
      subst selector
      have endDirection_eq' : endDirection = target := endDirection_eq
      subst endDirection
      congr
      funext index
      exact Fin.elim0 index

lemma truncatedEdge_ne_start_of_endVertex_eq {n : ℕ} (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (walk : MidEdgeWalkData (n + 1)) (target : Fin 3)
    (walkMem : walk ∈
      domainMidEdgeWalksTo domain startEdge (incidentEdge vertex target) (n + 1))
    (endVertex_eq : walk.endVertex startEdge = vertex) :
    incidentEdge vertex (truncateWalk walk).endDirection ≠ startEdge := by
  intro edge_eq
  have walkParts := mem_domainMidEdgeWalksTo_iff.mp walkMem
  have startVertex_eq := contained_startVertex_eq_boundary_endpoint domain startEdge vertex
    (truncateWalk walk).endDirection edge_eq vertexMem startBoundary walk walkParts.2.1
  have vertexInjective : Function.Injective
      (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
    (injective_vertexAtFrom_iff _ _).mpr
      ((isSelfAvoiding_iff_injective _).mp walkParts.1.1)
  have indices_eq : (0 : Fin (n + 2)) = Fin.last (n + 1) := by
    apply vertexInjective
    calc
      vertexAtFrom (walk.startVertex startEdge) walk.directions 0 =
          walk.startVertex startEdge := by simp [vertexAtFrom]
      _ = vertex := startVertex_eq
      _ = walk.endVertex startEdge := endVertex_eq.symm
      _ = vertexAtFrom (walk.startVertex startEdge) walk.directions (Fin.last (n + 1)) :=
        endVertex_eq_vertexAtFrom_last startEdge walk
  have values_eq := congrArg Fin.val indices_eq
  simp at values_eq

noncomputable def classifyLocalWalkConfiguration (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (configuration : LocalWalkConfiguration domain startEdge vertex) :
    LocalCancellationFiber domain startEdge vertex := by
  rcases configuration with ⟨target, length, walk, walkMem⟩
  by_cases endVertex_eq : walk.endVertex startEdge = vertex
  · rcases length with ⟨_ | n, length_lt⟩
    · apply Sum.inl
      let trivial : LocalTrivialConfiguration startEdge vertex :=
        ⟨startEdge.direction, by
          rw [← endVertex_eq]
          change incidentEdge (walk.startVertex startEdge) startEdge.direction = startEdge
          exact incidentEdge_endpoint startEdge walk.startAtTrueEndpoint⟩
      exact (trivial, target)
    · apply Sum.inr
      apply Sum.inl
      let baseLength : Fin domain.vertices.card := ⟨n, by omega⟩
      have truncatedEdge_ne := truncatedEdge_ne_start_of_endVertex_eq domain startEdge vertex
        vertexMem startBoundary walk target walkMem endVertex_eq
      have baseMem := truncateWalk_mem_domainMidEdgeWalksTo_at_endVertex domain startEdge vertex
        walk target walkMem endVertex_eq truncatedEdge_ne
      have baseAvoids : WalkAvoidsVertex startEdge (truncateWalk walk) vertex := by
        rw [← endVertex_eq]
        exact truncateWalk_avoids_endVertex startEdge walk
          (mem_domainMidEdgeWalksTo_iff.mp walkMem).1
      exact (⟨baseLength, ⟨truncateWalk walk, baseMem, baseAvoids⟩⟩, target)
  · by_cases walkAvoids : WalkAvoidsVertex startEdge walk vertex
    · have endDirection_eq : walk.endDirection = target :=
        endDirection_eq_of_endEdge_eq_incident startEdge walk vertex target
          (mem_domainMidEdgeWalksTo_iff.mp walkMem).2.2
      have canonicalMem : walk ∈ domainMidEdgeWalksTo domain startEdge
          (incidentEdge vertex walk.endDirection) length.1 := by
        simpa [endDirection_eq] using walkMem
      exact .inr (.inl (⟨length, ⟨walk, canonicalMem, walkAvoids⟩⟩, target))
    · exact .inr (.inr ⟨⟨target, length, ⟨walk, walkMem⟩⟩,
        endVertex_eq, walkAvoids⟩)

noncomputable def classifyLocalConfiguration (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge) :
    AugmentedLocalConfiguration domain startEdge vertex →
      LocalCancellationFiber domain startEdge vertex
  | .inl trivial => .inl (trivial, trivial.1)
  | .inr configuration =>
      classifyLocalWalkConfiguration domain startEdge vertex vertexMem startBoundary configuration

theorem classify_startTripletConfiguration (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (triplet : StartLocalTriplet startEdge vertex) :
    classifyLocalConfiguration domain startEdge vertex vertexMem startBoundary
        (startTripletConfiguration domain startEdge vertex vertexMem triplet) =
      .inl triplet := by
  rcases triplet with ⟨trivial, target⟩
  by_cases target_eq : target = trivial.1
  · subst target
    simp [startTripletConfiguration, classifyLocalConfiguration]
  · simp only [startTripletConfiguration, target_eq, ↓reduceDIte,
      classifyLocalConfiguration]
    simp only [classifyLocalWalkConfiguration, oneEdgeWalk_endVertex,
      startEdge_endpoint_eq_of_trivial startEdge vertex trivial, ↓reduceDIte]
    apply congrArg Sum.inl
    apply Prod.ext
    · apply Subtype.ext
      exact (trivialTarget_eq_startDirection startEdge vertex trivial).symm
    · rfl

theorem classify_avoidingTripletConfiguration (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (triplet : AvoidingLocalTriplet domain startEdge vertex) :
    classifyLocalConfiguration domain startEdge vertex vertexMem startBoundary
        (avoidingTripletConfiguration domain startEdge vertex vertexMem startBoundary triplet) =
      .inr (.inl triplet) := by
  rcases triplet with ⟨⟨baseLength, walk, walkMem, walkAvoids⟩, target⟩
  by_cases target_eq : target = walk.endDirection
  · subst target
    simp only [avoidingTripletConfiguration, ↓reduceDIte, avoidingLocalWalkConfiguration,
      classifyLocalConfiguration]
    have endVertex_ne := avoidingLocalWalk_endVertex_ne domain startEdge vertex
      (⟨baseLength, ⟨walk, walkMem, walkAvoids⟩⟩ :
        AvoidingLocalWalk domain startEdge vertex)
    simp only [classifyLocalWalkConfiguration, endVertex_ne, ↓reduceDIte, walkAvoids]
  · simp only [avoidingTripletConfiguration, target_eq, ↓reduceDIte,
      classifyLocalConfiguration]
    have extension_endVertex : (extendWalk walk target).endVertex startEdge = vertex := by
      rw [extendWalk_endVertex]
      exact avoidingLocalWalk_step_endVertex domain startEdge vertex
        ⟨baseLength, ⟨walk, walkMem, walkAvoids⟩⟩
    simp only [classifyLocalWalkConfiguration, extension_endVertex, ↓reduceDIte]
    apply congrArg Sum.inr
    apply congrArg Sum.inl
    rw [Prod.mk.injEq]
    constructor
    · rw [Sigma.ext_iff]
      constructor
      · apply Fin.ext
        rfl
      · apply heq_iff_eq.mpr
        apply Subtype.ext
        exact truncateWalk_extendWalk walk target
    · rfl

theorem classify_finalLoopConfiguration (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (finalLoop : FinalLoopLocalWalk domain startEdge vertex) :
    classifyLocalConfiguration domain startEdge vertex vertexMem startBoundary (.inr finalLoop.1) =
      .inr (.inr finalLoop) := by
  rcases finalLoop with ⟨configuration, endVertex_ne, not_avoids⟩
  rcases configuration with ⟨target, length, walk, walkMem⟩
  simp [classifyLocalConfiguration, classifyLocalWalkConfiguration, endVertex_ne, not_avoids]

lemma positiveWalk_endDirection_ne_truncate {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData (n + 1)) (walkValid : IsValidMidEdgeWalk startEdge walk) :
    walk.endDirection ≠ (truncateWalk walk).endDirection := by
  exact walkValid.2.2.1 (Fin.last n) (by simp)

theorem configuration_classify_trivial (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (trivial : LocalTrivialConfiguration startEdge vertex) :
    localCancellationFiberConfiguration domain startEdge vertex vertexMem startBoundary
        (classifyLocalConfiguration domain startEdge vertex vertexMem startBoundary (.inl trivial)) =
      .inl trivial := by
  simp [classifyLocalConfiguration, localCancellationFiberConfiguration,
    startTripletConfiguration]

theorem configuration_classify_walk (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge)
    (configuration : LocalWalkConfiguration domain startEdge vertex) :
    localCancellationFiberConfiguration domain startEdge vertex vertexMem startBoundary
        (classifyLocalConfiguration domain startEdge vertex vertexMem startBoundary
          (.inr configuration)) =
      .inr configuration := by
  rcases configuration with ⟨target, length, walk, walkMem⟩
  have walkParts := mem_domainMidEdgeWalksTo_iff.mp walkMem
  have endDirection_eq : walk.endDirection = target :=
    endDirection_eq_of_endEdge_eq_incident startEdge walk vertex target walkParts.2.2
  by_cases endVertex_eq : walk.endVertex startEdge = vertex
  · rcases length with ⟨_ | n, length_lt⟩
    · have startVertex_eq : walk.startVertex startEdge = vertex := by
        simpa [MidEdgeWalkData.endVertex, endpointFrom] using endVertex_eq
      let trivial : LocalTrivialConfiguration startEdge vertex :=
        ⟨startEdge.direction, by
          rw [← endVertex_eq]
          change incidentEdge (walk.startVertex startEdge) startEdge.direction = startEdge
          exact incidentEdge_endpoint startEdge walk.startAtTrueEndpoint⟩
      have target_ne : target ≠ trivial.1 := by
        rw [trivialTarget_eq_startDirection startEdge vertex trivial, ← endDirection_eq]
        exact valid_zero_endDirection_ne_startDirection startEdge walk walkParts.1
      have target_ne_start : target ≠ startEdge.direction := by
        rw [← trivialTarget_eq_startDirection startEdge vertex trivial]
        exact target_ne
      simp only [classifyLocalConfiguration, classifyLocalWalkConfiguration, endVertex_eq,
        ↓reduceDIte, localCancellationFiberConfiguration, startTripletConfiguration]
      simp only [target_ne_start, ↓reduceDIte]
      apply congrArg Sum.inr
      rw [Sigma.ext_iff]
      refine ⟨rfl, ?_⟩
      apply heq_iff_eq.mpr
      rw [Sigma.ext_iff]
      constructor
      · apply Fin.ext
        rfl
      · apply heq_iff_eq.mpr
        apply Subtype.ext
        exact (zeroWalk_eq_oneEdgeWalk startEdge vertex target walk startVertex_eq
          (startEdge_endpoint_eq_of_trivial startEdge vertex trivial) endDirection_eq).symm
    · have target_ne : target ≠ (truncateWalk walk).endDirection := by
        rw [← endDirection_eq]
        exact positiveWalk_endDirection_ne_truncate startEdge walk walkParts.1
      simp only [classifyLocalConfiguration, classifyLocalWalkConfiguration, endVertex_eq,
        ↓reduceDIte, localCancellationFiberConfiguration, avoidingTripletConfiguration,
        target_ne]
      apply congrArg Sum.inr
      rw [Sigma.ext_iff]
      refine ⟨rfl, ?_⟩
      apply heq_iff_eq.mpr
      rw [Sigma.ext_iff]
      constructor
      · apply Fin.ext
        rfl
      · apply heq_iff_eq.mpr
        apply Subtype.ext
        change extendWalk (truncateWalk walk) target = walk
        rw [← endDirection_eq]
        exact extendWalk_truncateWalk walk
  · by_cases walkAvoids : WalkAvoidsVertex startEdge walk vertex
    · simp only [classifyLocalConfiguration, classifyLocalWalkConfiguration, endVertex_eq,
        ↓reduceDIte, walkAvoids, localCancellationFiberConfiguration,
        avoidingTripletConfiguration]
      apply congrArg Sum.inr
      simp only [endDirection_eq.symm, ↓reduceDIte]
      rw [Sigma.ext_iff]
      refine ⟨endDirection_eq, ?_⟩
      cases endDirection_eq
      exact HEq.rfl
    · simp [classifyLocalConfiguration, classifyLocalWalkConfiguration, endVertex_eq,
        walkAvoids, localCancellationFiberConfiguration]

noncomputable def localCancellationFiberEquiv (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (startBoundary : domain.IsBoundaryEdge startEdge) :
    LocalCancellationFiber domain startEdge vertex ≃
      AugmentedLocalConfiguration domain startEdge vertex where
  toFun := localCancellationFiberConfiguration domain startEdge vertex vertexMem startBoundary
  invFun := classifyLocalConfiguration domain startEdge vertex vertexMem startBoundary
  left_inv fiber := by
    rcases fiber with triplet | triplet | finalLoop
    · exact classify_startTripletConfiguration domain startEdge vertex vertexMem startBoundary triplet
    · exact classify_avoidingTripletConfiguration domain startEdge vertex vertexMem startBoundary
        triplet
    · exact classify_finalLoopConfiguration domain startEdge vertex vertexMem startBoundary finalLoop
  right_inv configuration := by
    rcases configuration with trivial | walk
    · exact configuration_classify_trivial domain startEdge vertex vertexMem startBoundary trivial
    · exact configuration_classify_walk domain startEdge vertex vertexMem startBoundary walk

end Submission.LocalBijection
