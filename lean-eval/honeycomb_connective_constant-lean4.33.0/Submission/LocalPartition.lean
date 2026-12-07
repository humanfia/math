import Submission.LocalCancellation

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.LocalPartition

open Submission.Helpers Submission.MidEdge Submission.Phase Submission.Geometry
  Submission.WalkOperations
  Submission.Observable Submission.LocalCancellation


def WalkAvoidsVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (vertex : HoneycombVertex) : Prop :=
  ∀ index : Fin (n + 1),
    vertexAtFrom (walk.startVertex startEdge) walk.directions index ≠ vertex


theorem endVertex_eq_vertexAtFrom_last {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    walk.endVertex startEdge =
      vertexAtFrom (walk.startVertex startEdge) walk.directions (Fin.last n) := by
  unfold MidEdgeWalkData.endVertex vertexAtFrom
  rw [List.take_of_length_le]
  simp


theorem endVertex_ne_of_walkAvoidsVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (vertex : HoneycombVertex)
    (walkAvoids : WalkAvoidsVertex startEdge walk vertex) :
    walk.endVertex startEdge ≠ vertex := by
  rw [endVertex_eq_vertexAtFrom_last]
  exact walkAvoids (Fin.last n)


theorem incidentEdge_step (vertex : HoneycombVertex) (direction : Fin 3) :
    incidentEdge (step vertex direction) direction = incidentEdge vertex direction := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [incidentEdge, step]


def oneEdgeWalk (startAtTrueEndpoint : Bool) (target : Fin 3) : MidEdgeWalkData 0 where
  startAtTrueEndpoint := startAtTrueEndpoint
  directions := Fin.elim0
  endDirection := target


@[simp]
theorem oneEdgeWalk_startVertex (startEdge : HoneycombEdge)
    (startAtTrueEndpoint : Bool) (target : Fin 3) :
    (oneEdgeWalk startAtTrueEndpoint target).startVertex startEdge =
      startEdge.endpoint startAtTrueEndpoint := by
  change startEdge.endpoint startAtTrueEndpoint = startEdge.endpoint startAtTrueEndpoint
  rfl


@[simp]
theorem oneEdgeWalk_endVertex (startEdge : HoneycombEdge)
    (startAtTrueEndpoint : Bool) (target : Fin 3) :
    (oneEdgeWalk startAtTrueEndpoint target).endVertex startEdge =
      startEdge.endpoint startAtTrueEndpoint := by
  change endpointFrom (startEdge.endpoint startAtTrueEndpoint) [] = _
  rfl


@[simp]
theorem oneEdgeWalk_endEdge (startEdge : HoneycombEdge)
    (startAtTrueEndpoint : Bool) (target : Fin 3) :
    (oneEdgeWalk startAtTrueEndpoint target).endEdge startEdge =
      incidentEdge (startEdge.endpoint startAtTrueEndpoint) target := by
  change incidentEdge ((oneEdgeWalk startAtTrueEndpoint target).endVertex startEdge) target = _
  rw [oneEdgeWalk_endVertex]


@[simp]
theorem oneEdgeWalk_winding (startEdge : HoneycombEdge)
    (startAtTrueEndpoint : Bool) (target : Fin 3) :
    midEdgeWinding startEdge (oneEdgeWalk startAtTrueEndpoint target) =
      turnAngle startEdge.direction target := by
  simp [midEdgeWinding, oneEdgeWalk, directionWinding]


theorem oneEdgeWalk_valid (startEdge : HoneycombEdge)
    (startAtTrueEndpoint : Bool) (target : Fin 3)
    (target_ne : target ≠ startEdge.direction) :
    IsValidMidEdgeWalk startEdge (oneEdgeWalk startAtTrueEndpoint target) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [IsSelfAvoiding, visitedVertices, vertexAt, oneEdgeWalk]
  · intro index
    exact Fin.elim0 index
  · intro index
    exact Fin.elim0 index
  · intro edgesEqual
    apply target_ne
    apply incidentEdge_injective (startEdge.endpoint startAtTrueEndpoint)
    calc
      incidentEdge (startEdge.endpoint startAtTrueEndpoint) target = startEdge := by
        simpa only [oneEdgeWalk_endEdge] using edgesEqual
      _ = incidentEdge (startEdge.endpoint startAtTrueEndpoint) startEdge.direction :=
        (incidentEdge_endpoint startEdge startAtTrueEndpoint).symm


theorem oneEdgeWalk_mem_domainMidEdgeWalksTo (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (startAtTrueEndpoint : Bool) (target : Fin 3)
    (startVertexMem : startEdge.endpoint startAtTrueEndpoint ∈ domain.vertices)
    (target_ne : target ≠ startEdge.direction) :
    oneEdgeWalk startAtTrueEndpoint target ∈ domainMidEdgeWalksTo domain startEdge
      (incidentEdge (startEdge.endpoint startAtTrueEndpoint) target) 0 := by
  rw [mem_domainMidEdgeWalksTo_iff]
  refine ⟨oneEdgeWalk_valid startEdge startAtTrueEndpoint target target_ne, ?_, ?_⟩
  · intro index
    fin_cases index
    simpa [WalkContainedIn, vertexAtFrom, endpointFrom, oneEdgeWalk,
      MidEdgeWalkData.startVertex] using startVertexMem
  · exact oneEdgeWalk_endEdge startEdge startAtTrueEndpoint target


theorem oneEdgeWalk_weight (startEdge : HoneycombEdge)
    (startAtTrueEndpoint : Bool) (target : Fin 3) :
    walkWeight startEdge (oneEdgeWalk startAtTrueEndpoint target) =
      criticalFugacity * cis (-(5 / 8 : ℝ) * turnAngle startEdge.direction target) := by
  unfold walkWeight
  rw [oneEdgeWalk_winding]
  norm_num


theorem start_triplet_cancellation (startEdge : HoneycombEdge)
    (startAtTrueEndpoint : Bool) :
    ∑ target : Fin 3,
      localDisplacement (startEdge.endpoint startAtTrueEndpoint) target *
        (if target = startEdge.direction then 1
          else walkWeight startEdge (oneEdgeWalk startAtTrueEndpoint target)) = 0 := by
  rw [show (∑ target : Fin 3,
      localDisplacement (startEdge.endpoint startAtTrueEndpoint) target *
        (if target = startEdge.direction then 1
          else walkWeight startEdge (oneEdgeWalk startAtTrueEndpoint target))) =
      ∑ target : Fin 3,
        localDisplacement (startEdge.endpoint startAtTrueEndpoint) target *
          tripletMultiplier startEdge.direction target by
    apply Finset.sum_congr rfl
    intro target _
    unfold tripletMultiplier
    by_cases target_eq : target = startEdge.direction
    · simp [target_eq]
    · rw [if_neg target_eq]
      rw [if_neg (fun values_eq ↦ target_eq (Fin.ext values_eq))]
      rw [oneEdgeWalk_weight]]
  exact local_triplet_cancellation
    (startEdge.endpoint startAtTrueEndpoint) startEdge.direction


theorem extendWalk_mem_domainMidEdgeWalksTo_of_avoids {n : ℕ}
    (domain : FiniteDomain) (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (walk : MidEdgeWalkData n)
    (incoming target : Fin 3)
    (walkMem : walk ∈
      domainMidEdgeWalksTo domain startEdge (incidentEdge vertex incoming) n)
    (walkAvoids : WalkAvoidsVertex startEdge walk vertex)
    (target_ne : target ≠ incoming)
    (targetEdge_ne_start : incidentEdge vertex target ≠ startEdge) :
    extendWalk walk target ∈
      domainMidEdgeWalksTo domain startEdge (incidentEdge vertex target) (n + 1) := by
  rw [mem_domainMidEdgeWalksTo_iff] at walkMem ⊢
  rcases walkMem with ⟨walkValid, walkContained, endEdge_eq⟩
  have endDirection_eq : walk.endDirection = incoming :=
    endDirection_eq_of_endEdge_eq_incident startEdge walk vertex incoming endEdge_eq
  have endVertex_ne : walk.endVertex startEdge ≠ vertex :=
    endVertex_ne_of_walkAvoidsVertex startEdge walk vertex walkAvoids
  have step_endVertex : step (walk.endVertex startEdge) walk.endDirection = vertex :=
    step_endVertex_eq_of_endEdge_eq_incident_of_ne
      startEdge walk vertex incoming endEdge_eq endVertex_ne
  have freshEndpoint : ∀ index : Fin (n + 1),
      vertexAtFrom (walk.startVertex startEdge) walk.directions index ≠
        step (walk.endVertex startEdge) walk.endDirection := by
    intro index
    rw [step_endVertex]
    exact walkAvoids index
  have newEndEdge_ne : (extendWalk walk target).endEdge startEdge ≠ startEdge := by
    rw [extendWalk_endEdge, step_endVertex]
    exact targetEdge_ne_start
  refine ⟨valid_extendWalk startEdge walk target walkValid freshEndpoint
      (endDirection_eq ▸ target_ne) newEndEdge_ne, ?_, ?_⟩
  · rw [walkContained_extendWalk_iff]
    exact ⟨walkContained, step_endVertex ▸ vertexMem⟩
  · rw [extendWalk_endEdge, step_endVertex]


theorem truncateWalk_avoids_endVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData (n + 1)) (walkValid : IsValidMidEdgeWalk startEdge walk) :
    WalkAvoidsVertex startEdge (truncateWalk walk) (walk.endVertex startEdge) := by
  intro index verticesEqual
  have walk_eq : extendWalk (truncateWalk walk) walk.endDirection = walk :=
    extendWalk_truncateWalk walk
  have startVertex_eq :
      (extendWalk (truncateWalk walk) walk.endDirection).startVertex startEdge =
        walk.startVertex startEdge :=
    congrArg (fun candidate ↦ candidate.startVertex startEdge) walk_eq
  have directions_eq :
      (extendWalk (truncateWalk walk) walk.endDirection).directions = walk.directions :=
    congrArg MidEdgeWalkData.directions walk_eq
  have oldVertexEqual :
      vertexAtFrom (walk.startVertex startEdge) walk.directions index.castSucc =
        walk.endVertex startEdge := by
    calc
      _ = vertexAtFrom
          ((extendWalk (truncateWalk walk) walk.endDirection).startVertex startEdge)
          (extendWalk (truncateWalk walk) walk.endDirection).directions
          index.castSucc := by rw [startVertex_eq, directions_eq]
      _ = vertexAtFrom ((truncateWalk walk).startVertex startEdge)
          (truncateWalk walk).directions index := by
        rw [startVertex_eq]
        change vertexAtFrom (walk.startVertex startEdge)
          (appendDirection (truncateWalk walk).directions
            (truncateWalk walk).endDirection) index.castSucc = _
        rw [vertexAtFrom_appendDirection_castSucc]
        simp
      _ = _ := verticesEqual
  have lastVertexEqual :
      vertexAtFrom (walk.startVertex startEdge) walk.directions (Fin.last (n + 1)) =
        walk.endVertex startEdge := by
    rw [endVertex_eq_vertexAtFrom_last]
  have vertexInjective : Function.Injective
      (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
    (injective_vertexAtFrom_iff (walk.startVertex startEdge) walk.directions).mpr
      ((isSelfAvoiding_iff_injective walk.directions).mp walkValid.1)
  have impossible := vertexInjective (oldVertexEqual.trans lastVertexEqual.symm)
  exact Fin.castSucc_ne_last index impossible


theorem truncateWalk_mem_domainMidEdgeWalksTo_at_endVertex {n : ℕ}
    (domain : FiniteDomain) (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (walk : MidEdgeWalkData (n + 1)) (target : Fin 3)
    (walkMem : walk ∈
      domainMidEdgeWalksTo domain startEdge (incidentEdge vertex target) (n + 1))
    (endVertex_eq : walk.endVertex startEdge = vertex)
    (truncatedEdge_ne_start :
      incidentEdge vertex (truncateWalk walk).endDirection ≠ startEdge) :
    truncateWalk walk ∈ domainMidEdgeWalksTo domain startEdge
      (incidentEdge vertex (truncateWalk walk).endDirection) n := by
  rw [mem_domainMidEdgeWalksTo_iff] at walkMem ⊢
  rcases walkMem with ⟨walkValid, walkContained, endEdge_eq⟩
  have truncatedEndEdge_ne : (truncateWalk walk).endEdge startEdge ≠ startEdge := by
    rw [MidEdgeWalkData.endEdge]
    rw [← incidentEdge_step ((truncateWalk walk).endVertex startEdge)
      (truncateWalk walk).endDirection]
    rw [truncateWalk_endVertex_step, endVertex_eq]
    exact truncatedEdge_ne_start
  refine ⟨valid_truncateWalk startEdge walk walkValid truncatedEndEdge_ne, ?_, ?_⟩
  · have extendedContained :
        WalkContainedIn domain startEdge
          (extendWalk (truncateWalk walk) walk.endDirection) := by
      simpa only [extendWalk_truncateWalk] using walkContained
    exact (walkContained_extendWalk_iff domain startEdge
      (truncateWalk walk) walk.endDirection).mp extendedContained |>.1
  · rw [MidEdgeWalkData.endEdge]
    rw [← incidentEdge_step ((truncateWalk walk).endVertex startEdge)
      (truncateWalk walk).endDirection]
    rw [truncateWalk_endVertex_step, endVertex_eq]

end Submission.LocalPartition
