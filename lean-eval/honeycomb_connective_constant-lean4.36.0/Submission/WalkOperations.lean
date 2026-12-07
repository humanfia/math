import Submission.Geometry

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.WalkOperations

open Submission.Helpers Submission.MidEdge Submission.Geometry


def appendDirection {n : ℕ} (directions : Fin n → Fin 3) (direction : Fin 3) :
    Fin (n + 1) → Fin 3 :=
  Fin.append directions (fun _ : Fin 1 ↦ direction)


@[simp]
theorem ofFn_appendDirection {n : ℕ} (directions : Fin n → Fin 3) (direction : Fin 3) :
    List.ofFn (appendDirection directions direction) = List.ofFn directions ++ [direction] := by
  rw [appendDirection, List.ofFn_fin_append]
  simp


def extendWalk {n : ℕ} (walk : MidEdgeWalkData n) (newEndDirection : Fin 3) :
    MidEdgeWalkData (n + 1) where
  startAtTrueEndpoint := walk.startAtTrueEndpoint
  directions := appendDirection walk.directions walk.endDirection
  endDirection := newEndDirection


@[simp]
theorem extendWalk_startVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (newEndDirection : Fin 3) :
    (extendWalk walk newEndDirection).startVertex startEdge = walk.startVertex startEdge :=
  rfl


@[simp]
theorem extendWalk_endVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (newEndDirection : Fin 3) :
    (extendWalk walk newEndDirection).endVertex startEdge =
      step (walk.endVertex startEdge) walk.endDirection := by
  unfold MidEdgeWalkData.endVertex extendWalk
  rw [ofFn_appendDirection, endpointFrom_append]
  simp [MidEdgeWalkData.startVertex, endpointFrom]


@[simp]
theorem extendWalk_endEdge {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (newEndDirection : Fin 3) :
    (extendWalk walk newEndDirection).endEdge startEdge =
      incidentEdge (step (walk.endVertex startEdge) walk.endDirection) newEndDirection := by
  rw [MidEdgeWalkData.endEdge, extendWalk_endVertex]
  rfl


@[simp]
theorem extendWalk_winding {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (newEndDirection : Fin 3) :
    midEdgeWinding startEdge (extendWalk walk newEndDirection) =
      midEdgeWinding startEdge walk + turnAngle walk.endDirection newEndDirection := by
  unfold midEdgeWinding extendWalk
  rw [ofFn_appendDirection]
  change directionWinding
      (((startEdge.direction :: List.ofFn walk.directions) ++ [walk.endDirection]) ++
        [newEndDirection]) =
    directionWinding ((startEdge.direction :: List.ofFn walk.directions) ++
        [walk.endDirection]) + turnAngle walk.endDirection newEndDirection
  rw [directionWinding_append_singleton_of_ne_nil _ _ (by simp)]
  rw [List.getLastD_concat]


@[simp]
theorem extendWalk_injective {n : ℕ} (walk : MidEdgeWalkData n) :
    Function.Injective (extendWalk walk) := by
  intro left right equalWalks
  exact congrArg MidEdgeWalkData.endDirection equalWalks


def truncateWalk {n : ℕ} (walk : MidEdgeWalkData (n + 1)) : MidEdgeWalkData n where
  startAtTrueEndpoint := walk.startAtTrueEndpoint
  directions := Fin.init walk.directions
  endDirection := walk.directions (Fin.last n)


theorem appendDirection_eq_snoc {n : ℕ} (directions : Fin n → Fin 3) (direction : Fin 3) :
    appendDirection directions direction = Fin.snoc directions direction := by
  unfold appendDirection
  rw [Fin.append_right_eq_snoc]


@[simp]
theorem truncateWalk_extendWalk {n : ℕ} (walk : MidEdgeWalkData n)
    (newEndDirection : Fin 3) :
    truncateWalk (extendWalk walk newEndDirection) = walk := by
  rcases walk with ⟨startAtTrueEndpoint, directions, endDirection⟩
  simp only [truncateWalk, extendWalk, appendDirection_eq_snoc, Fin.init_snoc, Fin.snoc_last]


@[simp]
theorem extendWalk_truncateWalk {n : ℕ} (walk : MidEdgeWalkData (n + 1)) :
    extendWalk (truncateWalk walk) walk.endDirection = walk := by
  rcases walk with ⟨startAtTrueEndpoint, directions, endDirection⟩
  simp only [truncateWalk, extendWalk, appendDirection_eq_snoc, Fin.snoc_init_self]


theorem ofFn_init_append_last {n : ℕ} (directions : Fin (n + 1) → Fin 3) :
    List.ofFn (Fin.init directions) ++ [directions (Fin.last n)] = List.ofFn directions := by
  have appendOfFn := List.ofFn_fin_append (Fin.init directions)
    (fun _ : Fin 1 ↦ directions (Fin.last n))
  rw [Fin.append_right_eq_snoc, Fin.snoc_init_self] at appendOfFn
  simpa using appendOfFn.symm


@[simp]
theorem truncateWalk_startVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData (n + 1)) :
    (truncateWalk walk).startVertex startEdge = walk.startVertex startEdge :=
  rfl


theorem truncateWalk_endVertex_step {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData (n + 1)) :
    step ((truncateWalk walk).endVertex startEdge) (truncateWalk walk).endDirection =
      walk.endVertex startEdge := by
  unfold MidEdgeWalkData.endVertex truncateWalk
  rw [← ofFn_init_append_last]
  rw [endpointFrom_append]
  simp [MidEdgeWalkData.startVertex, endpointFrom]


theorem truncateWalk_winding_add_turn {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData (n + 1)) :
    midEdgeWinding startEdge walk =
      midEdgeWinding startEdge (truncateWalk walk) +
        turnAngle (truncateWalk walk).endDirection walk.endDirection := by
  rw [← extendWalk_winding startEdge (truncateWalk walk) walk.endDirection]
  rw [extendWalk_truncateWalk]


@[simp]
theorem vertexAtFrom_appendDirection_castSucc {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (direction : Fin 3) (index : Fin (n + 1)) :
    vertexAtFrom start (appendDirection directions direction) index.castSucc =
      vertexAtFrom start directions index := by
  unfold vertexAtFrom
  rw [ofFn_appendDirection]
  rw [List.take_append_of_le_length (by simp; omega)]
  rfl


@[simp]
theorem vertexAtFrom_appendDirection_last {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (direction : Fin 3) :
    vertexAtFrom start (appendDirection directions direction) (Fin.last (n + 1)) =
      step (endpointFrom start (List.ofFn directions)) direction := by
  change endpointFrom start
      ((List.ofFn (appendDirection directions direction)).take (n + 1)) = _
  rw [ofFn_appendDirection]
  rw [List.take_of_length_le (by simp)]
  rw [endpointFrom_append]
  simp [endpointFrom]


theorem injective_vertexAtFrom_appendDirection_iff {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (direction : Fin 3) :
    Function.Injective (vertexAtFrom start (appendDirection directions direction)) ↔
      Function.Injective (vertexAtFrom start directions) ∧
        ∀ index : Fin (n + 1),
          vertexAtFrom start directions index ≠
            step (endpointFrom start (List.ofFn directions)) direction := by
  constructor
  · intro appendedInjective
    constructor
    · intro left right verticesEqual
      apply Fin.castSucc_injective
      apply appendedInjective
      simpa using verticesEqual
    · intro index verticesEqual
      have indicesEqual := appendedInjective (show
        vertexAtFrom start (appendDirection directions direction) index.castSucc =
          vertexAtFrom start (appendDirection directions direction) (Fin.last (n + 1)) by
            simpa using verticesEqual)
      exact Fin.castSucc_ne_last index indicesEqual
  · rintro ⟨oldInjective, freshEndpoint⟩ left right verticesEqual
    rcases Fin.eq_castSucc_or_eq_last left with ⟨leftIndex, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last right with ⟨rightIndex, rfl⟩ | rfl
      · exact congrArg Fin.castSucc (oldInjective (by simpa using verticesEqual))
      · exact (freshEndpoint leftIndex (by simpa using verticesEqual)).elim
    · rcases Fin.eq_castSucc_or_eq_last right with ⟨rightIndex, rfl⟩ | rfl
      · exact (freshEndpoint rightIndex (by simpa using verticesEqual.symm)).elim
      · rfl


theorem isSelfAvoiding_appendDirection_iff {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (direction : Fin 3) :
    IsSelfAvoiding (appendDirection directions direction) ↔
      IsSelfAvoiding directions ∧
        ∀ index : Fin (n + 1),
          vertexAtFrom start directions index ≠
            step (endpointFrom start (List.ofFn directions)) direction := by
  rw [isSelfAvoiding_iff_injective, ← injective_vertexAtFrom_iff start,
    injective_vertexAtFrom_appendDirection_iff]
  constructor
  · rintro ⟨oldInjective, freshEndpoint⟩
    exact ⟨(isSelfAvoiding_iff_injective directions).mpr
      ((injective_vertexAtFrom_iff start directions).mp oldInjective), freshEndpoint⟩
  · rintro ⟨oldSelfAvoiding, freshEndpoint⟩
    exact ⟨(injective_vertexAtFrom_iff start directions).mpr
      ((isSelfAvoiding_iff_injective directions).mp oldSelfAvoiding), freshEndpoint⟩


theorem valid_zero_endDirection_ne_startDirection (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData 0) (walkValid : IsValidMidEdgeWalk startEdge walk) :
    walk.endDirection ≠ startEdge.direction := by
  intro directionsEqual
  apply walkValid.2.2.2
  unfold MidEdgeWalkData.endEdge MidEdgeWalkData.endVertex
  rw [directionsEqual]
  simp [MidEdgeWalkData.startVertex, endpointFrom]


theorem valid_extendWalk {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (newEndDirection : Fin 3)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (freshEndpoint : ∀ index : Fin (n + 1),
      vertexAtFrom (walk.startVertex startEdge) walk.directions index ≠
        step (walk.endVertex startEdge) walk.endDirection)
    (newDirection_ne : newEndDirection ≠ walk.endDirection)
    (newEndEdge_ne : (extendWalk walk newEndDirection).endEdge startEdge ≠ startEdge) :
    IsValidMidEdgeWalk startEdge (extendWalk walk newEndDirection) := by
  rcases walkValid with ⟨selfAvoiding, firstDirection_ne, lastDirection_ne, endEdge_ne⟩
  refine ⟨?_, ?_, ?_, newEndEdge_ne⟩
  · change IsSelfAvoiding (appendDirection walk.directions walk.endDirection)
    rw [isSelfAvoiding_appendDirection_iff (walk.startVertex startEdge)]
    exact ⟨selfAvoiding, by
      simpa [MidEdgeWalkData.endVertex] using freshEndpoint⟩
  · intro index index_zero
    by_cases n_zero : n = 0
    · subst n
      fin_cases index
      change walk.endDirection ≠ startEdge.direction
      exact valid_zero_endDirection_ne_startDirection startEdge walk
        ⟨selfAvoiding, firstDirection_ne, lastDirection_ne, endEdge_ne⟩
    · let oldIndex : Fin n := ⟨index.1, by omega⟩
      have index_eq : index = oldIndex.castSucc := Fin.ext rfl
      rw [index_eq]
      change appendDirection walk.directions walk.endDirection oldIndex.castSucc ≠ _
      rw [appendDirection_eq_snoc, Fin.snoc_castSucc]
      exact firstDirection_ne oldIndex index_zero
  · intro index index_last
    have index_eq : index = Fin.last n := Fin.ext (by simp; omega)
    subst index
    change newEndDirection ≠
      appendDirection walk.directions walk.endDirection (Fin.last n)
    rw [appendDirection_eq_snoc, Fin.snoc_last]
    exact newDirection_ne


theorem vertexAtFrom_succ {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (index : Fin n) :
    vertexAtFrom start directions index.succ =
      step (vertexAtFrom start directions index.castSucc) (directions index) := by
  unfold vertexAtFrom
  change endpointFrom start ((List.ofFn directions).take (index.1 + 1)) =
    step (endpointFrom start ((List.ofFn directions).take index.1)) (directions index)
  rw [List.take_succ_eq_append_getElem (by simp)]
  rw [endpointFrom_append]
  simp [endpointFrom]


theorem consecutiveDirections_ne {n : ℕ} (start : HoneycombVertex)
    (directions : Fin (n + 1) → Fin 3) (selfAvoiding : IsSelfAvoiding directions)
    (index : Fin n) :
    directions index.castSucc ≠ directions index.succ := by
  intro directionsEqual
  have middleIndices : index.castSucc.succ = index.succ.castSucc := Fin.ext rfl
  have firstStep :
      vertexAtFrom start directions index.succ.castSucc =
        step (vertexAtFrom start directions index.castSucc.castSucc)
          (directions index.castSucc) := by
    rw [← middleIndices]
    exact vertexAtFrom_succ start directions index.castSucc
  have secondStep :
      vertexAtFrom start directions index.succ.succ =
        step (vertexAtFrom start directions index.succ.castSucc)
          (directions index.succ) :=
    vertexAtFrom_succ start directions index.succ
  have repeatedVertex :
      vertexAtFrom start directions index.succ.succ =
        vertexAtFrom start directions index.castSucc.castSucc := by
    calc
      _ = step (vertexAtFrom start directions index.succ.castSucc)
          (directions index.succ) := secondStep
      _ = step (vertexAtFrom start directions index.succ.castSucc)
          (directions index.castSucc) := by rw [directionsEqual]
      _ = step (step (vertexAtFrom start directions index.castSucc.castSucc)
          (directions index.castSucc)) (directions index.castSucc) := by rw [firstStep]
      _ = _ := step_same_direction _ _
  have vertexInjective : Function.Injective (vertexAtFrom start directions) :=
    (injective_vertexAtFrom_iff start directions).mpr
      ((isSelfAvoiding_iff_injective directions).mp selfAvoiding)
  have impossibleIndices : index.1 + 2 = index.1 :=
    congrArg Fin.val (vertexInjective repeatedVertex)
  omega


theorem valid_truncateWalk {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData (n + 1))
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (truncatedEndEdge_ne : (truncateWalk walk).endEdge startEdge ≠ startEdge) :
    IsValidMidEdgeWalk startEdge (truncateWalk walk) := by
  rcases walkValid with ⟨selfAvoiding, firstDirection_ne, lastDirection_ne, endEdge_ne⟩
  refine ⟨?_, ?_, ?_, truncatedEndEdge_ne⟩
  · have extendedSelfAvoiding :
        IsSelfAvoiding (extendWalk (truncateWalk walk) walk.endDirection).directions := by
      simpa only [extendWalk_truncateWalk] using selfAvoiding
    change IsSelfAvoiding (appendDirection (truncateWalk walk).directions
      (truncateWalk walk).endDirection) at extendedSelfAvoiding
    exact ((isSelfAvoiding_appendDirection_iff
      ((truncateWalk walk).startVertex startEdge)
      (truncateWalk walk).directions (truncateWalk walk).endDirection).mp
        extendedSelfAvoiding).1
  · intro index index_zero
    change walk.directions index.castSucc ≠ startEdge.direction
    exact firstDirection_ne index.castSucc index_zero
  · intro index index_last
    change walk.directions (Fin.last n) ≠ walk.directions index.castSucc
    have noBacktrack := consecutiveDirections_ne
      (walk.startVertex startEdge) walk.directions selfAvoiding index
    have index_succ_eq : index.succ = Fin.last n := Fin.ext (by simp; omega)
    rw [index_succ_eq] at noBacktrack
    exact noBacktrack.symm


theorem eq_or_step_eq_of_incidentEdge_eq (left right : HoneycombVertex) (direction : Fin 3)
    (edgesEqual : incidentEdge left direction = incidentEdge right direction) :
    left = right ∨ step left direction = right := by
  rcases left with ⟨leftX, leftY, leftSide⟩
  rcases right with ⟨rightX, rightY, rightSide⟩
  fin_cases direction <;> cases leftSide <;> cases rightSide <;>
    simp [incidentEdge, step] at edgesEqual ⊢ <;>
    omega


theorem step_eq_of_incidentEdge_eq_of_ne (left right : HoneycombVertex) (direction : Fin 3)
    (edgesEqual : incidentEdge left direction = incidentEdge right direction)
    (vertices_ne : left ≠ right) :
    step left direction = right :=
  (eq_or_step_eq_of_incidentEdge_eq left right direction edgesEqual).resolve_left vertices_ne


theorem endDirection_eq_of_endEdge_eq_incident {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (vertex : HoneycombVertex) (direction : Fin 3)
    (endEdge_eq : walk.endEdge startEdge = incidentEdge vertex direction) :
    walk.endDirection = direction := by
  have directionsEqual := congrArg HoneycombEdge.direction endEdge_eq
  simpa [MidEdgeWalkData.endEdge] using directionsEqual


theorem step_endVertex_eq_of_endEdge_eq_incident_of_ne {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n)
    (vertex : HoneycombVertex) (direction : Fin 3)
    (endEdge_eq : walk.endEdge startEdge = incidentEdge vertex direction)
    (endVertex_ne : walk.endVertex startEdge ≠ vertex) :
    step (walk.endVertex startEdge) walk.endDirection = vertex := by
  have direction_eq := endDirection_eq_of_endEdge_eq_incident
    startEdge walk vertex direction endEdge_eq
  rw [direction_eq]
  apply step_eq_of_incidentEdge_eq_of_ne (walk.endVertex startEdge) vertex direction
  · simpa [MidEdgeWalkData.endEdge, direction_eq] using endEdge_eq
  · exact endVertex_ne

end Submission.WalkOperations
