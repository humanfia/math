import Submission.Reflection
import Submission.LocalPartition

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.BoundaryWinding

open Submission.Helpers Submission.MidEdge Submission.Geometry Submission.Observable
  Submission.WalkOperations Submission.LocalPartition Submission.Strip


def directionTurnCount : List (Fin 3) → ℤ
  | [] => 0
  | [_] => 0
  | incoming :: outgoing :: rest =>
      turnSign incoming outgoing + directionTurnCount (outgoing :: rest)


def travelDirectionCode (side : Bool) (direction : Fin 3) : ℤ :=
  if side then
    match direction.1 with
    | 0 => 3
    | 1 => -1
    | _ => 1
  else
    match direction.1 with
    | 0 => 0
    | 1 => 2
    | _ => -2


def sideAfterDirections : Bool → List (Fin 3) → Bool
  | side, [] => side
  | side, _ :: rest => sideAfterDirections (!side) rest


@[simp]
theorem directionWinding_eq_turnCount_mul (directions : List (Fin 3)) :
    directionWinding directions = directionTurnCount directions * (Real.pi / 3) := by
  induction directions with
  | nil => simp [directionWinding, directionTurnCount]
  | cons incoming rest ih =>
      cases rest with
      | nil => simp [directionWinding, directionTurnCount]
      | cons outgoing rest =>
          simp only [directionWinding_cons_cons, directionTurnCount]
          rw [ih]
          simp [turnAngle]
          ring


theorem turnSign_orientation_lift (side : Bool) {incoming outgoing : Fin 3}
    (directions_ne : incoming ≠ outgoing) :
    ∃ turns : ℤ,
      turnSign incoming outgoing =
        travelDirectionCode side outgoing - travelDirectionCode (!side) incoming + 6 * turns := by
  fin_cases incoming <;> fin_cases outgoing <;> cases side <;>
    simp_all [turnSign, travelDirectionCode]
  case «0».«2».false => exact ⟨1, by norm_num⟩
  case «2».«0».true => exact ⟨-1, by norm_num⟩


theorem turnCount_orientation_lift (side : Bool) (incoming endDirection : Fin 3)
    (directions : List (Fin 3))
    (noBacktracking : List.IsChain (· ≠ ·) (incoming :: directions ++ [endDirection])) :
    ∃ turns : ℤ,
      directionTurnCount (incoming :: directions ++ [endDirection]) =
        travelDirectionCode (sideAfterDirections side directions) endDirection -
          travelDirectionCode (!side) incoming + 6 * turns := by
  induction directions generalizing side incoming with
  | nil =>
      have directions_ne : incoming ≠ endDirection := by
        simpa only [List.nil_append, List.cons_append, List.isChain_cons_cons,
          List.IsChain.singleton, and_true] using noBacktracking
      simpa [directionTurnCount, sideAfterDirections] using
        turnSign_orientation_lift side directions_ne
  | cons direction directions ih =>
      have chainParts : incoming ≠ direction ∧
          List.IsChain (· ≠ ·) (direction :: directions ++ [endDirection]) := by
        simpa only [List.cons_append, List.isChain_cons_cons] using noBacktracking
      obtain ⟨firstTurns, firstTurn⟩ :=
        turnSign_orientation_lift side chainParts.1
      obtain ⟨remainingTurns, remainingTurn⟩ :=
        ih (!side) direction chainParts.2
      refine ⟨firstTurns + remainingTurns, ?_⟩
      simp only [List.cons_append, directionTurnCount, sideAfterDirections]
      simp only [List.cons_append] at remainingTurn
      rw [firstTurn, remainingTurn]
      cases side <;>
        simp only [Bool.not_false, Bool.not_true] <;> ring


theorem fullDirectionList_noBacktracking {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk) :
    List.IsChain (· ≠ ·)
      (startEdge.direction :: List.ofFn walk.directions ++ [walk.endDirection]) := by
  rcases walkValid with ⟨selfAvoiding, first_ne, last_ne, endEdge_ne⟩
  cases n with
  | zero =>
      have directions_ne : startEdge.direction ≠ walk.endDirection := by
        intro directionsEqual
        apply endEdge_ne
        unfold MidEdgeWalkData.endEdge MidEdgeWalkData.endVertex
        simp only [List.ofFn_zero, endpointFrom_nil]
        rw [← directionsEqual]
        exact incidentEdge_endpoint startEdge walk.startAtTrueEndpoint
      simpa only [List.ofFn_zero, List.nil_append, List.cons_append, List.isChain_cons_cons,
        List.IsChain.singleton, and_true] using directions_ne
  | succ k =>
      have internalChain : List.IsChain (· ≠ ·) (List.ofFn walk.directions) := by
        rw [List.isChain_iff_getElem]
        intro index index_lt
        simp only [List.length_ofFn] at index_lt
        simp only [List.getElem_ofFn]
        convert consecutiveDirections_ne (walk.startVertex startEdge) walk.directions
            selfAvoiding ⟨index, by omega⟩ using 1 <;>
          apply Fin.ext <;> simp
      have internalWithEnd :
          List.IsChain (· ≠ ·) (List.ofFn walk.directions ++ [walk.endDirection]) := by
        apply internalChain.append (List.IsChain.singleton walk.endDirection)
        intro lastDirection lastDirectionMem endDirection endDirectionMem
        simp only [List.head?_singleton, Option.mem_some_iff] at endDirectionMem
        subst endDirection
        rw [List.getLast?_eq_some_getLast (by simp)] at lastDirectionMem
        simp only [Option.mem_some_iff] at lastDirectionMem
        rw [List.getLast_ofFn] at lastDirectionMem
        subst lastDirection
        change walk.directions (Fin.last k) ≠ walk.endDirection
        exact (last_ne (Fin.last k) (by simp)).symm
      apply internalWithEnd.cons
      intro firstDirection firstDirectionMem
      rw [List.ofFn_succ] at firstDirectionMem
      simp only [List.cons_append, List.head?_cons, Option.mem_some_iff] at firstDirectionMem
      subst firstDirection
      exact (first_ne 0 rfl).symm


theorem midEdgeWinding_orientation_lift {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk) :
    ∃ turns : ℤ,
      midEdgeWinding startEdge walk =
        (travelDirectionCode
            (sideAfterDirections (walk.startVertex startEdge).side
              (List.ofFn walk.directions)) walk.endDirection -
          travelDirectionCode (!(walk.startVertex startEdge).side) startEdge.direction +
          6 * turns) * (Real.pi / 3) := by
  obtain ⟨turns, turnCountEq⟩ := turnCount_orientation_lift
    (walk.startVertex startEdge).side startEdge.direction walk.endDirection
    (List.ofFn walk.directions) (fullDirectionList_noBacktracking walkValid)
  refine ⟨turns, ?_⟩
  unfold midEdgeWinding
  rw [directionWinding_eq_turnCount_mul, turnCountEq]
  push_cast
  ring


@[simp]
theorem endpointFrom_side (start : HoneycombVertex) (directions : List (Fin 3)) :
    (endpointFrom start directions).side = sideAfterDirections start.side directions := by
  induction directions generalizing start with
  | nil => rfl
  | cons direction directions ih =>
      change (endpointFrom (step start direction) directions).side = _
      rw [ih]
      have step_side : (step start direction).side = !start.side := by
        rcases start with ⟨x, y, side⟩
        fin_cases direction <;> cases side <;> rfl
      rw [step_side]
      change sideAfterDirections (!start.side) directions =
        sideAfterDirections (!start.side) directions
      rfl


theorem walk_endVertex_side {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    (walk.endVertex startEdge).side =
      sideAfterDirections (walk.startVertex startEdge).side (List.ofFn walk.directions) := by
  exact endpointFrom_side _ _


@[simp]
theorem incidentEdge_endpoint_at_vertex_side (vertex : HoneycombVertex) (direction : Fin 3) :
    (incidentEdge vertex direction).endpoint vertex.side = vertex := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [HoneycombEdge.endpoint, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, incidentEdge, step]


theorem walk_endVertex_eq_endEdge_endpoint {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    walk.endVertex startEdge =
      (walk.endEdge startEdge).endpoint (walk.endVertex startEdge).side := by
  rw [MidEdgeWalkData.endEdge, incidentEdge_endpoint_at_vertex_side]


theorem walk_endVertex_mem_of_contained {n : ℕ} {domain : FiniteDomain}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn domain startEdge walk) :
    walk.endVertex startEdge ∈ domain.vertices := by
  rw [endVertex_eq_vertexAtFrom_last]
  exact walkContained (Fin.last n)


theorem walk_endVertex_side_eq_insideEndpoint {n : ℕ} {domain : FiniteDomain}
    {startEdge targetEdge : HoneycombEdge} {walk : MidEdgeWalkData n} {insideAtTrue : Bool}
    (walkContained : WalkContainedIn domain startEdge walk)
    (endEdge_eq : walk.endEdge startEdge = targetEdge)
    (targetBoundary : domain.IsBoundaryEdge targetEdge)
    (insideEndpoint_mem : targetEdge.endpoint insideAtTrue ∈ domain.vertices) :
    (walk.endVertex startEdge).side = insideAtTrue := by
  have endVertex_mem := walk_endVertex_mem_of_contained walkContained
  have endVertex_eq := walk_endVertex_eq_endEdge_endpoint startEdge walk
  rw [endEdge_eq] at endVertex_eq
  cases insideAtTrue <;> cases endSide : (walk.endVertex startEdge).side
  · rfl
  · exfalso
    have trueEndpoint_mem : targetEdge.trueEndpoint ∈ domain.vertices := by
      rw [endSide] at endVertex_eq
      change walk.endVertex startEdge = targetEdge.trueEndpoint at endVertex_eq
      rw [← endVertex_eq]
      exact endVertex_mem
    have falseEndpoint_mem : targetEdge.falseEndpoint ∈ domain.vertices := by
      simpa [HoneycombEdge.endpoint] using insideEndpoint_mem
    exact targetBoundary (propext
      ⟨fun _ ↦ trueEndpoint_mem, fun _ ↦ falseEndpoint_mem⟩)
  · exfalso
    have falseEndpoint_mem : targetEdge.falseEndpoint ∈ domain.vertices := by
      rw [endSide] at endVertex_eq
      change walk.endVertex startEdge = targetEdge.falseEndpoint at endVertex_eq
      rw [← endVertex_eq]
      exact endVertex_mem
    have trueEndpoint_mem : targetEdge.trueEndpoint ∈ domain.vertices := by
      simpa [HoneycombEdge.endpoint] using insideEndpoint_mem
    exact targetBoundary (propext
      ⟨fun _ ↦ trueEndpoint_mem, fun _ ↦ falseEndpoint_mem⟩)
  · rfl


theorem contained_distinguishedStart_walk_starts_true {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk) :
    walk.startAtTrueEndpoint = true := by
  cases startAtTrue : walk.startAtTrueEndpoint
  · have startMem := walkContained 0
    simp only [vertexAtFrom] at startMem
    change distinguishedStartEdge.endpoint walk.startAtTrueEndpoint ∈
      (finiteStrip width height).vertices at startMem
    rw [startAtTrue] at startMem
    change distinguishedStartEdge.falseEndpoint ∈ (finiteStrip width height).vertices at startMem
    exfalso
    exact (not_mem_finiteStrip_of_horizontal_lt (by
      norm_num [distinguishedStartEdge, originEdge, origin, HoneycombEdge.falseEndpoint,
        horizontalCoordinate, boolInt])) startMem
  · rfl


theorem contained_distinguishedStart_startVertex_side {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk) :
    (walk.startVertex distinguishedStartEdge).side = true := by
  have startsTrue := contained_distinguishedStart_walk_starts_true walkContained
  rw [MidEdgeWalkData.startVertex, startsTrue]
  rfl


theorem endVertex_side_of_leftBoundary {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    (walk.endVertex distinguishedStartEdge).side = true := by
  apply walk_endVertex_side_eq_insideEndpoint walkContained rfl endEdgeLeft.1
  simpa [HoneycombEdge.endpoint] using isLeftBoundaryEdge_trueEndpoint_mem endEdgeLeft


theorem endVertex_side_of_rightBoundary {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    (walk.endVertex distinguishedStartEdge).side = false := by
  apply walk_endVertex_side_eq_insideEndpoint walkContained rfl endEdgeRight.1
  simpa [HoneycombEdge.endpoint] using isRightBoundaryEdge_falseEndpoint_mem endEdgeRight


theorem endVertex_side_of_topBoundary {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    (walk.endVertex distinguishedStartEdge).side = false := by
  apply walk_endVertex_side_eq_insideEndpoint walkContained rfl endEdgeTop.1
  simpa [HoneycombEdge.endpoint] using isTopBoundaryEdge_falseEndpoint_mem endEdgeTop


theorem endVertex_side_of_bottomBoundary {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    (walk.endVertex distinguishedStartEdge).side = false := by
  apply walk_endVertex_side_eq_insideEndpoint walkContained rfl endEdgeBottom.1
  simpa [HoneycombEdge.endpoint] using isBottomBoundaryEdge_falseEndpoint_mem endEdgeBottom


theorem leftBoundaryWinding_mod_two_pi {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    ∃ turns : ℤ,
      midEdgeWinding distinguishedStartEdge walk =
        (3 + 6 * turns) * (Real.pi / 3) := by
  obtain ⟨turns, windingLift⟩ := midEdgeWinding_orientation_lift walkValid
  have startSide := contained_distinguishedStart_startVertex_side walkContained
  have endSide := endVertex_side_of_leftBoundary walkContained endEdgeLeft
  have endDirection : walk.endDirection = 0 := by
    simpa [MidEdgeWalkData.endEdge] using isLeftBoundaryEdge_direction endEdgeLeft
  have sideAfter :
      sideAfterDirections (walk.startVertex distinguishedStartEdge).side
        (List.ofFn walk.directions) = true := by
    rw [← walk_endVertex_side distinguishedStartEdge walk, endSide]
  refine ⟨turns, ?_⟩
  rw [startSide] at sideAfter windingLift
  rw [sideAfter, endDirection] at windingLift
  simpa [distinguishedStartEdge, originEdge, travelDirectionCode] using windingLift


theorem rightBoundaryWinding_mod_two_pi {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    ∃ turns : ℤ,
      midEdgeWinding distinguishedStartEdge walk =
        (6 * turns) * (Real.pi / 3) := by
  obtain ⟨turns, windingLift⟩ := midEdgeWinding_orientation_lift walkValid
  have startSide := contained_distinguishedStart_startVertex_side walkContained
  have endSide := endVertex_side_of_rightBoundary walkContained endEdgeRight
  have endDirection : walk.endDirection = 0 := by
    simpa [MidEdgeWalkData.endEdge] using isRightBoundaryEdge_direction endEdgeRight
  have sideAfter :
      sideAfterDirections (walk.startVertex distinguishedStartEdge).side
        (List.ofFn walk.directions) = false := by
    rw [← walk_endVertex_side distinguishedStartEdge walk, endSide]
  refine ⟨turns, ?_⟩
  rw [startSide] at sideAfter windingLift
  rw [sideAfter, endDirection] at windingLift
  simpa [distinguishedStartEdge, originEdge, travelDirectionCode] using windingLift


theorem topBoundaryWinding_mod_two_pi {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    ∃ turns : ℤ,
      midEdgeWinding distinguishedStartEdge walk =
        (2 + 6 * turns) * (Real.pi / 3) := by
  obtain ⟨turns, windingLift⟩ := midEdgeWinding_orientation_lift walkValid
  have startSide := contained_distinguishedStart_startVertex_side walkContained
  have endSide := endVertex_side_of_topBoundary walkContained endEdgeTop
  have endDirection : walk.endDirection = 1 := by
    simpa [MidEdgeWalkData.endEdge] using isTopBoundaryEdge_direction endEdgeTop
  have sideAfter :
      sideAfterDirections (walk.startVertex distinguishedStartEdge).side
        (List.ofFn walk.directions) = false := by
    rw [← walk_endVertex_side distinguishedStartEdge walk, endSide]
  refine ⟨turns, ?_⟩
  rw [startSide] at sideAfter windingLift
  rw [sideAfter, endDirection] at windingLift
  simpa [distinguishedStartEdge, originEdge, travelDirectionCode] using windingLift


theorem bottomBoundaryWinding_mod_two_pi {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    ∃ turns : ℤ,
      midEdgeWinding distinguishedStartEdge walk =
        (-2 + 6 * turns) * (Real.pi / 3) := by
  obtain ⟨turns, windingLift⟩ := midEdgeWinding_orientation_lift walkValid
  have startSide := contained_distinguishedStart_startVertex_side walkContained
  have endSide := endVertex_side_of_bottomBoundary walkContained endEdgeBottom
  have endDirection : walk.endDirection = 2 := by
    simpa [MidEdgeWalkData.endEdge] using isBottomBoundaryEdge_direction endEdgeBottom
  have sideAfter :
      sideAfterDirections (walk.startVertex distinguishedStartEdge).side
        (List.ofFn walk.directions) = false := by
    rw [← walk_endVertex_side distinguishedStartEdge walk, endSide]
  refine ⟨turns, ?_⟩
  rw [startSide] at sideAfter windingLift
  rw [sideAfter, endDirection] at windingLift
  simpa [distinguishedStartEdge, originEdge, travelDirectionCode] using windingLift


def midEdgeTurnCount {n : ℕ} (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) : ℤ :=
  directionTurnCount
    (startEdge.direction :: List.ofFn walk.directions ++ [walk.endDirection])


theorem midEdgeWinding_eq_turnCount_mul {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    midEdgeWinding startEdge walk = midEdgeTurnCount startEdge walk * (Real.pi / 3) := by
  exact directionWinding_eq_turnCount_mul _


private theorem turnCount_eq_of_winding_lift {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} {residue turns : ℤ}
    (windingLift : midEdgeWinding startEdge walk =
      (residue + 6 * turns) * (Real.pi / 3)) :
    midEdgeTurnCount startEdge walk = residue + 6 * turns := by
  rw [midEdgeWinding_eq_turnCount_mul] at windingLift
  have castEq : (midEdgeTurnCount startEdge walk : ℝ) =
      (residue : ℝ) + 6 * (turns : ℝ) := by
    exact mul_right_cancel₀ (div_ne_zero Real.pi_ne_zero (by norm_num)) windingLift
  exact_mod_cast castEq


theorem leftBoundaryWinding_exact_of_turnCount_bounds {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge))
    (turnLower : -3 ≤ midEdgeTurnCount distinguishedStartEdge walk)
    (turnUpper : midEdgeTurnCount distinguishedStartEdge walk ≤ 3) :
    midEdgeWinding distinguishedStartEdge walk = Real.pi ∨
      midEdgeWinding distinguishedStartEdge walk = -Real.pi := by
  obtain ⟨turns, windingLift⟩ :=
    leftBoundaryWinding_mod_two_pi walkValid walkContained endEdgeLeft
  have turnCountEq : midEdgeTurnCount distinguishedStartEdge walk = 3 + 6 * turns :=
    turnCount_eq_of_winding_lift windingLift
  have turnsCases : turns = 0 ∨ turns = -1 := by omega
  rcases turnsCases with rfl | rfl
  · left
    rw [midEdgeWinding_eq_turnCount_mul, turnCountEq]
    push_cast
    ring
  · right
    rw [midEdgeWinding_eq_turnCount_mul, turnCountEq]
    push_cast
    ring


theorem rightBoundaryWinding_exact_of_turnCount_bounds {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge))
    (turnLower : -3 ≤ midEdgeTurnCount distinguishedStartEdge walk)
    (turnUpper : midEdgeTurnCount distinguishedStartEdge walk ≤ 3) :
    midEdgeWinding distinguishedStartEdge walk = 0 := by
  obtain ⟨turns, windingLift⟩ :=
    rightBoundaryWinding_mod_two_pi walkValid walkContained endEdgeRight
  have turnCountEq : midEdgeTurnCount distinguishedStartEdge walk = 0 + 6 * turns :=
    turnCount_eq_of_winding_lift (residue := 0) (turns := turns) (by simpa using windingLift)
  have turnsZero : turns = 0 := by omega
  subst turns
  have turnCountZero : midEdgeTurnCount distinguishedStartEdge walk = 0 := by omega
  rw [midEdgeWinding_eq_turnCount_mul, turnCountZero]
  norm_num


theorem topBoundaryWinding_exact_of_turnCount_bounds {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge))
    (turnLower : -3 ≤ midEdgeTurnCount distinguishedStartEdge walk)
    (turnUpper : midEdgeTurnCount distinguishedStartEdge walk ≤ 3) :
    midEdgeWinding distinguishedStartEdge walk = 2 * Real.pi / 3 := by
  obtain ⟨turns, windingLift⟩ :=
    topBoundaryWinding_mod_two_pi walkValid walkContained endEdgeTop
  have turnCountEq : midEdgeTurnCount distinguishedStartEdge walk = 2 + 6 * turns :=
    turnCount_eq_of_winding_lift windingLift
  have turnsZero : turns = 0 := by omega
  subst turns
  have turnCountTwo : midEdgeTurnCount distinguishedStartEdge walk = 2 := by omega
  rw [midEdgeWinding_eq_turnCount_mul, turnCountTwo]
  push_cast
  ring


theorem bottomBoundaryWinding_exact_of_turnCount_bounds {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge))
    (turnLower : -3 ≤ midEdgeTurnCount distinguishedStartEdge walk)
    (turnUpper : midEdgeTurnCount distinguishedStartEdge walk ≤ 3) :
    midEdgeWinding distinguishedStartEdge walk = -(2 * Real.pi / 3) := by
  obtain ⟨turns, windingLift⟩ :=
    bottomBoundaryWinding_mod_two_pi walkValid walkContained endEdgeBottom
  have turnCountEq : midEdgeTurnCount distinguishedStartEdge walk = -2 + 6 * turns :=
    turnCount_eq_of_winding_lift (residue := -2) (turns := turns) (by simpa using windingLift)
  have turnsZero : turns = 0 := by omega
  subst turns
  have turnCountNegTwo : midEdgeTurnCount distinguishedStartEdge walk = -2 := by omega
  rw [midEdgeWinding_eq_turnCount_mul, turnCountNegTwo]
  push_cast
  ring

end Submission.BoundaryWinding
