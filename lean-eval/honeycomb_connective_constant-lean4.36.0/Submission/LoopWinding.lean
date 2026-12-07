import Submission.LoopReversal
import Submission.LocalCancellation

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.LoopWinding

open Submission.MidEdge Submission.Geometry Submission.LoopReversal
  Submission.LocalCancellation Submission.Helpers Submission.WalkOperations
  Submission.LocalPartition

noncomputable def reversalPrefix {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) : List (Fin 3) :=
  startEdge.direction :: (List.ofFn walk.directions).take pivot.1

noncomputable def reversalCore {n : ℕ} (walk : MidEdgeWalkData n)
    (pivot : Fin n) : List (Fin 3) :=
  walk.directions pivot ::
    ((List.ofFn walk.directions).drop (pivot.1 + 1) ++ [walk.endDirection])

noncomputable def reversalIncoming {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) : Fin 3 :=
  (reversalPrefix startEdge walk pivot).getLastD startEdge.direction

lemma reversalIncoming_eq_start_of_pivot_zero {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) (pivot_zero : pivot.1 = 0) :
    reversalIncoming startEdge walk pivot = startEdge.direction := by
  simp [reversalIncoming, reversalPrefix, pivot_zero]

lemma reversalIncoming_eq_previous_of_pivot_pos {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) (pivot_pos : 0 < pivot.1) :
    reversalIncoming startEdge walk pivot =
      walk.directions ⟨pivot.1 - 1, by omega⟩ := by
  simp only [reversalIncoming, reversalPrefix, List.getLastD_eq_getLast?,
    List.getLast?_cons, Option.getD_some]
  rw [List.getLast?_take, if_neg (by omega)]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

lemma directionWinding_append_eq_add_overlap
    (first : Fin 3) (leftRest : List (Fin 3))
    (rightFirst : Fin 3) (rightRest : List (Fin 3)) :
    directionWinding ((first :: leftRest) ++ (rightFirst :: rightRest)) =
      directionWinding (first :: leftRest) +
        directionWinding (leftRest.getLastD first :: rightFirst :: rightRest) := by
  rw [directionWinding_append]
  simp only [directionWinding_cons_cons]
  ring

lemma reversalPrefix_append_core {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    reversalPrefix startEdge walk pivot ++ reversalCore walk pivot =
      startEdge.direction :: List.ofFn walk.directions ++ [walk.endDirection] := by
  let directions := List.ofFn walk.directions
  have pivot_lt : pivot.1 < directions.length := by simp [directions]
  have split : directions.take pivot.1 ++ [directions[pivot.1]] ++
      directions.drop (pivot.1 + 1) = directions := by
    calc
      directions.take pivot.1 ++ [directions[pivot.1]] ++ directions.drop (pivot.1 + 1) =
          directions.take pivot.1 ++ directions.drop pivot.1 := by
        rw [List.append_assoc]
        simp only [List.singleton_append]
        rw [List.cons_getElem_drop_succ (l := directions) (n := pivot.1) (h := pivot_lt)]
      _ = directions := List.take_append_drop pivot.1 directions
  change startEdge.direction :: directions.take pivot.1 ++
      walk.directions pivot :: (directions.drop (pivot.1 + 1) ++ [walk.endDirection]) = _
  have pivot_get : directions[pivot.1] = walk.directions pivot := by
    simp [directions]
  rw [← pivot_get]
  apply congrArg (List.cons startEdge.direction)
  calc
    directions.take pivot.1 ++
        directions[pivot.1] :: (directions.drop (pivot.1 + 1) ++ [walk.endDirection]) =
        (directions.take pivot.1 ++ [directions[pivot.1]] ++
          directions.drop (pivot.1 + 1)) ++ [walk.endDirection] := by
            simp only [List.cons_append, List.nil_append, List.append_assoc]
    _ = directions ++ [walk.endDirection] := by rw [split]

lemma reversalPrefix_append_reverseCore {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    reversalPrefix startEdge walk pivot ++ (reversalCore walk pivot).reverse =
      startEdge.direction :: List.ofFn (reverseFinalLoop walk pivot).directions ++
        [(reverseFinalLoop walk pivot).endDirection] := by
  rw [ofFn_reverseFinalLoop, reverseFinalLoop_endDirection]
  simp only [reversalPrefix, reversalCore, reverseLoopTail, List.reverse_cons,
    List.reverse_append, List.reverse_nil, List.append_assoc, List.cons_append,
    List.nil_append]

lemma midEdgeWinding_eq_prefix_add_originalTail {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n) :
    midEdgeWinding startEdge walk =
      directionWinding (reversalPrefix startEdge walk pivot) +
        directionWinding
          (reversalIncoming startEdge walk pivot :: reversalCore walk pivot) := by
  rw [midEdgeWinding]
  rw [← reversalPrefix_append_core startEdge walk pivot]
  simp only [reversalPrefix, reversalIncoming, reversalCore, List.getLastD_cons]
  exact directionWinding_append_eq_add_overlap _ _ _ _

lemma reverseFinalLoop_winding_eq_prefix_add_reversedTail {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n) :
    midEdgeWinding startEdge (reverseFinalLoop walk pivot) =
      directionWinding (reversalPrefix startEdge walk pivot) +
        directionWinding
          (reversalIncoming startEdge walk pivot :: (reversalCore walk pivot).reverse) := by
  rw [midEdgeWinding]
  rw [← reversalPrefix_append_reverseCore startEdge walk pivot]
  simp only [reversalPrefix, reversalIncoming, reversalCore, List.getLastD_cons,
    List.reverse_cons, List.reverse_append]
  exact directionWinding_append_eq_add_overlap _ _ _ _

lemma originalTail_winding_eq_turn_add_core {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n) :
    directionWinding (reversalIncoming startEdge walk pivot :: reversalCore walk pivot) =
      turnAngle (reversalIncoming startEdge walk pivot) (walk.directions pivot) +
        directionWinding (reversalCore walk pivot) := by
  rfl

lemma reversedTail_winding_eq_turn_sub_core {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n) :
    directionWinding
        (reversalIncoming startEdge walk pivot :: (reversalCore walk pivot).reverse) =
      turnAngle (reversalIncoming startEdge walk pivot) walk.endDirection -
        directionWinding (reversalCore walk pivot) := by
  have core_reverse : (reversalCore walk pivot).reverse =
      walk.endDirection ::
        ((List.ofFn walk.directions).drop (pivot.1 + 1)).reverse ++
          [walk.directions pivot] := by
    simp [reversalCore]
  have core_reverse_winding := directionWinding_reverse (reversalCore walk pivot)
  rw [core_reverse] at core_reverse_winding ⊢
  change turnAngle (reversalIncoming startEdge walk pivot) walk.endDirection +
      directionWinding
        (walk.endDirection ::
          ((List.ofFn walk.directions).drop (pivot.1 + 1)).reverse ++
            [walk.directions pivot]) = _
  rw [core_reverse_winding]
  ring

lemma turnAngle_next (direction : Fin 3) :
    turnAngle direction (nextDirection direction) = -(Real.pi / 3) := by
  fin_cases direction <;> norm_num [nextDirection, turnAngle, turnSign]

lemma turnAngle_previous (direction : Fin 3) :
    turnAngle direction (previousDirection direction) = Real.pi / 3 := by
  fin_cases direction <;> norm_num [previousDirection, turnAngle, turnSign]

lemma distinct_direction_cases (incoming first last : Fin 3)
    (incoming_ne_first : incoming ≠ first) (incoming_ne_last : incoming ≠ last)
    (first_ne_last : first ≠ last) :
    (first = nextDirection incoming ∧ last = previousDirection incoming) ∨
      (first = previousDirection incoming ∧ last = nextDirection incoming) := by
  fin_cases incoming <;> fin_cases first <;> fin_cases last <;>
    norm_num [nextDirection, previousDirection] at *

lemma reversalIncoming_ne_first {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    reversalIncoming startEdge walk pivot ≠ walk.directions pivot := by
  by_cases pivot_zero : pivot.1 = 0
  · rw [reversalIncoming_eq_start_of_pivot_zero startEdge walk pivot pivot_zero]
    exact (walkValid.2.1 pivot pivot_zero).symm
  · have pivot_pos : 0 < pivot.1 := by omega
    rw [reversalIncoming_eq_previous_of_pivot_pos startEdge walk pivot pivot_pos]
    intro previous_eq_first
    let previous : Fin n := ⟨pivot.1 - 1, by omega⟩
    have previous_succ : previous.succ = pivot.castSucc := by
      apply Fin.ext
      simp [previous]
      omega
    have next_eq_previous :
        vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.succ =
          vertexAtFrom (walk.startVertex startEdge) walk.directions previous.castSucc := by
      calc
        _ = step
            (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
            (walk.directions pivot) := vertexAtFrom_succ _ _ _
        _ = step
            (vertexAtFrom (walk.startVertex startEdge) walk.directions previous.succ)
            (walk.directions previous) := by
              rw [previous_succ]
              rw [show walk.directions previous = walk.directions pivot by
                simpa [previous] using previous_eq_first]
        _ = _ := by
          rw [vertexAtFrom_succ]
          exact step_same_direction _ _
    have vertex_injective : Function.Injective
        (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
      (injective_vertexAtFrom_iff _ _).mpr
        ((isSelfAvoiding_iff_injective _).mp walkValid.1)
    have impossible := congrArg Fin.val (vertex_injective next_eq_previous)
    simp [previous] at impossible
    omega

lemma reversalFirst_ne_last {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    walk.directions pivot ≠ walk.endDirection := by
  intro directions_eq
  have end_eq_next : walk.endVertex startEdge =
      vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.succ := by
    calc
      walk.endVertex startEdge =
          step (step (walk.endVertex startEdge) walk.endDirection) walk.endDirection :=
        (step_same_direction _ _).symm
      _ = step
          (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
          walk.endDirection := by rw [closing]
      _ = step
          (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
          (walk.directions pivot) := by rw [directions_eq]
      _ = vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.succ :=
        (vertexAtFrom_succ _ _ _).symm
  have vertex_injective : Function.Injective
      (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
    (injective_vertexAtFrom_iff _ _).mpr
      ((isSelfAvoiding_iff_injective _).mp walkValid.1)
  have last_eq := endVertex_eq_vertexAtFrom_last startEdge walk
  have indices_eq := vertex_injective (last_eq.symm.trans end_eq_next)
  have index_last : pivot.1 + 1 = n := by
    have values_eq := congrArg Fin.val indices_eq
    simpa using values_eq.symm
  exact walkValid.2.2.1 pivot index_last directions_eq.symm

lemma reversalIncoming_ne_last {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    reversalIncoming startEdge walk pivot ≠ walk.endDirection := by
  by_cases pivot_zero : pivot.1 = 0
  · rw [reversalIncoming_eq_start_of_pivot_zero startEdge walk pivot pivot_zero]
    intro directions_eq
    apply walkValid.2.2.2
    rw [original_endEdge_at_pivot startEdge walk pivot closing]
    have pivot_vertex :
        vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc =
          walk.startVertex startEdge := by
      unfold vertexAtFrom
      simp [pivot_zero]
    rw [pivot_vertex, ← directions_eq]
    exact incidentEdge_endpoint startEdge walk.startAtTrueEndpoint
  · have pivot_pos : 0 < pivot.1 := by omega
    rw [reversalIncoming_eq_previous_of_pivot_pos startEdge walk pivot pivot_pos]
    intro previous_eq_end
    let previous : Fin n := ⟨pivot.1 - 1, by omega⟩
    have previous_succ : previous.succ = pivot.castSucc := by
      apply Fin.ext
      simp [previous]
      omega
    have end_eq_previous : walk.endVertex startEdge =
        vertexAtFrom (walk.startVertex startEdge) walk.directions previous.castSucc := by
      calc
        walk.endVertex startEdge =
            step (step (walk.endVertex startEdge) walk.endDirection) walk.endDirection :=
          (step_same_direction _ _).symm
        _ = step
            (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
            walk.endDirection := by rw [closing]
        _ = step
            (vertexAtFrom (walk.startVertex startEdge) walk.directions previous.succ)
            (walk.directions previous) := by
              rw [previous_succ]
              rw [previous_eq_end]
        _ = vertexAtFrom (walk.startVertex startEdge) walk.directions previous.castSucc := by
          rw [vertexAtFrom_succ]
          exact step_same_direction _ _
    have vertex_injective : Function.Injective
        (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
      (injective_vertexAtFrom_iff _ _).mpr
        ((isSelfAvoiding_iff_injective _).mp walkValid.1)
    have last_eq := endVertex_eq_vertexAtFrom_last startEdge walk
    have indices_eq := vertex_injective (last_eq.symm.trans end_eq_previous)
    have values_eq := congrArg Fin.val indices_eq
    simp [previous] at values_eq
    omega

lemma reversalDirectionCases {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    (walk.directions pivot = nextDirection (reversalIncoming startEdge walk pivot) ∧
        walk.endDirection = previousDirection (reversalIncoming startEdge walk pivot)) ∨
      (walk.directions pivot = previousDirection (reversalIncoming startEdge walk pivot) ∧
        walk.endDirection = nextDirection (reversalIncoming startEdge walk pivot)) := by
  exact distinct_direction_cases _ _ _
    (reversalIncoming_ne_first startEdge walk pivot walkValid)
    (reversalIncoming_ne_last startEdge walk pivot closing walkValid)
    (reversalFirst_ne_last startEdge walk pivot closing walkValid)

lemma paired_winding_shifts_of_core_negative {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n)
    (first_eq : walk.directions pivot =
      previousDirection (reversalIncoming startEdge walk pivot))
    (last_eq : walk.endDirection =
      nextDirection (reversalIncoming startEdge walk pivot))
    (core_winding : directionWinding (reversalCore walk pivot) = -(5 * Real.pi / 3)) :
    midEdgeWinding startEdge walk =
        directionWinding (reversalPrefix startEdge walk pivot) - 4 * Real.pi / 3 ∧
      midEdgeWinding startEdge (reverseFinalLoop walk pivot) =
        directionWinding (reversalPrefix startEdge walk pivot) + 4 * Real.pi / 3 := by
  constructor
  · rw [midEdgeWinding_eq_prefix_add_originalTail]
    rw [originalTail_winding_eq_turn_add_core, first_eq, turnAngle_previous, core_winding]
    ring
  · rw [reverseFinalLoop_winding_eq_prefix_add_reversedTail]
    rw [reversedTail_winding_eq_turn_sub_core, last_eq, turnAngle_next, core_winding]
    ring

lemma paired_winding_shifts_of_core_positive {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n)
    (first_eq : walk.directions pivot =
      nextDirection (reversalIncoming startEdge walk pivot))
    (last_eq : walk.endDirection =
      previousDirection (reversalIncoming startEdge walk pivot))
    (core_winding : directionWinding (reversalCore walk pivot) = 5 * Real.pi / 3) :
    midEdgeWinding startEdge walk =
        directionWinding (reversalPrefix startEdge walk pivot) + 4 * Real.pi / 3 ∧
      midEdgeWinding startEdge (reverseFinalLoop walk pivot) =
        directionWinding (reversalPrefix startEdge walk pivot) - 4 * Real.pi / 3 := by
  constructor
  · rw [midEdgeWinding_eq_prefix_add_originalTail]
    rw [originalTail_winding_eq_turn_add_core, first_eq, turnAngle_next, core_winding]
    ring
  · rw [reverseFinalLoop_winding_eq_prefix_add_reversedTail]
    rw [reversedTail_winding_eq_turn_sub_core, last_eq, turnAngle_previous, core_winding]
    ring

end Submission.LoopWinding
