import Submission.LocalPartition

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.LoopReversal

open Submission.Helpers Submission.MidEdge Submission.WalkOperations
  Submission.Observable Submission.LocalPartition


noncomputable def reverseLoopTail (directions : List (Fin 3)) (pivot : ℕ)
    (newFirst : Fin 3) :
    List (Fin 3) :=
  directions.take pivot ++ [newFirst] ++ (directions.drop (pivot + 1)).reverse


theorem length_reverseLoopTail {directions : List (Fin 3)} {pivot : ℕ}
    (pivot_lt : pivot < directions.length) (newFirst : Fin 3) :
    (reverseLoopTail directions pivot newFirst).length = directions.length := by
  simp [reverseLoopTail]
  omega


theorem take_reverseLoopTail {directions : List (Fin 3)} {pivot : ℕ}
    (pivot_le : pivot ≤ directions.length) (newFirst : Fin 3) :
    (reverseLoopTail directions pivot newFirst).take pivot = directions.take pivot := by
  unfold reverseLoopTail
  rw [List.take_append_of_le_length (show
    pivot ≤ (directions.take pivot ++ [newFirst]).length by simp; omega)]
  rw [List.take_append_of_le_length (show
    pivot ≤ (directions.take pivot).length by simp [pivot_le])]
  rw [List.take_take]
  simp


theorem drop_reverseLoopTail {directions : List (Fin 3)} {pivot : ℕ}
    (pivot_lt : pivot < directions.length) (newFirst : Fin 3) :
    (reverseLoopTail directions pivot newFirst).drop (pivot + 1) =
      (directions.drop (pivot + 1)).reverse := by
  unfold reverseLoopTail
  rw [List.drop_append_of_le_length (show pivot + 1 ≤ (directions.take pivot ++ [newFirst]).length by
    simp; omega)]
  simp


theorem getElem_reverseLoopTail_pivot {directions : List (Fin 3)} {pivot : ℕ}
    (pivot_lt : pivot < directions.length) (newFirst : Fin 3) :
    (reverseLoopTail directions pivot newFirst)[pivot]'(by
      rw [length_reverseLoopTail pivot_lt]
      exact pivot_lt) = newFirst := by
  unfold reverseLoopTail
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_right (by simp)]
  simp


theorem getElem_reverseLoopTail_after {directions : List (Fin 3)} {pivot index : ℕ}
    (pivot_lt : pivot < index) (index_lt : index < directions.length)
    (newFirst : Fin 3) :
    (reverseLoopTail directions pivot newFirst)[index]'(by
      rw [length_reverseLoopTail (pivot_lt.trans index_lt)]
      exact index_lt) =
      directions[directions.length + pivot - index]'(by omega) := by
  unfold reverseLoopTail
  rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_reverse]
  rw [List.getElem_drop]
  simp only [List.length_drop, List.length_append, List.length_take,
    List.length_singleton]
  congr 1
  omega


theorem reverseLoopTail_involutive {directions : List (Fin 3)} {pivot : ℕ}
    (pivot_lt : pivot < directions.length) (newFirst : Fin 3) :
    reverseLoopTail (reverseLoopTail directions pivot newFirst) pivot
      directions[pivot] = directions := by
  change (reverseLoopTail directions pivot newFirst).take pivot ++
      [directions[pivot]] ++
      ((reverseLoopTail directions pivot newFirst).drop (pivot + 1)).reverse = directions
  rw [take_reverseLoopTail pivot_lt.le]
  rw [drop_reverseLoopTail pivot_lt]
  simp only [List.reverse_reverse]
  calc
    directions.take pivot ++ [directions[pivot]] ++ directions.drop (pivot + 1) =
        directions.take pivot ++ directions.drop pivot := by
      rw [List.append_assoc]
      simp only [List.singleton_append]
      rw [List.cons_getElem_drop_succ (l := directions) (n := pivot) (h := pivot_lt)]
    _ = directions := List.take_append_drop pivot directions


theorem endpointFrom_append_reverse (start : HoneycombVertex) (directions : List (Fin 3)) :
    endpointFrom (endpointFrom start directions) directions.reverse = start := by
  induction directions generalizing start with
  | nil => rfl
  | cons direction rest inductionHypothesis =>
      rw [show endpointFrom start (direction :: rest) =
        endpointFrom (step start direction) rest by rfl]
      rw [List.reverse_cons]
      rw [endpointFrom_append]
      rw [inductionHypothesis]
      simp [endpointFrom, step_same_direction]

noncomputable def reverseLoopDirections {n : ℕ} (directions : Fin n → Fin 3)
    (pivot : Fin n) (newFirst : Fin 3) : Fin n → Fin 3 :=
  let reversed := reverseLoopTail (List.ofFn directions) pivot.1 newFirst
  have originalPivot : pivot.1 < (List.ofFn directions).length := by
    rw [List.length_ofFn]
    exact pivot.isLt
  have reversedLength : reversed.length = n := by
    calc
      reversed.length = (List.ofFn directions).length :=
        length_reverseLoopTail originalPivot newFirst
      _ = n := by simp
  fun index ↦ reversed.get (Fin.cast reversedLength.symm index)


theorem ofFn_reverseLoopDirections {n : ℕ} (directions : Fin n → Fin 3)
    (pivot : Fin n) (newFirst : Fin 3) :
    List.ofFn (reverseLoopDirections directions pivot newFirst) =
      reverseLoopTail (List.ofFn directions) pivot.1 newFirst := by
  have originalPivot : pivot.1 < (List.ofFn directions).length := by
    rw [List.length_ofFn]
    exact pivot.isLt
  apply List.ext_get
  · rw [List.length_ofFn, length_reverseLoopTail originalPivot, List.length_ofFn]
  · intro index leftBound rightBound
    rw [List.get_ofFn]
    rfl


noncomputable def reverseFinalLoop {n : ℕ} (walk : MidEdgeWalkData n) (pivot : Fin n) :
    MidEdgeWalkData n where
  startAtTrueEndpoint := walk.startAtTrueEndpoint
  directions := reverseLoopDirections walk.directions pivot walk.endDirection
  endDirection := walk.directions pivot


@[simp]
theorem reverseFinalLoop_startVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    (reverseFinalLoop walk pivot).startVertex startEdge = walk.startVertex startEdge := by
  rfl


@[simp]
theorem reverseFinalLoop_endDirection {n : ℕ} (walk : MidEdgeWalkData n)
    (pivot : Fin n) :
    (reverseFinalLoop walk pivot).endDirection = walk.directions pivot :=
  rfl


@[simp]
theorem ofFn_reverseFinalLoop {n : ℕ} (walk : MidEdgeWalkData n) (pivot : Fin n) :
    List.ofFn (reverseFinalLoop walk pivot).directions =
      reverseLoopTail (List.ofFn walk.directions) pivot.1 walk.endDirection := by
  exact ofFn_reverseLoopDirections walk.directions pivot walk.endDirection



theorem reverseLoopDirections_pivot {n : ℕ} (directions : Fin n → Fin 3)
    (pivot : Fin n) (newFirst : Fin 3) :
    reverseLoopDirections directions pivot newFirst pivot = newFirst := by
  unfold reverseLoopDirections
  rw [List.get_eq_getElem]
  exact getElem_reverseLoopTail_pivot (by rw [List.length_ofFn]; exact pivot.isLt) newFirst


theorem reverseLoopDirections_after {n : ℕ} (directions : Fin n → Fin 3)
    (pivot index : Fin n) (pivot_lt : pivot.1 < index.1) (newFirst : Fin 3) :
    reverseLoopDirections directions pivot newFirst index =
      directions ⟨n + pivot.1 - index.1, by omega⟩ := by
  have reversedLookup := getElem_reverseLoopTail_after
    (directions := List.ofFn directions) pivot_lt (by simp) newFirst
  rw [List.getElem_ofFn] at reversedLookup
  unfold reverseLoopDirections
  rw [List.get_eq_getElem]
  simpa using reversedLookup


theorem reverseLoopDirections_before {n : ℕ} (directions : Fin n → Fin 3)
    (pivot index : Fin n) (index_lt : index.1 < pivot.1) (newFirst : Fin 3) :
    reverseLoopDirections directions pivot newFirst index = directions index := by
  have listEq := ofFn_reverseLoopDirections directions pivot newFirst
  have takeEq := congrArg (List.take pivot.1) listEq
  rw [take_reverseLoopTail (by simp)] at takeEq
  have lookup := congrArg (fun values : List (Fin 3) => values[index.1]?) takeEq
  simpa [index_lt] using lookup


def reverseLoopVertexIndex {n : ℕ} (pivot : Fin n) (index : Fin (n + 1)) :
    Fin (n + 1) :=
  if index_le : index.1 ≤ pivot.1 then
    index
  else
    ⟨n + pivot.1 + 1 - index.1, by omega⟩


@[simp]
theorem reverseLoopVertexIndex_involutive {n : ℕ} (pivot : Fin n)
    (index : Fin (n + 1)) :
    reverseLoopVertexIndex pivot (reverseLoopVertexIndex pivot index) = index := by
  by_cases index_le : index.1 ≤ pivot.1
  · simp [reverseLoopVertexIndex, index_le]
  · have mapped_gt : pivot.1 < n + pivot.1 + 1 - index.1 := by omega
    simp only [reverseLoopVertexIndex, dif_neg index_le]
    simp only [dif_neg (not_le.mpr mapped_gt)]
    apply Fin.ext
    change n + pivot.1 + 1 - (n + pivot.1 + 1 - index.1) = index.1
    omega


theorem reverseLoopVertexIndex_injective {n : ℕ} (pivot : Fin n) :
    Function.Injective (reverseLoopVertexIndex pivot) :=
  Function.LeftInverse.injective (reverseLoopVertexIndex_involutive pivot)


@[simp]
theorem reverseFinalLoop_involutive {n : ℕ} (walk : MidEdgeWalkData n)
    (pivot : Fin n) :
    reverseFinalLoop (reverseFinalLoop walk pivot) pivot = walk := by
  rw [MidEdgeWalkData.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · apply List.ofFn_injective
    rw [ofFn_reverseFinalLoop, reverseFinalLoop_endDirection,
      ofFn_reverseFinalLoop]
    have pivot_lt : pivot.1 < (List.ofFn walk.directions).length := by
      rw [List.length_ofFn]
      exact pivot.isLt
    simpa using reverseLoopTail_involutive pivot_lt walk.endDirection
  · exact reverseLoopDirections_pivot walk.directions pivot walk.endDirection



theorem endpointFrom_reverseLoopTail (start : HoneycombVertex)
    (directions : List (Fin 3)) (pivot : ℕ) (newFirst : Fin 3)
    (pivot_lt : pivot < directions.length)
    (closing : step (endpointFrom start directions) newFirst =
      endpointFrom start (directions.take pivot)) :
    endpointFrom start (reverseLoopTail directions pivot newFirst) =
      endpointFrom start (directions.take (pivot + 1)) := by
  let initialSegment := directions.take pivot
  let finalSegment := directions.drop (pivot + 1)
  have decomposition : initialSegment ++ [directions[pivot]] ++ finalSegment = directions := by
    dsimp [initialSegment, finalSegment]
    rw [List.append_assoc]
    simp only [List.singleton_append]
    rw [List.cons_getElem_drop_succ (l := directions) (n := pivot) (h := pivot_lt)]
    exact List.take_append_drop pivot directions
  have oldEndpoint : endpointFrom start directions =
      endpointFrom (step (endpointFrom start initialSegment) directions[pivot]) finalSegment := by
    nth_rw 1 [← decomposition]
    rw [endpointFrom_append, endpointFrom_append]
    simp [endpointFrom]
  have reverseStart :
      step (endpointFrom start initialSegment) newFirst = endpointFrom start directions := by
    calc
      step (endpointFrom start initialSegment) newFirst =
          step (step (endpointFrom start directions) newFirst) newFirst := by
        rw [closing]
      _ = endpointFrom start directions := step_same_direction _ _
  rw [reverseLoopTail]
  rw [endpointFrom_append, endpointFrom_append]
  change endpointFrom (step (endpointFrom start initialSegment) newFirst)
    finalSegment.reverse = _
  rw [reverseStart]
  rw [oldEndpoint]
  rw [endpointFrom_append_reverse]
  rw [List.take_succ_eq_append_getElem pivot_lt]
  rw [endpointFrom_append]
  simp [endpointFrom, initialSegment]



def FinalLoopClosesAt {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) : Prop :=
  step (walk.endVertex startEdge) walk.endDirection =
    vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc


theorem reverseFinalLoop_endVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot) :
    (reverseFinalLoop walk pivot).endVertex startEdge =
      vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.succ := by
  unfold MidEdgeWalkData.endVertex
  rw [ofFn_reverseFinalLoop]
  unfold FinalLoopClosesAt at closing
  unfold vertexAtFrom at closing ⊢
  exact endpointFrom_reverseLoopTail _ _ _ _ (by rw [List.length_ofFn]; exact pivot.isLt) closing


theorem reverseFinalLoop_endEdge {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot) :
    (reverseFinalLoop walk pivot).endEdge startEdge =
      incidentEdge
        (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
        (walk.directions pivot) := by
  rw [MidEdgeWalkData.endEdge, reverseFinalLoop_endVertex startEdge walk pivot closing,
    reverseFinalLoop_endDirection]
  rw [vertexAtFrom_succ]
  exact incidentEdge_step _ _


theorem original_endEdge_at_pivot {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot) :
    walk.endEdge startEdge = incidentEdge
      (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
      walk.endDirection := by
  unfold MidEdgeWalkData.endEdge
  rw [← incidentEdge_step (walk.endVertex startEdge) walk.endDirection]
  rw [closing]



theorem take_reverseLoopTail_of_le {directions : List (Fin 3)}
    {index pivot : ℕ} (index_le : index ≤ pivot)
    (pivot_le : pivot ≤ directions.length) (newFirst : Fin 3) :
    (reverseLoopTail directions pivot newFirst).take index = directions.take index := by
  calc
    (reverseLoopTail directions pivot newFirst).take index =
        ((reverseLoopTail directions pivot newFirst).take pivot).take index := by
      rw [List.take_take, min_eq_left index_le]
    _ = (directions.take pivot).take index := by
      rw [take_reverseLoopTail pivot_le]
    _ = directions.take index := by
      rw [List.take_take, min_eq_left index_le]


theorem vertexAtFrom_reverseFinalLoop_of_le {n : ℕ} (start : HoneycombVertex)
    (walk : MidEdgeWalkData n) (pivot : Fin n) (index : Fin (n + 1))
    (index_le : index.1 ≤ pivot.1) :
    vertexAtFrom start (reverseFinalLoop walk pivot).directions index =
      vertexAtFrom start walk.directions index := by
  unfold vertexAtFrom
  rw [ofFn_reverseFinalLoop]
  rw [take_reverseLoopTail_of_le index_le (by simp)]


theorem reverseFinalLoop_closesAt {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot) :
    FinalLoopClosesAt startEdge (reverseFinalLoop walk pivot) pivot := by
  unfold FinalLoopClosesAt
  rw [reverseFinalLoop_endVertex startEdge walk pivot closing,
    reverseFinalLoop_endDirection]
  rw [vertexAtFrom_reverseFinalLoop_of_le (index_le := by rfl)]
  rw [vertexAtFrom_succ]
  exact step_same_direction _ _


private theorem vertexAtFrom_reverseFinalLoop_nat {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (index : ℕ) (index_lt : index < n + 1) :
    vertexAtFrom (walk.startVertex startEdge) (reverseFinalLoop walk pivot).directions
        ⟨index, index_lt⟩ =
      vertexAtFrom (walk.startVertex startEdge) walk.directions
        (reverseLoopVertexIndex pivot ⟨index, index_lt⟩) := by
  induction index using Nat.strong_induction_on with
  | ind index inductionHypothesis =>
      by_cases index_le : index ≤ pivot.1
      · have unchanged := vertexAtFrom_reverseFinalLoop_of_le
          (walk.startVertex startEdge) walk pivot ⟨index, index_lt⟩ index_le
        simpa [reverseLoopVertexIndex, index_le] using unchanged
      · by_cases index_first : index = pivot.1 + 1
        · have current_eq : (⟨index, index_lt⟩ : Fin (n + 1)) = pivot.succ := by
            apply Fin.ext
            simp only [Fin.val_succ]
            omega
          have mapped_eq : reverseLoopVertexIndex pivot ⟨index, index_lt⟩ =
              Fin.last n := by
            apply Fin.ext
            simp [reverseLoopVertexIndex, index_le]
            omega
          have mapped_eq_pivot : reverseLoopVertexIndex pivot pivot.succ = Fin.last n := by
            rw [← current_eq]
            exact mapped_eq
          have newDirection_eq : (reverseFinalLoop walk pivot).directions pivot =
              walk.endDirection :=
            reverseLoopDirections_pivot walk.directions pivot walk.endDirection
          rw [current_eq, vertexAtFrom_succ]
          rw [vertexAtFrom_reverseFinalLoop_of_le (index_le := by rfl)]
          rw [newDirection_eq]
          rw [mapped_eq_pivot, ← endVertex_eq_vertexAtFrom_last]
          rw [← closing]
          exact step_same_direction _ _
        · let previous : Fin n := ⟨index - 1, by omega⟩
          have pivot_lt_previous : pivot.1 < previous.1 := by
            dsimp [previous]
            omega
          have current_eq : (⟨index, index_lt⟩ : Fin (n + 1)) = previous.succ := by
            apply Fin.ext
            simp only [Fin.val_succ]
            dsimp [previous]
            omega
          have previous_lt : previous.1 < index := by
            dsimp [previous]
            omega
          have previous_vertex := inductionHypothesis previous.1 previous_lt (by omega)
          have previous_index_eq : (⟨previous.1, by omega⟩ : Fin (n + 1)) =
              previous.castSucc := Fin.ext rfl
          rw [previous_index_eq] at previous_vertex
          have direction_eq := reverseLoopDirections_after walk.directions pivot previous
            pivot_lt_previous walk.endDirection
          let oldDirectionIndex : Fin n := ⟨n + pivot.1 - previous.1, by omega⟩
          have newDirection_eq : (reverseFinalLoop walk pivot).directions previous =
              walk.directions oldDirectionIndex := by
            exact direction_eq
          have previous_mapped : reverseLoopVertexIndex pivot previous.castSucc =
              oldDirectionIndex.succ := by
            apply Fin.ext
            simp [reverseLoopVertexIndex, not_le.mpr pivot_lt_previous,
              oldDirectionIndex]
            omega
          have current_mapped : reverseLoopVertexIndex pivot previous.succ =
              oldDirectionIndex.castSucc := by
            apply Fin.ext
            simp [reverseLoopVertexIndex, not_le.mpr (by omega : pivot.1 < previous.1 + 1),
              oldDirectionIndex]
          rw [current_eq, vertexAtFrom_succ]
          rw [previous_vertex, newDirection_eq, previous_mapped, current_mapped]
          rw [vertexAtFrom_succ, step_same_direction]


theorem vertexAtFrom_reverseFinalLoop {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot) (index : Fin (n + 1)) :
    vertexAtFrom (walk.startVertex startEdge) (reverseFinalLoop walk pivot).directions index =
      vertexAtFrom (walk.startVertex startEdge) walk.directions
        (reverseLoopVertexIndex pivot index) := by
  exact vertexAtFrom_reverseFinalLoop_nat startEdge walk pivot closing index.1 index.isLt


theorem reverseFinalLoop_selfAvoiding {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (selfAvoiding : IsSelfAvoiding walk.directions) :
    IsSelfAvoiding (reverseFinalLoop walk pivot).directions := by
  rw [isSelfAvoiding_iff_injective] at selfAvoiding ⊢
  have oldInjective : Function.Injective
      (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
    (injective_vertexAtFrom_iff (walk.startVertex startEdge) walk.directions).mpr selfAvoiding
  apply (injective_vertexAtFrom_iff (walk.startVertex startEdge)
    (reverseFinalLoop walk pivot).directions).mp
  intro left right verticesEqual
  rw [vertexAtFrom_reverseFinalLoop startEdge walk pivot closing,
    vertexAtFrom_reverseFinalLoop startEdge walk pivot closing] at verticesEqual
  exact reverseLoopVertexIndex_injective pivot (oldInjective verticesEqual)


theorem reverseFinalLoop_contained {n : ℕ} (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkContained : WalkContainedIn domain startEdge walk) :
    WalkContainedIn domain startEdge (reverseFinalLoop walk pivot) := by
  intro index
  change vertexAtFrom (walk.startVertex startEdge)
    (reverseFinalLoop walk pivot).directions index ∈ domain.vertices
  rw [vertexAtFrom_reverseFinalLoop startEdge walk pivot closing]
  exact walkContained (reverseLoopVertexIndex pivot index)


theorem reverseFinalLoop_visitedVertices {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot) :
    Finset.univ.image (vertexAtFrom (walk.startVertex startEdge)
      (reverseFinalLoop walk pivot).directions) =
      Finset.univ.image (vertexAtFrom (walk.startVertex startEdge) walk.directions) := by
  ext vertex
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨index, rfl⟩
    exact ⟨reverseLoopVertexIndex pivot index,
      (vertexAtFrom_reverseFinalLoop startEdge walk pivot closing index).symm⟩
  · rintro ⟨index, rfl⟩
    refine ⟨reverseLoopVertexIndex pivot index, ?_⟩
    rw [vertexAtFrom_reverseFinalLoop startEdge walk pivot closing,
      reverseLoopVertexIndex_involutive]


private theorem walkInternalEdge_ne_startEdge {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (walkValid : IsValidMidEdgeWalk startEdge walk)
    (pivot : Fin n) :
    incidentEdge
        (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
        (walk.directions pivot) ≠ startEdge := by
  intro edge_eq
  have direction_eq : walk.directions pivot = startEdge.direction := by
    simpa using congrArg HoneycombEdge.direction edge_eq
  have start_incident :
      incidentEdge (walk.startVertex startEdge) (walk.directions pivot) = startEdge := by
    rw [direction_eq]
    exact incidentEdge_endpoint startEdge walk.startAtTrueEndpoint
  have endpointCases := eq_or_step_eq_of_incidentEdge_eq
    (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
    (walk.startVertex startEdge) (walk.directions pivot) (edge_eq.trans start_incident.symm)
  have vertexInjective : Function.Injective
      (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
    (injective_vertexAtFrom_iff (walk.startVertex startEdge) walk.directions).mpr
      ((isSelfAvoiding_iff_injective walk.directions).mp walkValid.1)
  rcases endpointCases with pivotVertex_eq | nextVertex_eq
  · have zeroVertex : vertexAtFrom (walk.startVertex startEdge) walk.directions 0 =
        walk.startVertex startEdge := by rfl
    have pivot_zero := congrArg Fin.val
      (vertexInjective (pivotVertex_eq.trans zeroVertex.symm))
    exact walkValid.2.1 pivot pivot_zero direction_eq
  · have nextVertex :
        vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.succ =
          walk.startVertex startEdge := by
      rw [vertexAtFrom_succ]
      exact nextVertex_eq
    have zeroVertex : vertexAtFrom (walk.startVertex startEdge) walk.directions 0 =
        walk.startVertex startEdge := by rfl
    have impossible := congrArg Fin.val
      (vertexInjective (nextVertex.trans zeroVertex.symm))
    simp only [Fin.val_succ, Fin.val_zero] at impossible
    omega


theorem reverseFinalLoop_endEdge_ne_startEdge {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    (reverseFinalLoop walk pivot).endEdge startEdge ≠ startEdge := by
  rw [reverseFinalLoop_endEdge startEdge walk pivot closing]
  exact walkInternalEdge_ne_startEdge startEdge walk walkValid pivot


theorem reverseFinalLoop_valid {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    IsValidMidEdgeWalk startEdge (reverseFinalLoop walk pivot) := by
  refine ⟨reverseFinalLoop_selfAvoiding startEdge walk pivot closing walkValid.1, ?_, ?_,
    reverseFinalLoop_endEdge_ne_startEdge startEdge walk pivot closing walkValid⟩
  · intro index index_zero
    by_cases pivot_zero : pivot.1 = 0
    · have index_eq_pivot : index = pivot := Fin.ext (by omega)
      have newFirst_eq : (reverseFinalLoop walk pivot).directions index = walk.endDirection := by
        rw [index_eq_pivot]
        exact reverseLoopDirections_pivot walk.directions pivot walk.endDirection
      rw [newFirst_eq]
      intro endDirection_eq
      apply walkValid.2.2.2
      rw [original_endEdge_at_pivot startEdge walk pivot closing]
      have pivotVertex_eq :
          vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc =
            walk.startVertex startEdge := by
        unfold vertexAtFrom
        simp [pivot_zero]
      rw [pivotVertex_eq, endDirection_eq]
      exact incidentEdge_endpoint startEdge walk.startAtTrueEndpoint
    · rw [show (reverseFinalLoop walk pivot).directions index = walk.directions index by
        exact reverseLoopDirections_before walk.directions pivot index (by omega)
          walk.endDirection]
      exact walkValid.2.1 index index_zero
  · intro index index_last
    by_cases index_eq_pivot : index = pivot
    · subst index
      rw [reverseFinalLoop_endDirection]
      have pivotLast : pivot.1 + 1 = n := index_last
      have newLast_eq : (reverseFinalLoop walk pivot).directions pivot = walk.endDirection :=
        reverseLoopDirections_pivot walk.directions pivot walk.endDirection
      rw [newLast_eq]
      exact (walkValid.2.2.1 pivot pivotLast).symm
    · have pivot_lt_index : pivot.1 < index.1 := by omega
      let next : Fin n := ⟨pivot.1 + 1, by omega⟩
      have newLast_eq : (reverseFinalLoop walk pivot).directions index =
          walk.directions next := by
        rw [show (reverseFinalLoop walk pivot).directions index =
          walk.directions ⟨n + pivot.1 - index.1, by omega⟩ by
            exact reverseLoopDirections_after walk.directions pivot index pivot_lt_index
              walk.endDirection]
        congr 2
        omega
      rw [reverseFinalLoop_endDirection, newLast_eq]
      intro directions_eq
      have vertexInjective : Function.Injective
          (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
        (injective_vertexAtFrom_iff (walk.startVertex startEdge) walk.directions).mpr
          ((isSelfAvoiding_iff_injective walk.directions).mp walkValid.1)
      have firstStep := vertexAtFrom_succ
        (walk.startVertex startEdge) walk.directions pivot
      have secondStep := vertexAtFrom_succ
        (walk.startVertex startEdge) walk.directions next
      have repeatedVertex :
          vertexAtFrom (walk.startVertex startEdge) walk.directions next.succ =
            vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc := by
        rw [secondStep, ← directions_eq]
        change step
          (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.succ)
          (walk.directions pivot) = _
        rw [firstStep, step_same_direction]
      have impossible := congrArg Fin.val (vertexInjective repeatedVertex)
      simp only [Fin.val_succ, Fin.val_castSucc] at impossible
      dsimp [next] at impossible
      omega



end Submission.LoopReversal
