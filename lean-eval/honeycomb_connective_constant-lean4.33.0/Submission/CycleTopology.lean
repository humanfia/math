import Submission.PolygonRotation
import Submission.LoopWinding

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.CycleTopology

open Set Submission.Helpers Submission.MidEdge Submission.Geometry Submission.StripTopology
  Submission.BoundaryWinding Submission.EmbeddedArc
  Submission.MixedContour Submission.PolygonRotation Submission.LoopReversal
  Submission.LoopWinding Submission.LocalCancellation Submission.LocalPartition
  Submission.WalkOperations

lemma cyclicSucc_injective {size : ℕ} :
    Function.Injective (@cyclicSucc size) := by
  intro left right successors_eq
  rw [cyclicSucc_eq_finRotate, cyclicSucc_eq_finRotate] at successors_eq
  exact (finRotate (size + 1)).injective successors_eq

lemma cyclicSucc_sq_ne_self {size : ℕ} (size_ge : 2 ≤ size)
    (index : Fin (size + 1)) : cyclicSucc (cyclicSucc index) ≠ index := by
  simp_rw [cyclicSucc_eq_finRotate, finRotate_apply]
  intro successors_eq
  have two_eq_zero : (1 : Fin (size + 1)) + 1 = 0 := by
    apply add_left_cancel (a := index)
    simpa [add_assoc] using successors_eq
  have values_eq := congrArg Fin.val two_eq_zero
  norm_num [Fin.add_def] at values_eq
  rw [Nat.mod_eq_of_lt (by omega)] at values_eq
  omega

lemma cyclicSegmentSimple_of_endpoint_intersections {size : ℕ}
    (size_ge : 2 ≤ size) (points : Fin (size + 1) → ℝ × ℝ)
    (points_injective : Function.Injective points)
    (endpoint_intersections : ∀ (left right : Fin (size + 1)), left ≠ right →
      ∀ point, point ∈ cyclicSegment points left → point ∈ cyclicSegment points right →
        (point = points left ∨ point = points (cyclicSucc left)) ∧
          (point = points right ∨ point = points (cyclicSucc right))) :
    CyclicSegmentSimple points := by
  constructor
  · exact points_injective
  intro left right indices_ne
  split <;> rename_i left_next
  · apply Set.Subset.antisymm
    · rintro point ⟨point_left, point_right⟩
      rcases endpoint_intersections left right indices_ne point point_left point_right with
        ⟨point_left_start | point_left_end, point_right_start | point_right_end⟩
      · exfalso
        apply indices_ne
        apply points_injective
        exact point_left_start.symm.trans point_right_start
      · exfalso
        have indices_eq : left = cyclicSucc right := by
          apply points_injective
          exact point_left_start.symm.trans point_right_end
        apply cyclicSucc_sq_ne_self size_ge right
        rw [← indices_eq, left_next]
      · simpa [left_next] using point_left_end
      · exfalso
        apply indices_ne
        apply cyclicSucc_injective
        apply points_injective
        exact point_left_end.symm.trans point_right_end
    · intro point point_mem
      have point_eq : point = points right := by simpa using point_mem
      subst point
      rw [← left_next]
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  · split <;> rename_i right_next
    · apply Set.Subset.antisymm
      · rintro point ⟨point_left, point_right⟩
        rcases endpoint_intersections left right indices_ne point point_left point_right with
          ⟨point_left_start | point_left_end, point_right_start | point_right_end⟩
        · simpa [right_next] using point_left_start
        · simpa [right_next] using point_left_start
        · exfalso
          apply left_next
          apply points_injective
          exact point_left_end.symm.trans point_right_start
        · exfalso
          apply indices_ne
          apply cyclicSucc_injective
          apply points_injective
          exact point_left_end.symm.trans point_right_end
      · intro point point_mem
        have point_eq : point = points left := by simpa using point_mem
        subst point
        rw [← right_next]
        exact ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
    · rw [Set.disjoint_left]
      intro point point_left point_right
      rcases endpoint_intersections left right indices_ne point point_left point_right with
        ⟨point_left_start | point_left_end, point_right_start | point_right_end⟩
      · apply indices_ne
        apply points_injective
        exact point_left_start.symm.trans point_right_start
      · apply right_next
        apply points_injective
        exact point_right_end.symm.trans point_left_start
      · apply left_next
        apply points_injective
        exact point_left_end.symm.trans point_right_start
      · apply indices_ne
        apply cyclicSucc_injective
        apply points_injective
        exact point_left_end.symm.trans point_right_end

def reversalCycleSize {n : ℕ} (pivot : Fin n) : ℕ := n - pivot.1

def reversalCycleVertexIndex {n : ℕ} (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) : Fin (n + 1) :=
  ⟨pivot.1 + index.1, by simp [reversalCycleSize]; omega⟩

noncomputable def reversalCyclePoint {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) : ℝ × ℝ :=
  scaledVertexEmbedding
    (vertexAtFrom (walk.startVertex startEdge) walk.directions
      (reversalCycleVertexIndex pivot index))

def reversalCycleSupportingIndex {n : ℕ} (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) : WalkSupportingEdgeIndex n :=
  if index_lt : index.1 < reversalCycleSize pivot then
    .internal ⟨pivot.1 + index.1, by
      have size_add : pivot.1 + (n - pivot.1) = n :=
        Nat.add_sub_of_le pivot.isLt.le
      calc
        pivot.1 + index.1 < pivot.1 + (n - pivot.1) :=
          Nat.add_lt_add_left (by simpa [reversalCycleSize] using index_lt) pivot.1
        _ = n := size_add⟩
  else
    .finish

def reversalCycleDirection {n : ℕ} (walk : MidEdgeWalkData n) (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) : Fin 3 :=
  if index_lt : index.1 < reversalCycleSize pivot then
    walk.directions ⟨pivot.1 + index.1, by
      have size_add : pivot.1 + (n - pivot.1) = n :=
        Nat.add_sub_of_le pivot.isLt.le
      calc
        pivot.1 + index.1 < pivot.1 + (n - pivot.1) :=
          Nat.add_lt_add_left (by simpa [reversalCycleSize] using index_lt) pivot.1
        _ = n := size_add⟩
  else
    walk.endDirection

noncomputable def reversalCycleHeadingCode {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) : Fin 12 :=
  honeycombHeadingCode
    (vertexAtFrom (walk.startVertex startEdge) walk.directions
      (reversalCycleVertexIndex pivot index)).side
    (reversalCycleDirection walk pivot index)

lemma reversalCycleSupportingIndex_value {n : ℕ} (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) :
    walkSupportingEdgeIndexValue (reversalCycleSupportingIndex pivot index) =
      pivot.1 + index.1 + 1 := by
  unfold reversalCycleSupportingIndex
  split <;> rename_i index_lt
  · simp [walkSupportingEdgeIndexValue]
  · simp [walkSupportingEdgeIndexValue, reversalCycleSize]
    have pivot_lt := pivot.isLt
    have index_bound := index.isLt
    simp only [reversalCycleSize] at index_lt index_bound
    omega

lemma reversalCycleSupportingIndex_injective {n : ℕ} (pivot : Fin n) :
    Function.Injective (reversalCycleSupportingIndex pivot) := by
  intro left right indices_eq
  have values_eq := congrArg walkSupportingEdgeIndexValue indices_eq
  rw [reversalCycleSupportingIndex_value, reversalCycleSupportingIndex_value] at values_eq
  apply Fin.ext
  omega

lemma direction_eq_of_step_step_eq (vertex : HoneycombVertex) {first last : Fin 3}
    (closes : step (step vertex first) last = vertex) : last = first := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases first <;> fin_cases last <;> cases side <;>
    simp [step] at closes ⊢

lemma reversalCycleSize_ge_two {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    2 ≤ reversalCycleSize pivot := by
  have size_pos : 0 < reversalCycleSize pivot := by
    simp [reversalCycleSize]
  by_contra size_not_ge
  have size_eq : reversalCycleSize pivot = 1 := by omega
  have pivot_last : pivot.1 + 1 = n := by
    have pivot_lt := pivot.isLt
    simp only [reversalCycleSize] at size_eq
    omega
  let pivotVertex :=
    vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc
  have endVertex_eq : walk.endVertex startEdge = step pivotVertex (walk.directions pivot) := by
    have pivot_succ_last : pivot.succ = Fin.last n := by
      apply Fin.ext
      simpa using pivot_last
    rw [endVertex_eq_vertexAtFrom_last, ← pivot_succ_last, vertexAtFrom_succ]
  have closes : step (step pivotVertex (walk.directions pivot)) walk.endDirection =
      pivotVertex := by
    rw [← endVertex_eq]
    exact closing
  exact reversalFirst_ne_last startEdge walk pivot closing walkValid
    (direction_eq_of_step_step_eq pivotVertex closes).symm

@[simp] lemma reversalCycleVertexIndex_zero {n : ℕ} (pivot : Fin n) :
    reversalCycleVertexIndex pivot 0 = pivot.castSucc := by
  apply Fin.ext
  simp [reversalCycleVertexIndex]

@[simp] lemma reversalCycleVertexIndex_last {n : ℕ} (pivot : Fin n) :
    reversalCycleVertexIndex pivot (Fin.last (reversalCycleSize pivot)) = Fin.last n := by
  apply Fin.ext
  simp [reversalCycleVertexIndex, reversalCycleSize]

lemma reversalCycleVertexIndex_succ {n : ℕ} (pivot : Fin n)
    {index : Fin (reversalCycleSize pivot + 1)}
    (index_lt : index.1 < reversalCycleSize pivot) :
    reversalCycleVertexIndex pivot (cyclicSucc index) =
      (⟨pivot.1 + index.1, by
        have size_add : pivot.1 + (n - pivot.1) = n :=
          Nat.add_sub_of_le pivot.isLt.le
        calc
          pivot.1 + index.1 < pivot.1 + (n - pivot.1) :=
            Nat.add_lt_add_left (by simpa [reversalCycleSize] using index_lt) pivot.1
          _ = n := size_add⟩ : Fin n).succ := by
  apply Fin.ext
  rw [cyclicSucc_eq_next index_lt]
  simp [reversalCycleVertexIndex, Nat.add_assoc]

lemma reversalCyclePoint_injective {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} {pivot : Fin n}
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    Function.Injective (reversalCyclePoint startEdge walk pivot) := by
  have vertices_injective : Function.Injective
      (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
    (injective_vertexAtFrom_iff _ _).mpr
      ((isSelfAvoiding_iff_injective _).mp walkValid.1)
  intro left right points_eq
  have indices_eq : reversalCycleVertexIndex pivot left =
      reversalCycleVertexIndex pivot right := by
    apply vertices_injective
    apply scaledVertexEmbedding_injective
    exact points_eq
  have values_eq := congrArg Fin.val indices_eq
  apply Fin.ext
  simpa [reversalCycleVertexIndex] using Nat.add_left_cancel values_eq

lemma reversalCyclePoint_cyclicSucc {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (index : Fin (reversalCycleSize pivot + 1)) :
    reversalCyclePoint startEdge walk pivot (cyclicSucc index) =
      scaledVertexEmbedding
        (step
          (vertexAtFrom (walk.startVertex startEdge) walk.directions
            (reversalCycleVertexIndex pivot index))
          (reversalCycleDirection walk pivot index)) := by
  by_cases index_lt : index.1 < reversalCycleSize pivot
  · simp only [reversalCyclePoint]
    rw [reversalCycleVertexIndex_succ pivot index_lt, vertexAtFrom_succ]
    simp only [reversalCycleDirection, dif_pos index_lt]
    congr 3
  · have index_last : index = Fin.last (reversalCycleSize pivot) :=
      Fin.eq_last_of_not_lt index_lt
    subst index
    simp only [reversalCyclePoint]
    rw [cyclicSucc_last, reversalCycleVertexIndex_zero,
      reversalCycleVertexIndex_last]
    simp only [reversalCycleDirection]
    rw [dif_neg index_lt]
    rw [← endVertex_eq_vertexAtFrom_last]
    exact congrArg scaledVertexEmbedding closing.symm

lemma reversalCycleSupportingEdge_eq_incident {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) :
    walkSupportingEdge startEdge walk (reversalCycleSupportingIndex pivot index) =
      incidentEdge
        (vertexAtFrom (walk.startVertex startEdge) walk.directions
          (reversalCycleVertexIndex pivot index))
        (reversalCycleDirection walk pivot index) := by
  by_cases index_lt : index.1 < reversalCycleSize pivot
  · simp only [reversalCycleSupportingIndex, reversalCycleDirection, index_lt,
      dif_pos, walkSupportingEdge, walkInternalEdge]
    congr 2
  · have index_last : index = Fin.last (reversalCycleSize pivot) :=
      Fin.eq_last_of_not_lt index_lt
    subst index
    simp only [reversalCycleSupportingIndex, reversalCycleDirection]
    rw [dif_neg (by simp [reversalCycleSize])]
    rw [dif_neg (by simp [reversalCycleSize])]
    simp only [walkSupportingEdge, MidEdgeWalkData.endEdge,
      reversalCycleVertexIndex_last, endVertex_eq_vertexAtFrom_last]

lemma supportingEdgeSegment_incidentEdge (vertex : HoneycombVertex) (direction : Fin 3) :
    supportingEdgeSegment (incidentEdge vertex direction) =
      segment ℝ (scaledVertexEmbedding vertex)
        (scaledVertexEmbedding (step vertex direction)) := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [supportingEdgeSegment, incidentEdge, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, step, segment_symm]

lemma openSupportingEdgeSegment_incidentEdge (vertex : HoneycombVertex)
    (direction : Fin 3) :
    openSegment ℝ
        (scaledVertexEmbedding (incidentEdge vertex direction).falseEndpoint)
        (scaledVertexEmbedding (incidentEdge vertex direction).trueEndpoint) =
      openSegment ℝ (scaledVertexEmbedding vertex)
        (scaledVertexEmbedding (step vertex direction)) := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [incidentEdge, HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint,
      step, openSegment_symm]

lemma reversalCyclicSegment_eq_supportingEdgeSegment {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (index : Fin (reversalCycleSize pivot + 1)) :
    cyclicSegment (reversalCyclePoint startEdge walk pivot) index =
      supportingEdgeSegment
        (walkSupportingEdge startEdge walk (reversalCycleSupportingIndex pivot index)) := by
  rw [reversalCycleSupportingEdge_eq_incident,
    supportingEdgeSegment_incidentEdge]
  rw [cyclicSegment]
  rw [reversalCyclePoint_cyclicSucc startEdge walk pivot closing index]
  rfl

lemma reversalCyclicOpenSegment_eq_supportingEdge {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (index : Fin (reversalCycleSize pivot + 1)) :
    openSegment ℝ (reversalCyclePoint startEdge walk pivot index)
        (reversalCyclePoint startEdge walk pivot (cyclicSucc index)) =
      openSegment ℝ
        (scaledVertexEmbedding
          (walkSupportingEdge startEdge walk
            (reversalCycleSupportingIndex pivot index)).falseEndpoint)
        (scaledVertexEmbedding
          (walkSupportingEdge startEdge walk
            (reversalCycleSupportingIndex pivot index)).trueEndpoint) := by
  rw [reversalCycleSupportingEdge_eq_incident,
    openSupportingEdgeSegment_incidentEdge]
  rw [reversalCyclePoint_cyclicSucc startEdge walk pivot closing index]
  rfl

lemma scaledVertex_mem_reversalCyclicSegment_eq_endpoint {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (index : Fin (reversalCycleSize pivot + 1)) (vertex : HoneycombVertex)
    (vertex_mem : scaledVertexEmbedding vertex ∈
      cyclicSegment (reversalCyclePoint startEdge walk pivot) index) :
    scaledVertexEmbedding vertex = reversalCyclePoint startEdge walk pivot index ∨
      scaledVertexEmbedding vertex =
        reversalCyclePoint startEdge walk pivot (cyclicSucc index) := by
  rw [cyclicSegment, ← insert_endpoints_openSegment] at vertex_mem
  simp only [Set.mem_insert_iff] at vertex_mem
  rcases vertex_mem with vertex_start | vertex_finish | vertex_open
  · exact Or.inl vertex_start
  · exact Or.inr vertex_finish
  · exfalso
    have support_open : scaledVertexEmbedding vertex ∈
        openSegment ℝ
          (scaledVertexEmbedding
            (walkSupportingEdge startEdge walk
              (reversalCycleSupportingIndex pivot index)).falseEndpoint)
          (scaledVertexEmbedding
            (walkSupportingEdge startEdge walk
              (reversalCycleSupportingIndex pivot index)).trueEndpoint) := by
      rw [← reversalCyclicOpenSegment_eq_supportingEdge
        startEdge walk pivot closing index]
      exact vertex_open
    exact scaledVertexEmbedding_not_mem_openSegment
      (walkSupportingEdge startEdge walk
        (reversalCycleSupportingIndex pivot index)) vertex support_open

lemma reversalCycle_endpoint_intersections {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (left right : Fin (reversalCycleSize pivot + 1)) (indices_ne : left ≠ right)
    (point : ℝ × ℝ)
    (point_left : point ∈ cyclicSegment (reversalCyclePoint startEdge walk pivot) left)
    (point_right : point ∈ cyclicSegment (reversalCyclePoint startEdge walk pivot) right) :
    (point = reversalCyclePoint startEdge walk pivot left ∨
        point = reversalCyclePoint startEdge walk pivot (cyclicSucc left)) ∧
      (point = reversalCyclePoint startEdge walk pivot right ∨
        point = reversalCyclePoint startEdge walk pivot (cyclicSucc right)) := by
  have supporting_indices_ne : reversalCycleSupportingIndex pivot left ≠
      reversalCycleSupportingIndex pivot right :=
    fun indices_eq ↦ indices_ne (reversalCycleSupportingIndex_injective pivot indices_eq)
  have point_left_support : point ∈ supportingEdgeSegment
      (walkSupportingEdge startEdge walk (reversalCycleSupportingIndex pivot left)) := by
    rw [← reversalCyclicSegment_eq_supportingEdgeSegment
      startEdge walk pivot closing left]
    exact point_left
  have point_right_support : point ∈ supportingEdgeSegment
      (walkSupportingEdge startEdge walk (reversalCycleSupportingIndex pivot right)) := by
    rw [← reversalCyclicSegment_eq_supportingEdgeSegment
      startEdge walk pivot closing right]
    exact point_right
  obtain ⟨left_at_true, _, _, point_eq⟩ := walkSupportingSegments_intersection
    walkValid supporting_indices_ne
    (by simpa [supportingEdgeSegment] using point_left_support)
    (by simpa [supportingEdgeSegment] using point_right_support)
  let vertex :=
    (walkSupportingEdge startEdge walk
      (reversalCycleSupportingIndex pivot left)).endpoint left_at_true
  rw [point_eq]
  constructor
  · exact scaledVertex_mem_reversalCyclicSegment_eq_endpoint
      startEdge walk pivot closing left vertex (point_eq ▸ point_left)
  · exact scaledVertex_mem_reversalCyclicSegment_eq_endpoint
      startEdge walk pivot closing right vertex (point_eq ▸ point_right)

theorem reversalCycle_simple {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    CyclicSegmentSimple (reversalCyclePoint startEdge walk pivot) := by
  apply cyclicSegmentSimple_of_endpoint_intersections
    (reversalCycleSize_ge_two startEdge walk pivot closing walkValid)
    (reversalCyclePoint startEdge walk pivot)
    (reversalCyclePoint_injective walkValid)
  exact reversalCycle_endpoint_intersections closing walkValid

lemma scaledStep_sub_scaledVertex (vertex : HoneycombVertex) (direction : Fin 3) :
    scaledVertexEmbedding (step vertex direction) - scaledVertexEmbedding vertex =
      headingVector (honeycombHeadingCode vertex.side direction) := by
  have displacement :=
    scaledEndpoint_sub_scaledEndpoint (incidentEdge vertex direction) vertex.side
  rw [incidentEdge_endpoint_at_vertex_side,
    incidentEdge_endpoint_not_side] at displacement
  simpa using displacement

theorem reversalCycle_heading_realized {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (index : Fin (reversalCycleSize pivot + 1)) :
    SegmentHasHeading
      (reversalCyclePoint startEdge walk pivot index)
      (reversalCyclePoint startEdge walk pivot (cyclicSucc index))
      (reversalCycleHeadingCode startEdge walk pivot index) := by
  refine ⟨1, by norm_num, ?_⟩
  rw [reversalCyclePoint_cyclicSucc startEdge walk pivot closing index]
  simp only [one_smul, reversalCyclePoint, reversalCycleHeadingCode]
  exact scaledStep_sub_scaledVertex _ _

lemma reversalCycleDirections_eq_drop_append {n : ℕ} (walk : MidEdgeWalkData n)
    (pivot : Fin n) :
    List.ofFn (reversalCycleDirection walk pivot) =
      (List.ofFn walk.directions).drop pivot.1 ++ [walk.endDirection] := by
  apply List.ext_get
  · simp only [List.length_ofFn, List.length_append, List.length_drop,
      List.length_singleton]
    simp [reversalCycleSize]
  intro index left_lt right_lt
  rw [List.get_ofFn]
  by_cases index_lt : index < reversalCycleSize pivot
  · rw [List.get_eq_getElem]
    rw [List.getElem_append_left (by
      simp only [List.length_drop, List.length_ofFn]
      simpa [reversalCycleSize] using index_lt)]
    rw [List.getElem_drop, List.getElem_ofFn]
    simp [reversalCycleDirection, index_lt]
  · have index_last : index = reversalCycleSize pivot := by
      have left_bound := left_lt
      simp only [List.length_ofFn] at left_bound
      omega
    rw [List.get_eq_getElem]
    rw [List.getElem_append_right (by
      simp only [List.length_drop, List.length_ofFn]
      simp [reversalCycleSize, index_last])]
    subst index
    simp only [reversalCycleDirection]
    rw [dif_neg (by
      simp only [Fin.val_cast]
      simp [reversalCycleSize])]
    simp [reversalCycleSize]

lemma reversalCore_eq_drop_append {n : ℕ} (walk : MidEdgeWalkData n)
    (pivot : Fin n) :
    reversalCore walk pivot =
      (List.ofFn walk.directions).drop pivot.1 ++ [walk.endDirection] := by
  let directions := List.ofFn walk.directions
  have pivot_lt : pivot.1 < directions.length := by simp [directions]
  have pivot_get : directions[pivot.1] = walk.directions pivot := by
    simp [directions]
  change walk.directions pivot ::
      (directions.drop (pivot.1 + 1) ++ [walk.endDirection]) = _
  rw [← pivot_get]
  rw [← List.cons_getElem_drop_succ (l := directions) (n := pivot.1) (h := pivot_lt)]
  rfl

lemma reversalCycleDirections_eq_core {n : ℕ} (walk : MidEdgeWalkData n)
    (pivot : Fin n) :
    List.ofFn (reversalCycleDirection walk pivot) = reversalCore walk pivot := by
  rw [reversalCycleDirections_eq_drop_append, reversalCore_eq_drop_append]

lemma reversalCycleVertex_eq_endpointFrom_core_take {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) :
    vertexAtFrom (walk.startVertex startEdge) walk.directions
        (reversalCycleVertexIndex pivot index) =
      endpointFrom
        (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
        ((reversalCore walk pivot).take index.1) := by
  let directions := List.ofFn walk.directions
  change endpointFrom (walk.startVertex startEdge)
      (directions.take (pivot.1 + index.1)) =
    endpointFrom
      (endpointFrom (walk.startVertex startEdge) (directions.take pivot.1))
      ((reversalCore walk pivot).take index.1)
  rw [← endpointFrom_append]
  rw [reversalCore_eq_drop_append]
  rw [List.take_append_of_le_length (by
    simp only [List.length_drop, List.length_ofFn]
    have index_bound := index.isLt
    simp only [reversalCycleSize] at index_bound
    omega)]
  exact congrArg (endpointFrom (walk.startVertex startEdge)) List.take_add

lemma reversalCycle_sideAfter_core_take {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) :
    sideAfterDirections
        (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc).side
        ((reversalCore walk pivot).take index.1) =
      (vertexAtFrom (walk.startVertex startEdge) walk.directions
        (reversalCycleVertexIndex pivot index)).side := by
  have vertices_eq := reversalCycleVertex_eq_endpointFrom_core_take
    startEdge walk pivot index
  have sides_eq := congrArg HoneycombVertex.side vertices_eq
  rw [endpointFrom_side] at sides_eq
  exact sides_eq.symm

lemma reversalCycleHeadingCodes_eq {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    List.ofFn (reversalCycleHeadingCode startEdge walk pivot) =
      alternatingHeadingCodes
        (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc).side
        (reversalCore walk pivot) := by
  apply List.ext_get
  · rw [length_alternatingHeadingCodes]
    rw [← reversalCycleDirections_eq_core]
    simp
  intro index left_lt right_lt
  rw [List.get_ofFn]
  let cycleIndex : Fin (reversalCycleSize pivot + 1) := ⟨index, by
    simpa using left_lt⟩
  let coreIndex : Fin (reversalCore walk pivot).length := ⟨index, by
    simpa using right_lt⟩
  have alternating_get := get_alternatingHeadingCodes
    (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc).side
    (reversalCore walk pivot) coreIndex
  have direction_get : (reversalCore walk pivot).get coreIndex =
      reversalCycleDirection walk pivot cycleIndex := by
    let directionIndex : Fin (List.ofFn (reversalCycleDirection walk pivot)).length :=
      ⟨index, by simpa using cycleIndex.isLt⟩
    have retrieved := List.get_of_eq
      (reversalCycleDirections_eq_core walk pivot) directionIndex
    rw [List.get_ofFn] at retrieved
    simpa [coreIndex, cycleIndex, directionIndex] using retrieved.symm
  rw [alternating_get, direction_get]
  simp only [reversalCycleHeadingCode, cycleIndex]
  rw [reversalCycle_sideAfter_core_take startEdge walk pivot cycleIndex]
  congr 2

lemma reversalCore_noBacktracking {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (pivot : Fin n)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    List.IsChain (· ≠ ·) (reversalCore walk pivot) := by
  have full_chain := fullDirectionList_noBacktracking walkValid
  rw [← reversalPrefix_append_core startEdge walk pivot] at full_chain
  exact (List.isChain_append.mp full_chain).2.1

lemma step_side (vertex : HoneycombVertex) (direction : Fin 3) :
    (step vertex direction).side = !vertex.side := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;> rfl

lemma reversalCycleHeadingCode_zero {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    reversalCycleHeadingCode startEdge walk pivot 0 =
      honeycombHeadingCode
        (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc).side
        (walk.directions pivot) := by
  have size_pos : 0 < reversalCycleSize pivot := by
    simp [reversalCycleSize]
  simp [reversalCycleHeadingCode, reversalCycleDirection, size_pos]

lemma reversalCycleHeadingCode_last {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    reversalCycleHeadingCode startEdge walk pivot
        (Fin.last (reversalCycleSize pivot)) =
      honeycombHeadingCode (walk.endVertex startEdge).side walk.endDirection := by
  simp only [reversalCycleHeadingCode]
  rw [reversalCycleVertexIndex_last]
  simp [reversalCycleDirection, endVertex_eq_vertexAtFrom_last]

lemma reversalPivot_side_eq_not_endSide {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot) :
    (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc).side =
      !(walk.endVertex startEdge).side := by
  have sides_eq := congrArg HoneycombVertex.side closing
  rw [step_side] at sides_eq
  exact sides_eq.symm

theorem reversalCycle_cyclicHeadingTurnCount_eq_core {n : ℕ}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) =
      2 * (directionTurnCount (reversalCore walk pivot) +
        turnSign walk.endDirection (walk.directions pivot)) := by
  let codes := List.ofFn (reversalCycleHeadingCode startEdge walk pivot)
  have codes_ne : codes ≠ [] := by simp [codes]
  have codes_last : codes.getLast codes_ne =
      honeycombHeadingCode (walk.endVertex startEdge).side walk.endDirection := by
    dsimp only [codes]
    rw [List.getLast_ofFn]
    exact reversalCycleHeadingCode_last startEdge walk pivot
  have closing_turn :
      headingTurn
          (honeycombHeadingCode (walk.endVertex startEdge).side walk.endDirection)
          (reversalCycleHeadingCode startEdge walk pivot 0) =
        2 * turnSign walk.endDirection (walk.directions pivot) := by
    rw [reversalCycleHeadingCode_zero]
    rw [reversalPivot_side_eq_not_endSide startEdge walk pivot closing]
    exact headingTurn_honeycombHeadingCode _
      (reversalFirst_ne_last startEdge walk pivot closing walkValid).symm
  change headingTurnCount (codes ++ [reversalCycleHeadingCode startEdge walk pivot 0]) = _
  rw [headingTurnCount_append_of_nonempty codes _ [] codes_ne]
  simp only [headingTurnCount, add_zero]
  rw [codes_last, closing_turn]
  change headingTurnCount
      (List.ofFn (reversalCycleHeadingCode startEdge walk pivot)) + _ = _
  rw [reversalCycleHeadingCodes_eq]
  rw [headingTurnCount_alternatingHeadingCodes _ _
    (reversalCore_noBacktracking pivot walkValid)]
  ring

theorem reversalCycle_cyclicHeadingTurnCount_quantized {n : ℕ}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    ∃ turns : ℤ,
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) =
        12 * turns := by
  have simple := reversalCycle_simple closing walkValid
  have size_pos : 0 < reversalCycleSize pivot :=
    (reversalCycleSize_ge_two startEdge walk pivot closing walkValid).trans_lt'
      (by norm_num)
  obtain ⟨turns, principal_sum⟩ :=
    polygon_principalTurn_quantized size_pos simple
  have transfer := polygonPrincipalTurnSum_eq_headingTurnCount
    (reversalCyclePoint startEdge walk pivot)
    (reversalCycleHeadingCode startEdge walk pivot)
    (reversalCycle_heading_realized startEdge walk pivot closing)
  rw [principal_sum] at transfer
  refine ⟨turns, ?_⟩
  have cast_eq :
      (cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) : ℝ) =
        12 * (turns : ℝ) := by
    nlinarith [Real.pi_pos]
  exact_mod_cast cast_eq

lemma turnSign_previous_next (direction : Fin 3) :
    turnSign (previousDirection direction) (nextDirection direction) = 1 := by
  fin_cases direction <;> norm_num [previousDirection, nextDirection, turnSign]

lemma turnSign_next_previous (direction : Fin 3) :
    turnSign (nextDirection direction) (previousDirection direction) = -1 := by
  fin_cases direction <;> norm_num [previousDirection, nextDirection, turnSign]

theorem reversalCore_winding_of_positive_cycle_rotation {n : ℕ}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (first_eq : walk.directions pivot =
      nextDirection (reversalIncoming startEdge walk pivot))
    (last_eq : walk.endDirection =
      previousDirection (reversalIncoming startEdge walk pivot))
    (positive_rotation :
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) = 12) :
    directionWinding (reversalCore walk pivot) = 5 * Real.pi / 3 := by
  have count_eq := reversalCycle_cyclicHeadingTurnCount_eq_core closing walkValid
  rw [positive_rotation, first_eq, last_eq, turnSign_previous_next] at count_eq
  have core_turns : directionTurnCount (reversalCore walk pivot) = 5 := by omega
  rw [directionWinding_eq_turnCount_mul, core_turns]
  norm_num
  ring

theorem reversalCore_winding_of_negative_cycle_rotation {n : ℕ}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (first_eq : walk.directions pivot =
      previousDirection (reversalIncoming startEdge walk pivot))
    (last_eq : walk.endDirection =
      nextDirection (reversalIncoming startEdge walk pivot))
    (negative_rotation :
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) = -12) :
    directionWinding (reversalCore walk pivot) = -(5 * Real.pi / 3) := by
  have count_eq := reversalCycle_cyclicHeadingTurnCount_eq_core closing walkValid
  rw [negative_rotation, first_eq, last_eq, turnSign_next_previous] at count_eq
  have core_turns : directionTurnCount (reversalCore walk pivot) = -5 := by omega
  rw [directionWinding_eq_turnCount_mul, core_turns]
  norm_num
  ring

theorem paired_winding_shifts_of_positive_cycle_rotation {n : ℕ}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (first_eq : walk.directions pivot =
      nextDirection (reversalIncoming startEdge walk pivot))
    (last_eq : walk.endDirection =
      previousDirection (reversalIncoming startEdge walk pivot))
    (positive_rotation :
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) = 12) :
    midEdgeWinding startEdge walk =
        directionWinding (reversalPrefix startEdge walk pivot) + 4 * Real.pi / 3 ∧
      midEdgeWinding startEdge (reverseFinalLoop walk pivot) =
        directionWinding (reversalPrefix startEdge walk pivot) - 4 * Real.pi / 3 := by
  apply paired_winding_shifts_of_core_positive startEdge walk pivot first_eq last_eq
  exact reversalCore_winding_of_positive_cycle_rotation closing walkValid
    first_eq last_eq positive_rotation

theorem paired_winding_shifts_of_negative_cycle_rotation {n : ℕ}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (first_eq : walk.directions pivot =
      previousDirection (reversalIncoming startEdge walk pivot))
    (last_eq : walk.endDirection =
      nextDirection (reversalIncoming startEdge walk pivot))
    (negative_rotation :
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) = -12) :
    midEdgeWinding startEdge walk =
        directionWinding (reversalPrefix startEdge walk pivot) - 4 * Real.pi / 3 ∧
      midEdgeWinding startEdge (reverseFinalLoop walk pivot) =
        directionWinding (reversalPrefix startEdge walk pivot) + 4 * Real.pi / 3 := by
  apply paired_winding_shifts_of_core_negative startEdge walk pivot first_eq last_eq
  exact reversalCore_winding_of_negative_cycle_rotation closing walkValid
    first_eq last_eq negative_rotation

end Submission.CycleTopology
