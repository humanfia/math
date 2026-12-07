import Submission.CycleTopology
import Submission.WeakPolygonRotation

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.HoneycombCycleSupport

open Submission.Helpers Submission.MidEdge Submission.Strip Submission.StripTopology
  Submission.EmbeddedArc Submission.MixedContour Submission.LoopReversal
  Submission.LoopWinding Submission.BoundaryWinding Submission.Geometry
  Submission.CycleTopology Submission.WeakPolygonRotation

def cycleVertex {n : ℕ} (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n)
    (pivot : Fin n) (index : Fin (reversalCycleSize pivot + 1)) : HoneycombVertex :=
  vertexAtFrom (walk.startVertex startEdge) walk.directions
    (reversalCycleVertexIndex pivot index)

def axialCoordinate (vertex : HoneycombVertex) : ℤ := vertex.x - vertex.y

def alongCoordinate (vertex : HoneycombVertex) : ℤ :=
  3 * (vertex.x + vertex.y) + 2 * boolInt vertex.side

def cyclicPred {size : ℕ} (index : Fin (size + 1)) : Fin (size + 1) :=
  (finRotate (size + 1)).symm index

@[simp] lemma cyclicSucc_cyclicPred {size : ℕ} (index : Fin (size + 1)) :
    cyclicSucc (cyclicPred index) = index := by
  rw [cyclicSucc_eq_finRotate]
  exact (finRotate (size + 1)).apply_symm_apply index

@[simp] lemma cyclicPred_cyclicSucc {size : ℕ} (index : Fin (size + 1)) :
    cyclicPred (cyclicSucc index) = index := by
  simp only [cyclicPred, cyclicSucc_eq_finRotate]
  exact (finRotate (size + 1)).symm_apply_apply index

lemma cyclicPred_ne_self {size : ℕ} (size_pos : 0 < size)
    (index : Fin (size + 1)) : cyclicPred index ≠ index := by
  intro pred_eq
  apply cyclicSucc_ne_self size_pos index
  calc
    cyclicSucc index = cyclicSucc (cyclicPred index) := congrArg cyclicSucc pred_eq.symm
    _ = index := cyclicSucc_cyclicPred index

lemma scaledVertexEmbedding_sub_coordinates (left right : HoneycombVertex) :
    (scaledVertexEmbedding left - scaledVertexEmbedding right).1 -
        (scaledVertexEmbedding left - scaledVertexEmbedding right).2 =
      3 * ((axialCoordinate left : ℝ) - axialCoordinate right) ∧
    (scaledVertexEmbedding left - scaledVertexEmbedding right).1 +
        (scaledVertexEmbedding left - scaledVertexEmbedding right).2 =
      (alongCoordinate left : ℝ) - alongCoordinate right := by
  rcases left with ⟨left_x, left_y, left_side⟩
  rcases right with ⟨right_x, right_y, right_side⟩
  cases left_side <;> cases right_side <;>
    norm_num [scaledVertexEmbedding, axialCoordinate, alongCoordinate, boolInt] <;>
    constructor <;> ring

lemma axialCoordinate_step_false (vertex : HoneycombVertex) (side_false : vertex.side = false) :
    axialCoordinate (step vertex 0) = axialCoordinate vertex ∧
      axialCoordinate (step vertex 1) = axialCoordinate vertex - 1 ∧
      axialCoordinate (step vertex 2) = axialCoordinate vertex + 1 := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> simp_all [axialCoordinate, step] ; omega

lemma axialCoordinate_step_true (vertex : HoneycombVertex) (side_true : vertex.side = true) :
    axialCoordinate (step vertex 0) = axialCoordinate vertex ∧
      axialCoordinate (step vertex 1) = axialCoordinate vertex + 1 ∧
      axialCoordinate (step vertex 2) = axialCoordinate vertex - 1 := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> simp_all [axialCoordinate, step] ; omega

lemma alongCoordinate_step_zero_false (vertex : HoneycombVertex)
    (side_false : vertex.side = false) :
    alongCoordinate (step vertex 0) = alongCoordinate vertex + 2 := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> simp_all [alongCoordinate, boolInt, step]

lemma alongCoordinate_step_zero_true (vertex : HoneycombVertex)
    (side_true : vertex.side = true) :
    alongCoordinate (step vertex 0) = alongCoordinate vertex - 2 := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> simp_all [alongCoordinate, boolInt, step]

lemma cycleVertex_cyclicSucc {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (index : Fin (reversalCycleSize pivot + 1)) :
    cycleVertex startEdge walk pivot (cyclicSucc index) =
      step (cycleVertex startEdge walk pivot index)
        (reversalCycleDirection walk pivot index) := by
  apply scaledVertexEmbedding_injective
  exact reversalCyclePoint_cyclicSucc startEdge walk pivot closing index

lemma cycleVertex_cyclicPred {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (index : Fin (reversalCycleSize pivot + 1)) :
    cycleVertex startEdge walk pivot (cyclicPred index) =
      step (cycleVertex startEdge walk pivot index)
        (reversalCycleDirection walk pivot (cyclicPred index)) := by
  have previous_step := cycleVertex_cyclicSucc startEdge walk pivot closing (cyclicPred index)
  rw [cyclicSucc_cyclicPred] at previous_step
  rw [previous_step]
  exact (step_same_direction _ _).symm

lemma cycleDirections_at_vertex_ne {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (index : Fin (reversalCycleSize pivot + 1)) :
    reversalCycleDirection walk pivot index ≠
      reversalCycleDirection walk pivot (cyclicPred index) := by
  intro directions_eq
  have next_eq_previous :
      cycleVertex startEdge walk pivot (cyclicSucc index) =
        cycleVertex startEdge walk pivot (cyclicPred index) := by
    rw [cycleVertex_cyclicSucc startEdge walk pivot closing,
      cycleVertex_cyclicPred startEdge walk pivot closing, directions_eq]
  have indices_eq := reversalCyclePoint_injective walkValid
    (congrArg scaledVertexEmbedding next_eq_previous)
  apply cyclicSucc_sq_ne_self
    (reversalCycleSize_ge_two startEdge walk pivot closing walkValid) (cyclicPred index)
  rw [cyclicSucc_cyclicPred, indices_eq]

theorem exists_cycle_lexicographic_support {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    ∃ support : Fin (reversalCycleSize pivot + 1),
      (∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
        axialCoordinate (cycleVertex startEdge walk pivot support)) ∧
      (∀ index,
        axialCoordinate (cycleVertex startEdge walk pivot index) =
            axialCoordinate (cycleVertex startEdge walk pivot support) →
          alongCoordinate (cycleVertex startEdge walk pivot support) ≤
            alongCoordinate (cycleVertex startEdge walk pivot index)) := by
  let axial := fun index : Fin (reversalCycleSize pivot + 1) =>
    axialCoordinate (cycleVertex startEdge walk pivot index)
  obtain ⟨maximum, _, maximum_spec⟩ := Finset.exists_max_image
    Finset.univ axial Finset.univ_nonempty
  let maximal := Finset.univ.filter fun index => axial index = axial maximum
  have maximal_nonempty : maximal.Nonempty := by
    refine ⟨maximum, ?_⟩
    simp [maximal]
  let along := fun index : Fin (reversalCycleSize pivot + 1) =>
    alongCoordinate (cycleVertex startEdge walk pivot index)
  obtain ⟨support, support_mem, support_spec⟩ := Finset.exists_min_image
    maximal along maximal_nonempty
  refine ⟨support, ?_, ?_⟩
  · intro index
    exact maximum_spec index (Finset.mem_univ index) |>.trans_eq
      ((Finset.mem_filter.mp support_mem).2.symm)
  · intro index axial_eq
    apply support_spec index
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ index, axial_eq.trans (Finset.mem_filter.mp support_mem).2⟩

lemma direction_zero_of_ne_one {left right : Fin 3}
    (left_ne_right : left ≠ right) (left_ne_one : left ≠ 1)
    (right_ne_one : right ≠ 1) : left = 0 ∨ right = 0 := by
  fin_cases left <;> fin_cases right <;> simp_all

lemma direction_zero_of_ne_two {left right : Fin 3}
    (left_ne_right : left ≠ right) (left_ne_two : left ≠ 2)
    (right_ne_two : right ≠ 2) : left = 0 ∨ right = 0 := by
  fin_cases left <;> fin_cases right <;> simp_all

lemma maximal_outgoing_ne_two {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (support : Fin (reversalCycleSize pivot + 1))
    (maximal : ∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
      axialCoordinate (cycleVertex startEdge walk pivot support))
    (side_false : (cycleVertex startEdge walk pivot support).side = false) :
    reversalCycleDirection walk pivot support ≠ 2 := by
  intro direction_eq
  have successor_max := maximal (cyclicSucc support)
  rw [cycleVertex_cyclicSucc startEdge walk pivot closing support, direction_eq] at successor_max
  have step_coordinates := axialCoordinate_step_false
    (cycleVertex startEdge walk pivot support) side_false
  omega

lemma maximal_incoming_ne_two {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (support : Fin (reversalCycleSize pivot + 1))
    (maximal : ∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
      axialCoordinate (cycleVertex startEdge walk pivot support))
    (side_false : (cycleVertex startEdge walk pivot support).side = false) :
    reversalCycleDirection walk pivot (cyclicPred support) ≠ 2 := by
  intro direction_eq
  have predecessor_max := maximal (cyclicPred support)
  rw [cycleVertex_cyclicPred startEdge walk pivot closing support, direction_eq] at predecessor_max
  have step_coordinates := axialCoordinate_step_false
    (cycleVertex startEdge walk pivot support) side_false
  omega

lemma maximal_outgoing_ne_one {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (support : Fin (reversalCycleSize pivot + 1))
    (maximal : ∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
      axialCoordinate (cycleVertex startEdge walk pivot support))
    (side_true : (cycleVertex startEdge walk pivot support).side = true) :
    reversalCycleDirection walk pivot support ≠ 1 := by
  intro direction_eq
  have successor_max := maximal (cyclicSucc support)
  rw [cycleVertex_cyclicSucc startEdge walk pivot closing support, direction_eq] at successor_max
  have step_coordinates := axialCoordinate_step_true
    (cycleVertex startEdge walk pivot support) side_true
  omega

lemma maximal_incoming_ne_one {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (support : Fin (reversalCycleSize pivot + 1))
    (maximal : ∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
      axialCoordinate (cycleVertex startEdge walk pivot support))
    (side_true : (cycleVertex startEdge walk pivot support).side = true) :
    reversalCycleDirection walk pivot (cyclicPred support) ≠ 1 := by
  intro direction_eq
  have predecessor_max := maximal (cyclicPred support)
  rw [cycleVertex_cyclicPred startEdge walk pivot closing support, direction_eq] at predecessor_max
  have step_coordinates := axialCoordinate_step_true
    (cycleVertex startEdge walk pivot support) side_true
  omega

lemma lexicographic_support_side_false {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (support : Fin (reversalCycleSize pivot + 1))
    (maximal : ∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
      axialCoordinate (cycleVertex startEdge walk pivot support))
    (minimal : ∀ index,
      axialCoordinate (cycleVertex startEdge walk pivot index) =
          axialCoordinate (cycleVertex startEdge walk pivot support) →
        alongCoordinate (cycleVertex startEdge walk pivot support) ≤
          alongCoordinate (cycleVertex startEdge walk pivot index)) :
    (cycleVertex startEdge walk pivot support).side = false := by
  cases side_eq : (cycleVertex startEdge walk pivot support).side
  · rfl
  · exfalso
    have outgoing_ne := maximal_outgoing_ne_one startEdge walk pivot closing support
      maximal side_eq
    have incoming_ne := maximal_incoming_ne_one startEdge walk pivot closing support
      maximal side_eq
    have directions_ne := cycleDirections_at_vertex_ne startEdge walk pivot closing
      walkValid support
    rcases direction_zero_of_ne_one directions_ne outgoing_ne incoming_ne with
      outgoing_zero | incoming_zero
    · have successor_axial := (axialCoordinate_step_true
        (cycleVertex startEdge walk pivot support) side_eq).1
      have successor_min := minimal (cyclicSucc support) (by
        rw [cycleVertex_cyclicSucc startEdge walk pivot closing support, outgoing_zero]
        exact successor_axial)
      rw [cycleVertex_cyclicSucc startEdge walk pivot closing support, outgoing_zero,
        alongCoordinate_step_zero_true _ side_eq] at successor_min
      omega
    · have predecessor_axial := (axialCoordinate_step_true
        (cycleVertex startEdge walk pivot support) side_eq).1
      have predecessor_min := minimal (cyclicPred support) (by
        rw [cycleVertex_cyclicPred startEdge walk pivot closing support, incoming_zero]
        exact predecessor_axial)
      rw [cycleVertex_cyclicPred startEdge walk pivot closing support, incoming_zero,
        alongCoordinate_step_zero_true _ side_eq] at predecessor_min
      omega

lemma lexicographic_support_direction_zero {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (support : Fin (reversalCycleSize pivot + 1))
    (maximal : ∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
      axialCoordinate (cycleVertex startEdge walk pivot support))
    (side_false : (cycleVertex startEdge walk pivot support).side = false) :
    reversalCycleDirection walk pivot support = 0 ∨
      reversalCycleDirection walk pivot (cyclicPred support) = 0 := by
  exact direction_zero_of_ne_two
    (cycleDirections_at_vertex_ne startEdge walk pivot closing walkValid support)
    (maximal_outgoing_ne_two startEdge walk pivot closing support maximal side_false)
    (maximal_incoming_ne_two startEdge walk pivot closing support maximal side_false)

lemma vertex_eq_of_axial_along_eq {left right : HoneycombVertex}
    (axial_eq : axialCoordinate left = axialCoordinate right)
    (along_eq : alongCoordinate left = alongCoordinate right) : left = right := by
  apply scaledVertexEmbedding_injective
  have coordinates := scaledVertexEmbedding_sub_coordinates left right
  have axial_cast := congrArg (fun value : ℤ => (value : ℝ)) axial_eq
  have along_cast := congrArg (fun value : ℤ => (value : ℝ)) along_eq
  have difference_fst :
      (scaledVertexEmbedding left - scaledVertexEmbedding right).1 = 0 := by
    nlinarith [coordinates.1, coordinates.2]
  have difference_snd :
      (scaledVertexEmbedding left - scaledVertexEmbedding right).2 = 0 := by
    nlinarith [coordinates.1, coordinates.2]
  apply Prod.ext
  · exact sub_eq_zero.mp difference_fst
  · exact sub_eq_zero.mp difference_snd

lemma scaledVertexEmbedding_step_zero_false (vertex : HoneycombVertex)
    (side_false : vertex.side = false) :
    scaledVertexEmbedding (step vertex 0) - scaledVertexEmbedding vertex = (1, 1) := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> simp_all [scaledVertexEmbedding, step, boolInt]

lemma forward_multiple_of_same_axial {support point : HoneycombVertex}
    (support_false : support.side = false)
    (axial_eq : axialCoordinate point = axialCoordinate support)
    (along_lt : alongCoordinate support < alongCoordinate point)
    (point_ne_successor : point ≠ step support 0) :
    ∃ scale : ℝ, 1 < scale ∧
      scaledVertexEmbedding point - scaledVertexEmbedding support = scale • (1, 1) := by
  rcases support with ⟨support_x, support_y, support_side⟩
  rcases point with ⟨point_x, point_y, point_side⟩
  cases support_side
  · cases point_side
    · have coordinate_difference : point_y - support_y = point_x - support_x := by
        simp [axialCoordinate] at axial_eq
        omega
      have difference_pos : 0 < point_x - support_x := by
        simp [alongCoordinate, boolInt] at along_lt
        omega
      refine ⟨(3 * (point_x - support_x) : ℤ), ?_, ?_⟩
      · exact_mod_cast (show (1 : ℤ) < 3 * (point_x - support_x) by omega)
      · apply Prod.ext
        · norm_num [scaledVertexEmbedding, boolInt]
          ring
        · have coordinate_cast := congrArg (fun value : ℤ => (value : ℝ))
            coordinate_difference
          norm_num [scaledVertexEmbedding, boolInt]
          push_cast at coordinate_cast ⊢
          linarith
    · have coordinate_difference : point_y - support_y = point_x - support_x := by
        simp [axialCoordinate] at axial_eq
        omega
      have difference_nonneg : 0 ≤ point_x - support_x := by
        simp [alongCoordinate, boolInt] at along_lt
        omega
      have difference_ne_zero : point_x - support_x ≠ 0 := by
        intro difference_zero
        apply point_ne_successor
        have x_eq : point_x = support_x := by omega
        have y_eq : point_y = support_y := by omega
        subst point_x
        subst point_y
        rfl
      refine ⟨(3 * (point_x - support_x) + 1 : ℤ), ?_, ?_⟩
      · exact_mod_cast
          (show (1 : ℤ) < 3 * (point_x - support_x) + 1 by omega)
      · apply Prod.ext
        · norm_num [scaledVertexEmbedding, boolInt]
          ring
        · have coordinate_cast := congrArg (fun value : ℤ => (value : ℝ))
            coordinate_difference
          norm_num [scaledVertexEmbedding, boolInt]
          push_cast at coordinate_cast ⊢
          linarith
  · simp at support_false

lemma lexicographic_forwardWeaklySupported {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (support : Fin (reversalCycleSize pivot + 1))
    (maximal : ∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
      axialCoordinate (cycleVertex startEdge walk pivot support))
    (minimal : ∀ index,
      axialCoordinate (cycleVertex startEdge walk pivot index) =
          axialCoordinate (cycleVertex startEdge walk pivot support) →
        alongCoordinate (cycleVertex startEdge walk pivot support) ≤
          alongCoordinate (cycleVertex startEdge walk pivot index))
    (outgoing_zero : reversalCycleDirection walk pivot support = 0) :
    ForwardWeaklySupported (reversalCyclePoint startEdge walk pivot) support := by
  have support_false := lexicographic_support_side_false startEdge walk pivot closing
    walkValid support maximal minimal
  have edge_vector :
      reversalCyclePoint startEdge walk pivot (cyclicSucc support) -
          reversalCyclePoint startEdge walk pivot support = (1, 1) := by
    change scaledVertexEmbedding (cycleVertex startEdge walk pivot (cyclicSucc support)) -
        scaledVertexEmbedding (cycleVertex startEdge walk pivot support) = _
    rw [cycleVertex_cyclicSucc startEdge walk pivot closing support, outgoing_zero]
    exact scaledVertexEmbedding_step_zero_false _ support_false
  intro index index_ne_support index_ne_successor
  have axial_le := maximal index
  by_cases axial_eq : axialCoordinate (cycleVertex startEdge walk pivot index) =
      axialCoordinate (cycleVertex startEdge walk pivot support)
  · right
    have along_le := minimal index axial_eq
    have along_ne : alongCoordinate (cycleVertex startEdge walk pivot support) ≠
        alongCoordinate (cycleVertex startEdge walk pivot index) := by
      intro along_eq
      apply index_ne_support
      apply reversalCyclePoint_injective walkValid
      apply congrArg scaledVertexEmbedding
      change cycleVertex startEdge walk pivot index =
        cycleVertex startEdge walk pivot support
      exact vertex_eq_of_axial_along_eq axial_eq along_eq.symm
    have along_lt : alongCoordinate (cycleVertex startEdge walk pivot support) <
        alongCoordinate (cycleVertex startEdge walk pivot index) :=
      lt_of_le_of_ne along_le along_ne
    have point_ne_successor : cycleVertex startEdge walk pivot index ≠
        step (cycleVertex startEdge walk pivot support) 0 := by
      intro vertex_eq
      apply index_ne_successor
      apply reversalCyclePoint_injective walkValid
      apply congrArg scaledVertexEmbedding
      change cycleVertex startEdge walk pivot index =
        cycleVertex startEdge walk pivot (cyclicSucc support)
      rw [cycleVertex_cyclicSucc startEdge walk pivot closing support, outgoing_zero]
      exact vertex_eq
    obtain ⟨scale, scale_gt, point_eq⟩ := forward_multiple_of_same_axial
      support_false axial_eq along_lt point_ne_successor
    refine ⟨scale, scale_gt, ?_⟩
    rw [edge_vector]
    exact point_eq
  · left
    have axial_lt : axialCoordinate (cycleVertex startEdge walk pivot index) <
        axialCoordinate (cycleVertex startEdge walk pivot support) :=
      lt_of_le_of_ne axial_le axial_eq
    have coordinates := scaledVertexEmbedding_sub_coordinates
      (cycleVertex startEdge walk pivot index)
      (cycleVertex startEdge walk pivot support)
    rw [edge_vector]
    norm_num [cross]
    have coordinate_difference :
        (reversalCyclePoint startEdge walk pivot index -
            reversalCyclePoint startEdge walk pivot support).1 -
          (reversalCyclePoint startEdge walk pivot index -
            reversalCyclePoint startEdge walk pivot support).2 =
        3 * ((axialCoordinate (cycleVertex startEdge walk pivot index) : ℝ) -
          axialCoordinate (cycleVertex startEdge walk pivot support)) := by
      exact coordinates.1
    simp only [Prod.fst_sub, Prod.snd_sub] at coordinate_difference
    have axial_cast :
        (axialCoordinate (cycleVertex startEdge walk pivot index) : ℝ) <
          axialCoordinate (cycleVertex startEdge walk pivot support) := by
      exact_mod_cast axial_lt
    nlinarith

theorem exists_lexicographic_direction_zero {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    ∃ support : Fin (reversalCycleSize pivot + 1),
      (∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
        axialCoordinate (cycleVertex startEdge walk pivot support)) ∧
      (∀ index,
        axialCoordinate (cycleVertex startEdge walk pivot index) =
            axialCoordinate (cycleVertex startEdge walk pivot support) →
          alongCoordinate (cycleVertex startEdge walk pivot support) ≤
            alongCoordinate (cycleVertex startEdge walk pivot index)) ∧
      (cycleVertex startEdge walk pivot support).side = false ∧
      (reversalCycleDirection walk pivot support = 0 ∨
        reversalCycleDirection walk pivot (cyclicPred support) = 0) := by
  obtain ⟨support, maximal, minimal⟩ :=
    exists_cycle_lexicographic_support startEdge walk pivot
  have side_false := lexicographic_support_side_false startEdge walk pivot closing
    walkValid support maximal minimal
  exact ⟨support, maximal, minimal, side_false,
    lexicographic_support_direction_zero startEdge walk pivot closing walkValid
      support maximal side_false⟩

theorem positive_cycle_rotation_of_lexicographic_support {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (support : Fin (reversalCycleSize pivot + 1))
    (maximal : ∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
      axialCoordinate (cycleVertex startEdge walk pivot support))
    (minimal : ∀ index,
      axialCoordinate (cycleVertex startEdge walk pivot index) =
          axialCoordinate (cycleVertex startEdge walk pivot support) →
        alongCoordinate (cycleVertex startEdge walk pivot support) ≤
          alongCoordinate (cycleVertex startEdge walk pivot index))
    (outgoing_zero : reversalCycleDirection walk pivot support = 0) :
    cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) = 12 := by
  apply forwardWeaklySupported_polygon_cyclicHeadingTurnCount_of_size_ge_two
    (reversalCycleSize_ge_two startEdge walk pivot closing walkValid)
    (reversalCyclePoint startEdge walk pivot)
    (reversalCycleHeadingCode startEdge walk pivot)
    support
    (reversalCycle_heading_realized startEdge walk pivot closing)
    (reversalCycle_simple closing walkValid)
  exact lexicographic_forwardWeaklySupported startEdge walk pivot closing walkValid
    support maximal minimal outgoing_zero

lemma neg_cyclicSucc_eq_cyclicPred_neg {size : ℕ} (index : Fin (size + 1)) :
    -(cyclicSucc index) = cyclicPred (-index) := by
  apply (finRotate (size + 1)).injective
  rw [← cyclicSucc_eq_finRotate, ← cyclicSucc_eq_finRotate]
  rw [cyclicSucc_cyclicPred]
  simp [cyclicSucc_eq_finRotate, finRotate_apply, neg_add_rev]

lemma reverseLoopVertexIndex_reversalCycleVertexIndex {n : ℕ} (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) :
    reverseLoopVertexIndex pivot (reversalCycleVertexIndex pivot index) =
      reversalCycleVertexIndex pivot (-index) := by
  apply Fin.ext
  by_cases index_zero : index = 0
  · subst index
    simp [reverseLoopVertexIndex, reversalCycleVertexIndex]
  · have index_pos : 0 < index.1 := by
      exact Nat.pos_of_ne_zero (fun value_zero => index_zero (Fin.ext value_zero))
    have index_bound := index.isLt
    simp only [reversalCycleSize] at index_bound
    have pivot_le : pivot.1 ≤ n := pivot.isLt.le
    have cycle_index_gt : pivot.1 < (reversalCycleVertexIndex pivot index).1 := by
      simp only [reversalCycleVertexIndex]
      omega
    simp only [reverseLoopVertexIndex, dif_neg (not_le.mpr cycle_index_gt)]
    simp only [reversalCycleVertexIndex]
    rw [Fin.val_neg, if_neg index_zero]
    simp only [reversalCycleSize]
    omega

lemma cycleVertex_reverseFinalLoop {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (index : Fin (reversalCycleSize pivot + 1)) :
    cycleVertex startEdge (reverseFinalLoop walk pivot) pivot index =
      cycleVertex startEdge walk pivot (-index) := by
  simp only [cycleVertex, reverseFinalLoop_startVertex]
  rw [vertexAtFrom_reverseFinalLoop startEdge walk pivot closing]
  rw [reverseLoopVertexIndex_reversalCycleVertexIndex]

lemma direction_eq_of_step_eq (vertex : HoneycombVertex) {left right : Fin 3}
    (steps_eq : step vertex left = step vertex right) : left = right := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases left <;> fin_cases right <;> cases side <;>
    simp [step] at steps_eq ⊢ <;> omega

lemma reversalCycleDirection_reverseFinalLoop {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (index : Fin (reversalCycleSize pivot + 1)) :
    reversalCycleDirection (reverseFinalLoop walk pivot) pivot index =
      reversalCycleDirection walk pivot (cyclicPred (-index)) := by
  have reverseClosing := reverseFinalLoop_closesAt startEdge walk pivot closing
  have reverseStep := cycleVertex_cyclicSucc startEdge (reverseFinalLoop walk pivot) pivot
    reverseClosing index
  rw [cycleVertex_reverseFinalLoop startEdge walk pivot closing index,
    cycleVertex_reverseFinalLoop startEdge walk pivot closing (cyclicSucc index),
    neg_cyclicSucc_eq_cyclicPred_neg] at reverseStep
  have originalStep := cycleVertex_cyclicPred startEdge walk pivot closing (-index)
  apply direction_eq_of_step_eq (cycleVertex startEdge walk pivot (-index))
  exact reverseStep.symm.trans originalStep

lemma incoming_zero_becomes_reversed_outgoing_zero {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (support : Fin (reversalCycleSize pivot + 1))
    (incoming_zero : reversalCycleDirection walk pivot (cyclicPred support) = 0) :
    reversalCycleDirection (reverseFinalLoop walk pivot) pivot (-support) = 0 := by
  rw [reversalCycleDirection_reverseFinalLoop startEdge walk pivot closing]
  simpa using incoming_zero

lemma reversed_lexicographic_maximal {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (support : Fin (reversalCycleSize pivot + 1))
    (maximal : ∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
      axialCoordinate (cycleVertex startEdge walk pivot support)) :
    ∀ index,
      axialCoordinate (cycleVertex startEdge (reverseFinalLoop walk pivot) pivot index) ≤
        axialCoordinate
          (cycleVertex startEdge (reverseFinalLoop walk pivot) pivot (-support)) := by
  intro index
  rw [cycleVertex_reverseFinalLoop startEdge walk pivot closing,
    cycleVertex_reverseFinalLoop startEdge walk pivot closing]
  simpa using maximal (-index)

lemma reversed_lexicographic_minimal {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (support : Fin (reversalCycleSize pivot + 1))
    (minimal : ∀ index,
      axialCoordinate (cycleVertex startEdge walk pivot index) =
          axialCoordinate (cycleVertex startEdge walk pivot support) →
        alongCoordinate (cycleVertex startEdge walk pivot support) ≤
          alongCoordinate (cycleVertex startEdge walk pivot index)) :
    ∀ index,
      axialCoordinate (cycleVertex startEdge (reverseFinalLoop walk pivot) pivot index) =
          axialCoordinate
            (cycleVertex startEdge (reverseFinalLoop walk pivot) pivot (-support)) →
        alongCoordinate
            (cycleVertex startEdge (reverseFinalLoop walk pivot) pivot (-support)) ≤
          alongCoordinate
            (cycleVertex startEdge (reverseFinalLoop walk pivot) pivot index) := by
  intro index axial_eq
  rw [cycleVertex_reverseFinalLoop startEdge walk pivot closing,
    cycleVertex_reverseFinalLoop startEdge walk pivot closing] at axial_eq ⊢
  rw [neg_neg support] at axial_eq ⊢
  exact minimal (-index) axial_eq

lemma reversalPrefix_reverseFinalLoop {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    reversalPrefix startEdge (reverseFinalLoop walk pivot) pivot =
      reversalPrefix startEdge walk pivot := by
  simp only [reversalPrefix, ofFn_reverseFinalLoop]
  rw [take_reverseLoopTail (by simp)]

lemma reversalCore_reverseFinalLoop {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    reversalCore (reverseFinalLoop walk pivot) pivot =
      (reversalCore walk pivot).reverse := by
  apply List.append_cancel_left (as := reversalPrefix startEdge walk pivot)
  rw [← reversalPrefix_reverseFinalLoop startEdge walk pivot]
  rw [reversalPrefix_append_core]
  rw [reversalPrefix_reverseFinalLoop startEdge walk pivot]
  rw [reversalPrefix_append_reverseCore]

lemma directionTurnCount_reverse (directions : List (Fin 3)) :
    directionTurnCount directions.reverse = -directionTurnCount directions := by
  have winding_reverse := directionWinding_reverse directions
  rw [directionWinding_eq_turnCount_mul, directionWinding_eq_turnCount_mul] at winding_reverse
  have cast_eq : (directionTurnCount directions.reverse : ℝ) =
      -(directionTurnCount directions : ℝ) := by
    nlinarith [Real.pi_pos]
  exact_mod_cast cast_eq

lemma turnSign_swap (incoming outgoing : Fin 3) :
    turnSign outgoing incoming = -turnSign incoming outgoing := by
  fin_cases incoming <;> fin_cases outgoing <;> norm_num [turnSign]

lemma reverseFinalLoop_direction_pivot {n : ℕ} (walk : MidEdgeWalkData n)
    (pivot : Fin n) :
    (reverseFinalLoop walk pivot).directions pivot = walk.endDirection := by
  exact reverseLoopDirections_pivot walk.directions pivot walk.endDirection

lemma reversalCycleHeadingTurnCount_reverseFinalLoop {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    cyclicHeadingTurnCount
        (reversalCycleHeadingCode startEdge (reverseFinalLoop walk pivot) pivot) =
      -cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) := by
  have originalCount := reversalCycle_cyclicHeadingTurnCount_eq_core closing walkValid
  have reverseCount := reversalCycle_cyclicHeadingTurnCount_eq_core
    (reverseFinalLoop_closesAt startEdge walk pivot closing)
    (reverseFinalLoop_valid startEdge walk pivot closing walkValid)
  rw [reversalCore_reverseFinalLoop startEdge walk pivot,
    directionTurnCount_reverse, reverseFinalLoop_endDirection,
    reverseFinalLoop_direction_pivot, turnSign_swap] at reverseCount
  omega

theorem negative_cycle_rotation_of_lexicographic_support {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (support : Fin (reversalCycleSize pivot + 1))
    (maximal : ∀ index, axialCoordinate (cycleVertex startEdge walk pivot index) ≤
      axialCoordinate (cycleVertex startEdge walk pivot support))
    (minimal : ∀ index,
      axialCoordinate (cycleVertex startEdge walk pivot index) =
          axialCoordinate (cycleVertex startEdge walk pivot support) →
        alongCoordinate (cycleVertex startEdge walk pivot support) ≤
          alongCoordinate (cycleVertex startEdge walk pivot index))
    (incoming_zero : reversalCycleDirection walk pivot (cyclicPred support) = 0) :
    cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) = -12 := by
  have reverseClosing := reverseFinalLoop_closesAt startEdge walk pivot closing
  have reverseValid := reverseFinalLoop_valid startEdge walk pivot closing walkValid
  have reversePositive := positive_cycle_rotation_of_lexicographic_support startEdge
    (reverseFinalLoop walk pivot) pivot reverseClosing reverseValid (-support)
    (reversed_lexicographic_maximal startEdge walk pivot closing support maximal)
    (reversed_lexicographic_minimal startEdge walk pivot closing support minimal)
    (incoming_zero_becomes_reversed_outgoing_zero startEdge walk pivot closing support
      incoming_zero)
  have countReversal := reversalCycleHeadingTurnCount_reverseFinalLoop startEdge walk pivot
    closing walkValid
  omega

theorem exists_signed_cycle_rotation {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) = 12 ∨
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) = -12 := by
  obtain ⟨support, maximal, minimal, _, outgoing_zero | incoming_zero⟩ :=
    exists_lexicographic_direction_zero startEdge walk pivot closing walkValid
  · left
    exact positive_cycle_rotation_of_lexicographic_support startEdge walk pivot closing walkValid
      support maximal minimal outgoing_zero
  · right
    exact negative_cycle_rotation_of_lexicographic_support startEdge walk pivot closing walkValid
      support maximal minimal incoming_zero

end Submission.HoneycombCycleSupport
