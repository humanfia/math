import Submission.HoneycombCycleSupport
import Submission.LocalPair

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.PolygonWinding

open Submission.MidEdge Submission.Observable Submission.Strip Submission.StripTopology
  Submission.EmbeddedArc Submission.MixedContour Submission.PolygonRotation
  Submission.LoopReversal Submission.CycleTopology Submission.LoopWinding
  Submission.LocalPartition Submission.WalkOperations Submission.BoundaryWinding
  Submission.WeakPolygonRotation Submission.LocalCancellation Submission.LocalPair
  Submission.LocalBijection

noncomputable def pointTurnSum {size : ℕ} (points : Fin (size + 1) → ℝ × ℝ)
    (point : ℝ × ℝ) : ℝ :=
  ∑ index, principalTurn (points index - point) (points (cyclicSucc index) - point)

lemma pointTurnSum_eq_of_segment_disjoint {size : ℕ}
    (points : Fin (size + 1) → ℝ × ℝ) {left right : ℝ × ℝ}
    (disjoint : ∀ index,
      Disjoint (segment ℝ left right)
        (segment ℝ (points index) (points (cyclicSucc index)))) :
    pointTurnSum points left = pointTurnSum points right := by
  have squareSum := Finset.sum_congr rfl fun index (_ : index ∈ Finset.univ) =>
    disjoint_segment_turn_square (disjoint index)
  simp only [Finset.sum_add_distrib] at squareSum
  have rotated :
      (∑ index, principalTurn (points (cyclicSucc index) - left)
        (points (cyclicSucc index) - right)) =
        ∑ index, principalTurn (points index - left) (points index - right) := by
    simp_rw [cyclicSucc_eq_finRotate]
    exact Equiv.sum_comp (finRotate (size + 1))
      (fun index => principalTurn (points index - left) (points index - right))
  rw [rotated] at squareSum
  unfold pointTurnSum
  linarith

lemma pointTurnSum_eq_zero_of_openHalfPlane {size : ℕ}
    (points : Fin (size + 1) → ℝ × ℝ) (point base : ℝ × ℝ)
    (sameSide : ∀ index, 0 < cross base (points index - point)) :
    pointTurnSum points point = 0 := by
  have turnEq (index : Fin (size + 1)) :
      principalTurn (points index - point) (points (cyclicSucc index) - point) =
        principalTurn base (points (cyclicSucc index) - point) -
          principalTurn base (points index - point) := by
    exact principalTurn_same_openHalfPlane (Or.inl rfl)
      (by simpa using sameSide index) (by simpa using sameSide (cyclicSucc index))
  unfold pointTurnSum
  simp_rw [turnEq, Finset.sum_sub_distrib]
  have rotated :
      (∑ index, principalTurn base (points (cyclicSucc index) - point)) =
        ∑ index, principalTurn base (points index - point) := by
    simp_rw [cyclicSucc_eq_finRotate]
    exact Equiv.sum_comp (finRotate (size + 1))
      (fun index => principalTurn base (points index - point))
  rw [rotated, sub_self]

lemma pointTurnSum_eq_first_fan_add_endpoint_turns {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (point : ℝ × ℝ)
    (internalDisjoint : ∀ j, j < size + 1 →
      Disjoint (segment ℝ point (cyclicNatPoint points 0))
        (segment ℝ (cyclicNatPoint points (j + 1))
          (cyclicNatPoint points (j + 2))))
    (firstZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (cyclicNatPoint points 0 - point)
      (cyclicNatPoint points 1 - cyclicNatPoint points 0))
    (lastZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (cyclicNatPoint points (size + 2) - cyclicNatPoint points 0)
      (cyclicNatPoint points 0 - point)) :
    pointTurnSum points point =
      principalTurn
          (cyclicNatPoint points 0 - point)
          (cyclicNatPoint points 1 - cyclicNatPoint points 0) +
        (∑ j ∈ Finset.range (size + 1),
          principalTurn
            (cyclicNatPoint points (j + 1) - cyclicNatPoint points 0)
            (cyclicNatPoint points (j + 2) - cyclicNatPoint points 0)) +
        principalTurn
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points 0)
          (cyclicNatPoint points 0 - point) := by
  let crossTurn (j : ℕ) :=
    principalTurn
      (cyclicNatPoint points (j + 1) - point)
      (cyclicNatPoint points (j + 1) - cyclicNatPoint points 0)
  have square (j : ℕ) (j_mem : j ∈ Finset.range (size + 1)) :
      principalTurn
          (cyclicNatPoint points (j + 1) - point)
          (cyclicNatPoint points (j + 2) - point) -
        principalTurn
          (cyclicNatPoint points (j + 1) - cyclicNatPoint points 0)
          (cyclicNatPoint points (j + 2) - cyclicNatPoint points 0) =
      crossTurn j - crossTurn (j + 1) := by
    have j_lt : j < size + 1 := Finset.mem_range.mp j_mem
    have squareIdentity := disjoint_segment_turn_square (internalDisjoint j j_lt)
    dsimp only [crossTurn]
    linarith
  have summed := Finset.sum_congr rfl square
  simp only [Finset.sum_sub_distrib] at summed
  have telescoped := Finset.sum_range_sub' crossTurn (size + 1)
  simp only [Finset.sum_sub_distrib] at telescoped
  rw [telescoped] at summed
  dsimp only [crossTurn] at summed
  simp only [zero_add] at summed
  have firstSum :
      (cyclicNatPoint points 0 - point) +
          (cyclicNatPoint points 1 - cyclicNatPoint points 0) =
        cyclicNatPoint points 1 - point := by abel
  have lastSum :
      (cyclicNatPoint points (size + 2) - cyclicNatPoint points 0) +
          (cyclicNatPoint points 0 - point) =
        cyclicNatPoint points (size + 2) - point := by abel
  have firstSplit := principalTurn_triangle_split firstZero
  have lastSplit := principalTurn_triangle_split lastZero
  rw [firstSum] at firstSplit
  rw [lastSum] at lastSplit
  have lastAntisymm := principalTurn_antisymm_of_zero_not_mem_segment
    (zero_not_mem_segment_left_add lastZero)
  rw [lastSum] at lastAntisymm
  have pointDecomposition :
      pointTurnSum points point =
        principalTurn
            (cyclicNatPoint points 0 - point)
            (cyclicNatPoint points 1 - point) +
          (∑ j ∈ Finset.range (size + 1),
            principalTurn
              (cyclicNatPoint points (j + 1) - point)
              (cyclicNatPoint points (j + 2) - point)) +
          principalTurn
            (cyclicNatPoint points (size + 2) - point)
            (cyclicNatPoint points 0 - point) := by
    unfold pointTurnSum
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    rw [Finset.sum_fin_eq_sum_range]
    simp only [add_assoc]
    apply congrArg₂ (· + ·)
    · rw [cyclicNatPoint_eq_of_lt (index := 0) points (by omega),
        cyclicNatPoint_eq_of_lt (index := 1) points (by omega)]
      have zeroSucc : cyclicSucc (0 : Fin (size + 3)) = ⟨1, by omega⟩ := by
        apply Fin.ext
        simp [cyclicSucc]
      rw [zeroSucc]
      congr 2
    · apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j j_mem
        have j_lt : j < size + 1 := Finset.mem_range.mp j_mem
        simp only [dif_pos j_lt]
        rw [cyclicNatPoint_eq_of_lt (index := j + 1) points (by omega),
          cyclicNatPoint_eq_of_lt (index := j + 2) points (by omega)]
        have middleSucc :
            cyclicSucc ((⟨j, by omega⟩ : Fin (size + 1)).castSucc.succ) =
              (⟨j + 2, by omega⟩ : Fin (size + 3)) := by
          rw [cyclicSucc_eq_next
            (index := (⟨j, by omega⟩ : Fin (size + 1)).castSucc.succ) (by simp; omega)]
          apply Fin.ext
          simp
        rw [middleSucc]
        congr 2
      · rw [cyclicNatPoint_eq_of_lt (index := size + 2) points (by omega),
          cyclicNatPoint_eq_of_lt (index := 0) points (by omega)]
        have lastIndexEq : (Fin.last (size + 1)).succ =
            (Fin.last (size + 2) : Fin (size + 3)) := by
          apply Fin.ext
          simp [Fin.last]
        rw [lastIndexEq, cyclicSucc_last]
        congr 2
  rw [pointDecomposition]
  linarith

lemma two_mul_pointTurnSum_eq_polygon_sum_add_endpoint_turns {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (point : ℝ × ℝ)
    (simple : CyclicSegmentSimple points)
    (internalDisjoint : ∀ j, j < size + 1 →
      Disjoint (segment ℝ point (cyclicNatPoint points 0))
        (segment ℝ (cyclicNatPoint points (j + 1))
          (cyclicNatPoint points (j + 2))))
    (firstZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (cyclicNatPoint points 0 - point)
      (cyclicNatPoint points 1 - cyclicNatPoint points 0))
    (lastZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (cyclicNatPoint points (size + 2) - cyclicNatPoint points 0)
      (cyclicNatPoint points 0 - point)) :
    2 * pointTurnSum points point =
      (∑ index, principalTurn (polygonEdge points index)
          (polygonEdge points (cyclicSucc index))) -
        2 * principalTurn
          (cyclicNatPoint points 0 - cyclicNatPoint points (size + 2))
          (cyclicNatPoint points 1 - cyclicNatPoint points 0) +
        2 * principalTurn
          (cyclicNatPoint points 0 - point)
          (cyclicNatPoint points 1 - cyclicNatPoint points 0) +
        2 * principalTurn
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points 0)
          (cyclicNatPoint points 0 - point) := by
  have pointFormula := pointTurnSum_eq_first_fan_add_endpoint_turns
    points point internalDisjoint firstZero lastZero
  have polygonFormula := polygon_principalTurn_sum_eq_two_mul_first_fan points simple
  linarith

lemma two_mul_pointTurnSum_eq_polygon_sum_add_endpoint_turns_of_size_ge_two
    {cycleSize : ℕ} (points : Fin (cycleSize + 1) → ℝ × ℝ) (point : ℝ × ℝ)
    (size_ge : 2 ≤ cycleSize) (simple : CyclicSegmentSimple points)
    (internalDisjoint : ∀ index : Fin (cycleSize + 1),
      0 < index.1 → index.1 < cycleSize →
        Disjoint (segment ℝ point (points 0)) (cyclicSegment points index))
    (firstZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (points 0 - point) (points 1 - points 0))
    (lastZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (points (Fin.last cycleSize) - points 0) (points 0 - point)) :
    2 * pointTurnSum points point =
      (∑ index, principalTurn (polygonEdge points index)
          (polygonEdge points (cyclicSucc index))) -
        2 * principalTurn
          (points 0 - points (Fin.last cycleSize)) (points 1 - points 0) +
        2 * principalTurn (points 0 - point) (points 1 - points 0) +
        2 * principalTurn
          (points (Fin.last cycleSize) - points 0) (points 0 - point) := by
  obtain ⟨size, rfl⟩ := Nat.exists_eq_add_of_le' size_ge
  have internal : ∀ j, j < size + 1 →
      Disjoint (segment ℝ point (cyclicNatPoint points 0))
        (segment ℝ (cyclicNatPoint points (j + 1))
          (cyclicNatPoint points (j + 2))) := by
    intro j j_lt
    let index : Fin (size + 3) := ⟨j + 1, by omega⟩
    have disjoint := internalDisjoint index (by simp [index]) (by simp [index]; omega)
    have succ_eq : cyclicSucc index = ⟨j + 2, by omega⟩ := by
      exact cyclicSucc_eq_next (index := index) (by simp [index]; omega)
    rw [cyclicNatPoint_eq_of_lt (index := 0) points (by omega),
      cyclicNatPoint_eq_of_lt (index := j + 1) points (by omega),
      cyclicNatPoint_eq_of_lt (index := j + 2) points (by omega)]
    simpa [cyclicSegment, succ_eq] using disjoint
  have formula := two_mul_pointTurnSum_eq_polygon_sum_add_endpoint_turns
    points point simple internal
    (by simpa [cyclicNatPoint] using firstZero)
    (by simpa [cyclicNatPoint, Fin.last] using lastZero)
  simpa [cyclicNatPoint, Fin.last] using formula

lemma headingVector_honeycomb_not_side (side : Bool) (direction : Fin 3) :
    headingVector (honeycombHeadingCode (!side) direction) =
      -(headingVector (honeycombHeadingCode side direction)) := by
  fin_cases direction <;> cases side <;>
    norm_num [headingVector, honeycombHeadingCode]

lemma incoming_next_cross_ne (side : Bool) (incoming : Fin 3) :
    cross ((2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!side) incoming))
      (headingVector (honeycombHeadingCode side (nextDirection incoming))) ≠ 0 := by
  fin_cases incoming <;> cases side <;>
    norm_num [cross, headingVector, honeycombHeadingCode, nextDirection]

lemma previous_incoming_cross_ne (side : Bool) (incoming : Fin 3) :
    cross (headingVector (honeycombHeadingCode side (previousDirection incoming)))
      ((2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!side) incoming)) ≠ 0 := by
  fin_cases incoming <;> cases side <;>
    norm_num [cross, headingVector, honeycombHeadingCode, previousDirection]

lemma incoming_previous_cross_ne (side : Bool) (incoming : Fin 3) :
    cross ((2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!side) incoming))
      (headingVector (honeycombHeadingCode side (previousDirection incoming))) ≠ 0 := by
  fin_cases incoming <;> cases side <;>
    norm_num [cross, headingVector, honeycombHeadingCode, previousDirection]

lemma next_incoming_cross_ne (side : Bool) (incoming : Fin 3) :
    cross (headingVector (honeycombHeadingCode side (nextDirection incoming)))
      ((2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!side) incoming)) ≠ 0 := by
  fin_cases incoming <;> cases side <;>
    norm_num [cross, headingVector, honeycombHeadingCode, nextDirection]

lemma previous_next_principalTurn (side : Bool) (incoming : Fin 3) :
    principalTurn
      (headingVector (honeycombHeadingCode (!side) (previousDirection incoming)))
      (headingVector (honeycombHeadingCode side (nextDirection incoming))) = Real.pi / 3 := by
  rw [principalTurn_headingVector]
  fin_cases incoming <;> cases side <;>
    norm_num [headingTurn, honeycombHeadingCode, nextDirection, previousDirection] <;> ring

lemma incoming_next_principalTurn (side : Bool) (incoming : Fin 3) :
    principalTurn
      ((2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!side) incoming))
      (headingVector (honeycombHeadingCode side (nextDirection incoming))) = -(Real.pi / 3) := by
  rw [principalTurn_pos_smul_left _ _ (by norm_num)]
  rw [principalTurn_headingVector]
  fin_cases incoming <;> cases side <;>
    norm_num [headingTurn, honeycombHeadingCode, nextDirection] <;> ring

lemma previous_incoming_principalTurn (side : Bool) (incoming : Fin 3) :
    principalTurn
      (headingVector (honeycombHeadingCode side (previousDirection incoming)))
      ((2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!side) incoming)) = -(Real.pi / 3) := by
  rw [principalTurn_pos_smul_right _ _ (by norm_num)]
  rw [principalTurn_headingVector]
  fin_cases incoming <;> cases side <;>
    norm_num [headingTurn, honeycombHeadingCode, previousDirection] <;> ring

lemma next_previous_principalTurn (side : Bool) (incoming : Fin 3) :
    principalTurn
      (headingVector (honeycombHeadingCode (!side) (nextDirection incoming)))
      (headingVector (honeycombHeadingCode side (previousDirection incoming))) = -(Real.pi / 3) := by
  rw [principalTurn_headingVector]
  fin_cases incoming <;> cases side <;>
    norm_num [headingTurn, honeycombHeadingCode, nextDirection, previousDirection] <;> ring

lemma incoming_previous_principalTurn (side : Bool) (incoming : Fin 3) :
    principalTurn
      ((2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!side) incoming))
      (headingVector (honeycombHeadingCode side (previousDirection incoming))) = Real.pi / 3 := by
  rw [principalTurn_pos_smul_left _ _ (by norm_num)]
  rw [principalTurn_headingVector]
  fin_cases incoming <;> cases side <;>
    norm_num [headingTurn, honeycombHeadingCode, previousDirection] <;> ring

lemma next_incoming_principalTurn (side : Bool) (incoming : Fin 3) :
    principalTurn
      (headingVector (honeycombHeadingCode side (nextDirection incoming)))
      ((2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!side) incoming)) = Real.pi / 3 := by
  rw [principalTurn_pos_smul_right _ _ (by norm_num)]
  rw [principalTurn_headingVector]
  fin_cases incoming <;> cases side <;>
    norm_num [headingTurn, honeycombHeadingCode, nextDirection] <;> ring

lemma horizontalCoordinate_eq_scaled_sum (vertex : HoneycombVertex) :
    (horizontalCoordinate vertex : ℝ) =
      (scaledVertexEmbedding vertex).1 + (scaledVertexEmbedding vertex).2 := by
  rcases vertex with ⟨x, y, side⟩
  simp only [horizontalCoordinate, scaledVertexEmbedding]
  push_cast
  ring

lemma finiteStrip_horizontalCoordinate_gt_one {width height : ℕ}
    {vertex : HoneycombVertex} (vertexMem : vertex ∈ (finiteStrip width height).vertices) :
    1 < horizontalCoordinate vertex := by
  have lower := (mem_finiteStrip_iff.mp vertexMem).1.1
  rcases vertex with ⟨x, y, side⟩
  cases side <;>
    simp only [horizontalCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte] at lower ⊢ <;>
    omega

theorem reversalCycle_pointTurnSum_start_eq_zero {n width height : ℕ}
    {walk : MidEdgeWalkData n} {pivot : Fin n}
    (contained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk) :
    pointTurnSum (reversalCyclePoint distinguishedStartEdge walk pivot)
      (scaledEdgeMidpoint distinguishedStartEdge) = 0 := by
  apply pointTurnSum_eq_zero_of_openHalfPlane
    (base := ((1 : ℝ), (-1 : ℝ)))
  intro index
  let vertex := vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
    (reversalCycleVertexIndex pivot index)
  have vertexMem : vertex ∈ (finiteStrip width height).vertices :=
    contained (reversalCycleVertexIndex pivot index)
  have horizontal_gt := finiteStrip_horizontalCoordinate_gt_one vertexMem
  have midpoint_sum :
      (scaledEdgeMidpoint distinguishedStartEdge).1 +
          (scaledEdgeMidpoint distinguishedStartEdge).2 = 1 := by
    norm_num [distinguishedStartEdge, originEdge, scaledEdgeMidpoint,
      HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      scaledVertexEmbedding, boolInt, origin]
  change 0 < cross ((1 : ℝ), (-1 : ℝ))
    (scaledVertexEmbedding vertex - scaledEdgeMidpoint distinguishedStartEdge)
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  have horizontal_cast :
      (horizontalCoordinate vertex : ℝ) =
        (scaledVertexEmbedding vertex).1 + (scaledVertexEmbedding vertex).2 :=
    horizontalCoordinate_eq_scaled_sum vertex
  have horizontal_gt_real : (1 : ℝ) < horizontalCoordinate vertex := by
    exact_mod_cast horizontal_gt
  nlinarith

def prefixArcSegmentIndex {n : ℕ} (pivot : Fin n) : Fin (n + 2) :=
  ⟨pivot.1, by omega⟩

def prefixArcPointIndex {n : ℕ} (pivot : Fin n) : Fin (n + 3) :=
  ⟨pivot.1, by omega⟩

lemma prefixIncomingSupportingEdge_eq_incident {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    walkArcSupportingEdge startEdge walk (prefixArcSegmentIndex pivot) =
      incidentEdge
        (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
        (reversalIncoming startEdge walk pivot) := by
  by_cases pivot_zero : pivot.1 = 0
  · rw [reversalIncoming_eq_start_of_pivot_zero startEdge walk pivot pivot_zero]
    simp [prefixArcSegmentIndex, walkArcSupportingEdge, pivot_zero, vertexAtFrom,
      MidEdgeWalkData.startVertex]
  · have pivot_pos : 0 < pivot.1 := by omega
    let previous : Fin n := ⟨pivot.1 - 1, by omega⟩
    have previous_succ : previous.succ = pivot.castSucc := by
      apply Fin.ext
      simp [previous]
      omega
    rw [reversalIncoming_eq_previous_of_pivot_pos startEdge walk pivot pivot_pos]
    have supporting_eq : walkArcSupportingEdge startEdge walk (prefixArcSegmentIndex pivot) =
        walkInternalEdge startEdge walk previous := by
      simp only [walkArcSupportingEdge]
      split <;> rename_i index_zero
      · simp only [prefixArcSegmentIndex] at index_zero
        exact (pivot_zero index_zero).elim
      split <;> rename_i index_last
      · simp only [prefixArcSegmentIndex] at index_last
        omega
      · congr 2
    rw [supporting_eq, walkInternalEdge, ← previous_succ, vertexAtFrom_succ]
    change incidentEdge
        (vertexAtFrom (walk.startVertex startEdge) walk.directions previous.castSucc)
        (walk.directions previous) =
      incidentEdge
        (step (vertexAtFrom (walk.startVertex startEdge) walk.directions previous.castSucc)
          (walk.directions previous))
        (walk.directions previous)
    exact (incidentEdge_step _ _).symm

noncomputable def prefixIncomingMidpoint {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) : ℝ × ℝ :=
  scaledEdgeMidpoint
    (walkArcSupportingEdge startEdge walk (prefixArcSegmentIndex pivot))

def reversalCycleArcPointIndex {n : ℕ} (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) : Fin (n + 3) :=
  (reversalCycleVertexIndex pivot index).castSucc.succ

@[simp] lemma prefixArcSegmentIndex_value {n : ℕ} (pivot : Fin n) :
    (prefixArcSegmentIndex pivot).1 = pivot.1 :=
  rfl

@[simp] lemma prefixArcPointIndex_value {n : ℕ} (pivot : Fin n) :
    (prefixArcPointIndex pivot).1 = pivot.1 :=
  rfl

@[simp] lemma reversalCycleArcPointIndex_value {n : ℕ} (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) :
    (reversalCycleArcPointIndex pivot index).1 = pivot.1 + index.1 + 1 := by
  simp [reversalCycleArcPointIndex, reversalCycleVertexIndex]

lemma reversalCyclePoint_eq_walkArcPoint {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (index : Fin (reversalCycleSize pivot + 1)) :
    reversalCyclePoint startEdge walk pivot index =
      walkArcPoint startEdge walk (reversalCycleArcPointIndex pivot index) := by
  exact (walkArcPoint_visitedVertex startEdge walk
    (reversalCycleVertexIndex pivot index)).symm

lemma reversalCycle_first_vector {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot) :
    polygonEdge (reversalCyclePoint startEdge walk pivot) 0 =
      headingVector (honeycombHeadingCode
        (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc).side
        (walk.directions pivot)) := by
  rw [polygonEdge, reversalCyclePoint_cyclicSucc startEdge walk pivot closing 0]
  rw [reversalCyclePoint, reversalCycleVertexIndex_zero]
  have size_pos : 0 < reversalCycleSize pivot := by
    simp [reversalCycleSize]
  rw [show reversalCycleDirection walk pivot 0 = walk.directions pivot by
    simp [reversalCycleDirection, size_pos]]
  exact scaledStep_sub_scaledVertex _ _

lemma reversalCycle_closing_vector {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot) :
    polygonEdge (reversalCyclePoint startEdge walk pivot)
        (Fin.last (reversalCycleSize pivot)) =
      headingVector (honeycombHeadingCode (walk.endVertex startEdge).side walk.endDirection) := by
  rw [polygonEdge, cyclicSucc_last]
  simp only [reversalCyclePoint, reversalCycleVertexIndex_zero,
    reversalCycleVertexIndex_last]
  rw [← endVertex_eq_vertexAtFrom_last]
  rw [← closing]
  exact scaledStep_sub_scaledVertex _ _

lemma incomingMidpoint_vector {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    reversalCyclePoint startEdge walk pivot 0 -
        prefixIncomingMidpoint startEdge walk pivot =
      (2 : ℝ)⁻¹ • headingVector
        (honeycombHeadingCode
          (!(vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc).side)
          (reversalIncoming startEdge walk pivot)) := by
  let pivotVertex :=
    vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc
  let incomingEdge := walkArcSupportingEdge startEdge walk (prefixArcSegmentIndex pivot)
  have edge_eq : incomingEdge =
      incidentEdge pivotVertex (reversalIncoming startEdge walk pivot) :=
    prefixIncomingSupportingEdge_eq_incident startEdge walk pivot
  have point_eq : reversalCyclePoint startEdge walk pivot 0 =
      scaledVertexEmbedding pivotVertex := by
    rw [reversalCyclePoint, reversalCycleVertexIndex_zero]
  have midpoint_eq : prefixIncomingMidpoint startEdge walk pivot =
      scaledEdgeMidpoint incomingEdge := by
    rfl
  have displacement := endpoint_sub_scaledEdgeMidpoint incomingEdge pivotVertex.side
  have endpoint_eq : incomingEdge.endpoint pivotVertex.side = pivotVertex := by
    rw [edge_eq, incidentEdge_endpoint_at_vertex_side]
  have direction_eq : incomingEdge.direction = reversalIncoming startEdge walk pivot := by
    rw [edge_eq, incidentEdge_direction]
  rw [endpoint_eq, direction_eq] at displacement
  simpa [point_eq, midpoint_eq, pivotVertex] using displacement

lemma reversalCycle_first_chord_vector {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    reversalCyclePoint startEdge walk pivot 1 - reversalCyclePoint startEdge walk pivot 0 =
      headingVector (honeycombHeadingCode
        (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc).side
        (walk.directions pivot)) := by
  have first := reversalCycle_first_vector startEdge walk pivot closing
  have size_pos : 0 < reversalCycleSize pivot :=
    (reversalCycleSize_ge_two startEdge walk pivot closing walkValid).trans_lt' (by omega)
  rw [polygonEdge, cyclicSucc_eq_next size_pos] at first
  convert first using 1
  congr 2
  apply Fin.ext
  simp
  exact size_pos

lemma reversalCycle_last_chord_vector {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot) :
    reversalCyclePoint startEdge walk pivot (Fin.last (reversalCycleSize pivot)) -
        reversalCyclePoint startEdge walk pivot 0 =
      headingVector (honeycombHeadingCode
        (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc).side
        walk.endDirection) := by
  let pivotVertex :=
    vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc
  have reverseClosing : step pivotVertex walk.endDirection = walk.endVertex startEdge := by
    change step
      (vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc)
      walk.endDirection = walk.endVertex startEdge
    rw [← closing]
    exact step_same_direction _ _
  simp only [reversalCyclePoint]
  rw [reversalCycleVertexIndex_last, reversalCycleVertexIndex_zero,
    ← endVertex_eq_vertexAtFrom_last]
  change scaledVertexEmbedding (walk.endVertex startEdge) -
      scaledVertexEmbedding pivotVertex = _
  rw [← reverseClosing]
  simpa [pivotVertex] using scaledStep_sub_scaledVertex pivotVertex walk.endDirection

lemma prefixArcSegment_disjoint_reversalCycle {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (prefixIndex : Fin (n + 2)) (prefix_lt : prefixIndex.1 < pivot.1)
    (cycleIndex : Fin (reversalCycleSize pivot + 1)) :
    Disjoint (walkArcSegment startEdge walk prefixIndex)
      (cyclicSegment (reversalCyclePoint startEdge walk pivot) cycleIndex) := by
  rw [Set.disjoint_left]
  intro point pointPrefix pointCycle
  have supportingIndices_ne : walkArcSupportingIndex prefixIndex ≠
      reversalCycleSupportingIndex pivot cycleIndex := by
    intro indices_eq
    have values_eq := congrArg walkSupportingEdgeIndexValue indices_eq
    rw [walkArcSupportingIndex_value, reversalCycleSupportingIndex_value] at values_eq
    omega
  have pointPrefixSupport : point ∈ supportingEdgeSegment
      (walkSupportingEdge startEdge walk (walkArcSupportingIndex prefixIndex)) := by
    rw [← walkArcSupportingEdge_eq_walkSupportingEdge]
    exact walkArcSegment_subset_supportingEdge startEdge walk prefixIndex pointPrefix
  have pointCycleSupport : point ∈ supportingEdgeSegment
      (walkSupportingEdge startEdge walk
        (reversalCycleSupportingIndex pivot cycleIndex)) := by
    rw [← reversalCyclicSegment_eq_supportingEdgeSegment
      startEdge walk pivot closing cycleIndex]
    exact pointCycle
  obtain ⟨prefixAtTrue, _, _, point_eq⟩ := walkSupportingSegments_intersection
    walkValid supportingIndices_ne
    (by simpa [supportingEdgeSegment] using pointPrefixSupport)
    (by simpa [supportingEdgeSegment] using pointCycleSupport)
  let vertex :=
    (walkSupportingEdge startEdge walk (walkArcSupportingIndex prefixIndex)).endpoint
      prefixAtTrue
  have prefixEndpoint := scaledVertex_mem_walkArcSegment_eq_endpoint
    startEdge walk prefixIndex vertex (point_eq ▸ pointPrefix)
  have cycleEndpoint := scaledVertex_mem_reversalCyclicSegment_eq_endpoint
    startEdge walk pivot closing cycleIndex vertex (point_eq ▸ pointCycle)
  have arcInjective := walkArcPoint_injective walkValid
  rcases prefixEndpoint with prefixStart | prefixEnd <;>
    rcases cycleEndpoint with cycleStart | cycleEnd
  · have indices_eq := arcInjective
      (prefixStart.symm.trans (cycleStart.trans
        (reversalCyclePoint_eq_walkArcPoint startEdge walk pivot cycleIndex)))
    have values_eq := congrArg Fin.val indices_eq
    simp only [Fin.val_castSucc] at values_eq
    rw [reversalCycleArcPointIndex_value] at values_eq
    omega
  · have indices_eq := arcInjective
      (prefixStart.symm.trans (cycleEnd.trans
        (reversalCyclePoint_eq_walkArcPoint startEdge walk pivot
          (cyclicSucc cycleIndex))))
    have values_eq := congrArg Fin.val indices_eq
    simp only [Fin.val_castSucc] at values_eq
    rw [reversalCycleArcPointIndex_value] at values_eq
    omega
  · have indices_eq := arcInjective
      (prefixEnd.symm.trans (cycleStart.trans
        (reversalCyclePoint_eq_walkArcPoint startEdge walk pivot cycleIndex)))
    have values_eq := congrArg Fin.val indices_eq
    simp only [Fin.val_succ] at values_eq
    rw [reversalCycleArcPointIndex_value] at values_eq
    omega
  · have indices_eq := arcInjective
      (prefixEnd.symm.trans (cycleEnd.trans
        (reversalCyclePoint_eq_walkArcPoint startEdge walk pivot
          (cyclicSucc cycleIndex))))
    have values_eq := congrArg Fin.val indices_eq
    simp only [Fin.val_succ] at values_eq
    rw [reversalCycleArcPointIndex_value] at values_eq
    omega

theorem reversalCycle_pointTurnSum_prefixPoint_eq_zero {n width height : ℕ}
    {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt distinguishedStartEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (contained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk) :
    pointTurnSum (reversalCyclePoint distinguishedStartEdge walk pivot)
      (walkArcPoint distinguishedStartEdge walk (prefixArcPointIndex pivot)) = 0 := by
  let points := reversalCyclePoint distinguishedStartEdge walk pivot
  have startZero : pointTurnSum points
      (walkArcPoint distinguishedStartEdge walk 0) = 0 := by
    simpa [points] using reversalCycle_pointTurnSum_start_eq_zero
      (walk := walk) (pivot := pivot) contained
  have transported : ∀ (step : ℕ) (step_le : step ≤ pivot.1),
      pointTurnSum points
        (walkArcPoint distinguishedStartEdge walk ⟨step, by omega⟩) = 0 := by
    intro step step_le
    induction step with
    | zero => exact startZero
    | succ step inductionHypothesis =>
        have step_lt : step < pivot.1 := by omega
        let segmentIndex : Fin (n + 2) := ⟨step, by omega⟩
        have moveEq := pointTurnSum_eq_of_segment_disjoint points
          (left := walkArcPoint distinguishedStartEdge walk segmentIndex.castSucc)
          (right := walkArcPoint distinguishedStartEdge walk segmentIndex.succ)
          (fun cycleIndex => by
            simpa [walkArcSegment, cyclicSegment, points] using
              prefixArcSegment_disjoint_reversalCycle closing walkValid
                segmentIndex step_lt cycleIndex)
        have previous := inductionHypothesis (by omega)
        calc
          pointTurnSum points
              (walkArcPoint distinguishedStartEdge walk ⟨step + 1, by omega⟩) =
            pointTurnSum points
              (walkArcPoint distinguishedStartEdge walk segmentIndex.succ) := by
                congr 3
          _ = pointTurnSum points
              (walkArcPoint distinguishedStartEdge walk segmentIndex.castSucc) := moveEq.symm
          _ = 0 := by
            have index_eq : segmentIndex.castSucc = (⟨step, by omega⟩ : Fin (n + 3)) :=
              Fin.ext rfl
            rw [index_eq]
            exact previous
  change pointTurnSum points
    (walkArcPoint distinguishedStartEdge walk (prefixArcPointIndex pivot)) = 0
  have index_eq : prefixArcPointIndex pivot = (⟨pivot.1, by omega⟩ : Fin (n + 3)) :=
    Fin.ext rfl
  rw [index_eq]
  exact transported pivot.1 le_rfl

lemma prefixHalfSegment_disjoint_reversalCycle {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (cycleIndex : Fin (reversalCycleSize pivot + 1)) :
    Disjoint
      (segment ℝ (walkArcPoint startEdge walk (prefixArcPointIndex pivot))
        (prefixIncomingMidpoint startEdge walk pivot))
      (cyclicSegment (reversalCyclePoint startEdge walk pivot) cycleIndex) := by
  rw [Set.disjoint_left]
  intro point pointPrefix pointCycle
  let prefixIndex := prefixArcSegmentIndex pivot
  have supportingIndices_ne : walkArcSupportingIndex prefixIndex ≠
      reversalCycleSupportingIndex pivot cycleIndex := by
    intro indices_eq
    have values_eq := congrArg walkSupportingEdgeIndexValue indices_eq
    rw [walkArcSupportingIndex_value, reversalCycleSupportingIndex_value] at values_eq
    simp only [prefixIndex, prefixArcSegmentIndex_value] at values_eq
    omega
  have pointPrefixSupport : point ∈ supportingEdgeSegment
      (walkSupportingEdge startEdge walk (walkArcSupportingIndex prefixIndex)) := by
    rw [← walkArcSupportingEdge_eq_walkSupportingEdge]
    apply (convex_segment _ _).segment_subset
      (walkArcSegment_endpoints_mem_supportingEdge startEdge walk prefixIndex).1
      (scaledEdgeMidpoint_mem_supportingEdgeSegment
        (walkArcSupportingEdge startEdge walk prefixIndex))
    have index_eq : prefixIndex.castSucc = prefixArcPointIndex pivot := Fin.ext rfl
    rw [index_eq]
    simpa [prefixIndex, prefixIncomingMidpoint] using pointPrefix
  have pointCycleSupport : point ∈ supportingEdgeSegment
      (walkSupportingEdge startEdge walk
        (reversalCycleSupportingIndex pivot cycleIndex)) := by
    rw [← reversalCyclicSegment_eq_supportingEdgeSegment
      startEdge walk pivot closing cycleIndex]
    exact pointCycle
  obtain ⟨prefixAtTrue, _, _, point_eq⟩ := walkSupportingSegments_intersection
    walkValid supportingIndices_ne
    (by simpa [supportingEdgeSegment] using pointPrefixSupport)
    (by simpa [supportingEdgeSegment] using pointCycleSupport)
  let vertex :=
    (walkSupportingEdge startEdge walk (walkArcSupportingIndex prefixIndex)).endpoint
      prefixAtTrue
  by_cases pivot_zero : pivot.1 = 0
  · have point_midpoint : point = scaledEdgeMidpoint startEdge := by
      have pointIndex_eq : prefixArcPointIndex pivot = 0 := Fin.ext pivot_zero
      rw [pointIndex_eq, walkArcPoint_zero] at pointPrefix
      simpa [prefixIncomingMidpoint, prefixArcSegmentIndex,
        walkArcSupportingEdge, pivot_zero] using pointPrefix
    exact (scaledEdgeMidpoint_ne_scaledVertexEmbedding startEdge vertex)
      (point_midpoint.symm.trans point_eq)
  · let previous : Fin n := ⟨pivot.1 - 1, by omega⟩
    let previousVertex :=
      vertexAtFrom (walk.startVertex startEdge) walk.directions previous.castSucc
    have supportingEdge_eq : walkArcSupportingEdge startEdge walk prefixIndex =
        walkInternalEdge startEdge walk previous := by
      simp only [walkArcSupportingEdge]
      split <;> rename_i index_zero
      · simp only [prefixIndex, prefixArcSegmentIndex_value] at index_zero
        exact (pivot_zero index_zero).elim
      split <;> rename_i index_last
      · simp only [prefixIndex, prefixArcSegmentIndex_value] at index_last
        omega
      · congr 2
    have prefixPoint_eq :
        walkArcPoint startEdge walk (prefixArcPointIndex pivot) =
          scaledVertexEmbedding previousVertex := by
      have pointIndex_eq : prefixArcPointIndex pivot = previous.castSucc.castSucc.succ := by
        apply Fin.ext
        simp [prefixArcPointIndex, previous]
        omega
      rw [pointIndex_eq, walkArcPoint_visitedVertex]
    have previousEndpoint :
        (walkInternalEdge startEdge walk previous).endpoint previousVertex.side =
          previousVertex := by
      exact walkInternalEdge_start_endpoint startEdge walk previous
    have vertexHalfMem : scaledVertexEmbedding vertex ∈
        segment ℝ
          (scaledEdgeMidpoint (walkInternalEdge startEdge walk previous))
          (scaledVertexEmbedding
            ((walkInternalEdge startEdge walk previous).endpoint previousVertex.side)) := by
      rw [previousEndpoint, segment_symm]
      rw [← prefixPoint_eq, ← supportingEdge_eq]
      change scaledVertexEmbedding vertex ∈
        segment ℝ (walkArcPoint startEdge walk (prefixArcPointIndex pivot))
          (prefixIncomingMidpoint startEdge walk pivot)
      rw [← point_eq]
      exact pointPrefix
    have vertex_eq : vertex = previousVertex := by
      have vertex_eq_endpoint := vertex_eq_endpoint_of_scaled_mem_halfSegment
        (walkInternalEdge startEdge walk previous) previousVertex.side vertex vertexHalfMem
      rwa [previousEndpoint] at vertex_eq_endpoint
    have cycleEndpoint := scaledVertex_mem_reversalCyclicSegment_eq_endpoint
      startEdge walk pivot closing cycleIndex vertex (point_eq ▸ pointCycle)
    have arcInjective := walkArcPoint_injective walkValid
    rcases cycleEndpoint with cycleStart | cycleEnd
    · have points_eq :
          walkArcPoint startEdge walk (prefixArcPointIndex pivot) =
            walkArcPoint startEdge walk (reversalCycleArcPointIndex pivot cycleIndex) := by
        rw [prefixPoint_eq, ← vertex_eq, cycleStart,
          reversalCyclePoint_eq_walkArcPoint]
      have indices_eq := arcInjective points_eq
      have values_eq := congrArg Fin.val indices_eq
      rw [prefixArcPointIndex_value, reversalCycleArcPointIndex_value] at values_eq
      omega
    · have points_eq :
          walkArcPoint startEdge walk (prefixArcPointIndex pivot) =
            walkArcPoint startEdge walk
              (reversalCycleArcPointIndex pivot (cyclicSucc cycleIndex)) := by
        rw [prefixPoint_eq, ← vertex_eq, cycleEnd,
          reversalCyclePoint_eq_walkArcPoint]
      have indices_eq := arcInjective points_eq
      have values_eq := congrArg Fin.val indices_eq
      rw [prefixArcPointIndex_value, reversalCycleArcPointIndex_value] at values_eq
      omega

lemma incomingHalfSegment_disjoint_reversalCycle_internal {n : ℕ}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (cycleIndex : Fin (reversalCycleSize pivot + 1))
    (index_pos : 0 < cycleIndex.1) (index_lt : cycleIndex.1 < reversalCycleSize pivot) :
    Disjoint
      (segment ℝ (prefixIncomingMidpoint startEdge walk pivot)
        (reversalCyclePoint startEdge walk pivot 0))
      (cyclicSegment (reversalCyclePoint startEdge walk pivot) cycleIndex) := by
  rw [Set.disjoint_left]
  intro point pointIncoming pointCycle
  let prefixIndex := prefixArcSegmentIndex pivot
  let pivotVertex :=
    vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc
  let incomingEdge := walkArcSupportingEdge startEdge walk prefixIndex
  have supportingIndices_ne : walkArcSupportingIndex prefixIndex ≠
      reversalCycleSupportingIndex pivot cycleIndex := by
    intro indices_eq
    have values_eq := congrArg walkSupportingEdgeIndexValue indices_eq
    rw [walkArcSupportingIndex_value, reversalCycleSupportingIndex_value] at values_eq
    simp only [prefixIndex, prefixArcSegmentIndex_value] at values_eq
    omega
  have cycleZero_eq : reversalCyclePoint startEdge walk pivot 0 =
      walkArcPoint startEdge walk prefixIndex.succ := by
    rw [reversalCyclePoint_eq_walkArcPoint]
    congr 2
  have pointIncomingSupport : point ∈ supportingEdgeSegment incomingEdge := by
    apply (convex_segment _ _).segment_subset
      (scaledEdgeMidpoint_mem_supportingEdgeSegment incomingEdge)
      (walkArcSegment_endpoints_mem_supportingEdge startEdge walk prefixIndex).2
    simpa [incomingEdge, prefixIncomingMidpoint, prefixIndex, cycleZero_eq] using pointIncoming
  have pointCycleSupport : point ∈ supportingEdgeSegment
      (walkSupportingEdge startEdge walk
        (reversalCycleSupportingIndex pivot cycleIndex)) := by
    rw [← reversalCyclicSegment_eq_supportingEdgeSegment
      startEdge walk pivot closing cycleIndex]
    exact pointCycle
  have incomingEdge_supporting : incomingEdge =
      walkSupportingEdge startEdge walk (walkArcSupportingIndex prefixIndex) := by
    exact walkArcSupportingEdge_eq_walkSupportingEdge startEdge walk prefixIndex
  obtain ⟨incomingAtTrue, _, _, point_eq⟩ := walkSupportingSegments_intersection
    walkValid supportingIndices_ne
    (by rw [← incomingEdge_supporting]; simpa [supportingEdgeSegment] using pointIncomingSupport)
    (by simpa [supportingEdgeSegment] using pointCycleSupport)
  rw [← incomingEdge_supporting] at point_eq
  let vertex := incomingEdge.endpoint incomingAtTrue
  have incomingEdge_eq : incomingEdge =
      incidentEdge pivotVertex (reversalIncoming startEdge walk pivot) := by
    exact prefixIncomingSupportingEdge_eq_incident startEdge walk pivot
  have pivotEndpoint : incomingEdge.endpoint pivotVertex.side = pivotVertex := by
    rw [incomingEdge_eq, incidentEdge_endpoint_at_vertex_side]
  have midpoint_eq : scaledEdgeMidpoint incomingEdge =
      prefixIncomingMidpoint startEdge walk pivot := by
    rfl
  have cycleZero_pivot : reversalCyclePoint startEdge walk pivot 0 =
      scaledVertexEmbedding pivotVertex := by
    rw [reversalCyclePoint, reversalCycleVertexIndex_zero]
  have vertexHalfMem : scaledVertexEmbedding vertex ∈
      segment ℝ (scaledEdgeMidpoint incomingEdge)
        (scaledVertexEmbedding (incomingEdge.endpoint pivotVertex.side)) := by
    rw [pivotEndpoint, midpoint_eq, ← cycleZero_pivot]
    rw [← point_eq]
    exact pointIncoming
  have vertex_eq : vertex = pivotVertex :=
    (vertex_eq_endpoint_of_scaled_mem_halfSegment incomingEdge pivotVertex.side vertex
      vertexHalfMem).trans pivotEndpoint
  have cycleEndpoint := scaledVertex_mem_reversalCyclicSegment_eq_endpoint
    startEdge walk pivot closing cycleIndex vertex (point_eq ▸ pointCycle)
  have pointsInjective := reversalCyclePoint_injective (pivot := pivot) walkValid
  rcases cycleEndpoint with cycleStart | cycleEnd
  · have pointZero_eq : reversalCyclePoint startEdge walk pivot 0 =
        reversalCyclePoint startEdge walk pivot cycleIndex := by
      rw [cycleZero_pivot]
      rw [← vertex_eq, cycleStart]
    have index_zero := congrArg Fin.val (pointsInjective pointZero_eq)
    simp only [Fin.val_zero] at index_zero
    omega
  · have pointZero_eq : reversalCyclePoint startEdge walk pivot 0 =
        reversalCyclePoint startEdge walk pivot (cyclicSucc cycleIndex) := by
      rw [cycleZero_pivot]
      rw [← vertex_eq, cycleEnd]
    have successor_zero := congrArg Fin.val (pointsInjective pointZero_eq)
    rw [cyclicSucc_eq_next index_lt] at successor_zero
    simp only [Fin.val_zero] at successor_zero
    omega

lemma reversalCycle_endpoint_formula {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (firstZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (reversalCyclePoint startEdge walk pivot 0 - prefixIncomingMidpoint startEdge walk pivot)
      (reversalCyclePoint startEdge walk pivot 1 - reversalCyclePoint startEdge walk pivot 0))
    (lastZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (reversalCyclePoint startEdge walk pivot (Fin.last (reversalCycleSize pivot)) -
        reversalCyclePoint startEdge walk pivot 0)
      (reversalCyclePoint startEdge walk pivot 0 - prefixIncomingMidpoint startEdge walk pivot)) :
    2 * pointTurnSum (reversalCyclePoint startEdge walk pivot)
        (prefixIncomingMidpoint startEdge walk pivot) =
      (∑ index, principalTurn
          (polygonEdge (reversalCyclePoint startEdge walk pivot) index)
          (polygonEdge (reversalCyclePoint startEdge walk pivot) (cyclicSucc index))) -
        2 * principalTurn
          (reversalCyclePoint startEdge walk pivot 0 -
            reversalCyclePoint startEdge walk pivot (Fin.last (reversalCycleSize pivot)))
          (reversalCyclePoint startEdge walk pivot 1 -
            reversalCyclePoint startEdge walk pivot 0) +
        2 * principalTurn
          (reversalCyclePoint startEdge walk pivot 0 -
            prefixIncomingMidpoint startEdge walk pivot)
          (reversalCyclePoint startEdge walk pivot 1 -
            reversalCyclePoint startEdge walk pivot 0) +
        2 * principalTurn
          (reversalCyclePoint startEdge walk pivot (Fin.last (reversalCycleSize pivot)) -
            reversalCyclePoint startEdge walk pivot 0)
          (reversalCyclePoint startEdge walk pivot 0 -
            prefixIncomingMidpoint startEdge walk pivot) := by
  apply two_mul_pointTurnSum_eq_polygon_sum_add_endpoint_turns_of_size_ge_two
    (reversalCyclePoint startEdge walk pivot)
    (prefixIncomingMidpoint startEdge walk pivot)
    (reversalCycleSize_ge_two startEdge walk pivot closing walkValid)
    (reversalCycle_simple closing walkValid)
  · intro cycleIndex index_pos index_lt
    exact incomingHalfSegment_disjoint_reversalCycle_internal
      closing walkValid cycleIndex index_pos index_lt
  · exact firstZero
  · exact lastZero


lemma reversalCycle_pointTurnSum_eq_neg_two_pi_of_mismatched_first {n : ℕ}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (firstDirection : walk.directions pivot =
      nextDirection (reversalIncoming startEdge walk pivot))
    (lastDirection : walk.endDirection =
      previousDirection (reversalIncoming startEdge walk pivot))
    (negativeRotation :
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) = -12) :
    pointTurnSum (reversalCyclePoint startEdge walk pivot)
        (prefixIncomingMidpoint startEdge walk pivot) = -(2 * Real.pi) := by
  let pivotVertex :=
    vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc
  let incoming := reversalIncoming startEdge walk pivot
  let points := reversalCyclePoint startEdge walk pivot
  have firstChord : points 1 - points 0 =
      headingVector (honeycombHeadingCode pivotVertex.side (nextDirection incoming)) := by
    simpa [points, pivotVertex, incoming, firstDirection] using
      reversalCycle_first_chord_vector startEdge walk pivot closing walkValid
  have lastChord : points (Fin.last (reversalCycleSize pivot)) - points 0 =
      headingVector (honeycombHeadingCode pivotVertex.side (previousDirection incoming)) := by
    simpa [points, pivotVertex, incoming, lastDirection] using
      reversalCycle_last_chord_vector startEdge walk pivot closing
  have incomingVector : points 0 - prefixIncomingMidpoint startEdge walk pivot =
      (2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!pivotVertex.side) incoming) := by
    simpa [points, pivotVertex, incoming] using incomingMidpoint_vector startEdge walk pivot
  have firstZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (points 0 - prefixIncomingMidpoint startEdge walk pivot) (points 1 - points 0) := by
    apply zero_not_mem_segment_of_cross_ne
    rw [incomingVector, firstChord]
    exact incoming_next_cross_ne pivotVertex.side incoming
  have lastZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (points (Fin.last (reversalCycleSize pivot)) - points 0)
      (points 0 - prefixIncomingMidpoint startEdge walk pivot) := by
    apply zero_not_mem_segment_of_cross_ne
    rw [lastChord, incomingVector]
    exact previous_incoming_cross_ne pivotVertex.side incoming
  have formula := reversalCycle_endpoint_formula closing walkValid firstZero lastZero
  have total := polygonPrincipalTurnSum_eq_headingTurnCount points
    (reversalCycleHeadingCode startEdge walk pivot)
    (reversalCycle_heading_realized startEdge walk pivot closing)
  rw [negativeRotation] at total
  have closingChord : points 0 - points (Fin.last (reversalCycleSize pivot)) =
      headingVector (honeycombHeadingCode (!pivotVertex.side) (previousDirection incoming)) := by
    calc
      points 0 - points (Fin.last (reversalCycleSize pivot)) =
          -(points (Fin.last (reversalCycleSize pivot)) - points 0) := by abel
      _ = -(headingVector
          (honeycombHeadingCode pivotVertex.side (previousDirection incoming))) := by rw [lastChord]
      _ = headingVector
          (honeycombHeadingCode (!pivotVertex.side) (previousDirection incoming)) :=
        (headingVector_honeycomb_not_side pivotVertex.side (previousDirection incoming)).symm
  have localTurn : principalTurn
      (points 0 - points (Fin.last (reversalCycleSize pivot))) (points 1 - points 0) =
      Real.pi / 3 := by
    rw [closingChord, firstChord]
    exact previous_next_principalTurn pivotVertex.side incoming
  have firstRayTurn : principalTurn
      (points 0 - prefixIncomingMidpoint startEdge walk pivot) (points 1 - points 0) =
      -(Real.pi / 3) := by
    rw [incomingVector, firstChord]
    exact incoming_next_principalTurn pivotVertex.side incoming
  have lastRayTurn : principalTurn
      (points (Fin.last (reversalCycleSize pivot)) - points 0)
      (points 0 - prefixIncomingMidpoint startEdge walk pivot) = -(Real.pi / 3) := by
    rw [lastChord, incomingVector]
    exact previous_incoming_principalTurn pivotVertex.side incoming
  dsimp only [points] at formula total
  rw [total, localTurn, firstRayTurn, lastRayTurn] at formula
  nlinarith [Real.pi_pos]


lemma reversalCycle_pointTurnSum_eq_two_pi_of_mismatched_second {n : ℕ}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (firstDirection : walk.directions pivot =
      previousDirection (reversalIncoming startEdge walk pivot))
    (lastDirection : walk.endDirection =
      nextDirection (reversalIncoming startEdge walk pivot))
    (positiveRotation :
      cyclicHeadingTurnCount (reversalCycleHeadingCode startEdge walk pivot) = 12) :
    pointTurnSum (reversalCyclePoint startEdge walk pivot)
        (prefixIncomingMidpoint startEdge walk pivot) = 2 * Real.pi := by
  let pivotVertex :=
    vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc
  let incoming := reversalIncoming startEdge walk pivot
  let points := reversalCyclePoint startEdge walk pivot
  have firstChord : points 1 - points 0 =
      headingVector (honeycombHeadingCode pivotVertex.side (previousDirection incoming)) := by
    simpa [points, pivotVertex, incoming, firstDirection] using
      reversalCycle_first_chord_vector startEdge walk pivot closing walkValid
  have lastChord : points (Fin.last (reversalCycleSize pivot)) - points 0 =
      headingVector (honeycombHeadingCode pivotVertex.side (nextDirection incoming)) := by
    simpa [points, pivotVertex, incoming, lastDirection] using
      reversalCycle_last_chord_vector startEdge walk pivot closing
  have incomingVector : points 0 - prefixIncomingMidpoint startEdge walk pivot =
      (2 : ℝ)⁻¹ • headingVector (honeycombHeadingCode (!pivotVertex.side) incoming) := by
    simpa [points, pivotVertex, incoming] using incomingMidpoint_vector startEdge walk pivot
  have firstZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (points 0 - prefixIncomingMidpoint startEdge walk pivot) (points 1 - points 0) := by
    apply zero_not_mem_segment_of_cross_ne
    rw [incomingVector, firstChord]
    exact incoming_previous_cross_ne pivotVertex.side incoming
  have lastZero : (0 : ℝ × ℝ) ∉ segment ℝ
      (points (Fin.last (reversalCycleSize pivot)) - points 0)
      (points 0 - prefixIncomingMidpoint startEdge walk pivot) := by
    apply zero_not_mem_segment_of_cross_ne
    rw [lastChord, incomingVector]
    exact next_incoming_cross_ne pivotVertex.side incoming
  have formula := reversalCycle_endpoint_formula closing walkValid firstZero lastZero
  have total := polygonPrincipalTurnSum_eq_headingTurnCount points
    (reversalCycleHeadingCode startEdge walk pivot)
    (reversalCycle_heading_realized startEdge walk pivot closing)
  rw [positiveRotation] at total
  have closingChord : points 0 - points (Fin.last (reversalCycleSize pivot)) =
      headingVector (honeycombHeadingCode (!pivotVertex.side) (nextDirection incoming)) := by
    calc
      points 0 - points (Fin.last (reversalCycleSize pivot)) =
          -(points (Fin.last (reversalCycleSize pivot)) - points 0) := by abel
      _ = -(headingVector
          (honeycombHeadingCode pivotVertex.side (nextDirection incoming))) := by rw [lastChord]
      _ = headingVector
          (honeycombHeadingCode (!pivotVertex.side) (nextDirection incoming)) :=
        (headingVector_honeycomb_not_side pivotVertex.side (nextDirection incoming)).symm
  have localTurn : principalTurn
      (points 0 - points (Fin.last (reversalCycleSize pivot))) (points 1 - points 0) =
      -(Real.pi / 3) := by
    rw [closingChord, firstChord]
    exact next_previous_principalTurn pivotVertex.side incoming
  have firstRayTurn : principalTurn
      (points 0 - prefixIncomingMidpoint startEdge walk pivot) (points 1 - points 0) =
      Real.pi / 3 := by
    rw [incomingVector, firstChord]
    exact incoming_previous_principalTurn pivotVertex.side incoming
  have lastRayTurn : principalTurn
      (points (Fin.last (reversalCycleSize pivot)) - points 0)
      (points 0 - prefixIncomingMidpoint startEdge walk pivot) = Real.pi / 3 := by
    rw [lastChord, incomingVector]
    exact next_incoming_principalTurn pivotVertex.side incoming
  dsimp only [points] at formula total
  rw [total, localTurn, firstRayTurn, lastRayTurn] at formula
  nlinarith [Real.pi_pos]


theorem reversalCycle_pointTurnSum_incomingMidpoint_eq_zero {n width height : ℕ}
    {walk : MidEdgeWalkData n} {pivot : Fin n}
    (closing : FinalLoopClosesAt distinguishedStartEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (contained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk) :
    pointTurnSum (reversalCyclePoint distinguishedStartEdge walk pivot)
      (prefixIncomingMidpoint distinguishedStartEdge walk pivot) = 0 := by
  have prefixZero := reversalCycle_pointTurnSum_prefixPoint_eq_zero
    closing walkValid contained
  have moveEq := pointTurnSum_eq_of_segment_disjoint
    (reversalCyclePoint distinguishedStartEdge walk pivot)
    (left := walkArcPoint distinguishedStartEdge walk (prefixArcPointIndex pivot))
    (right := prefixIncomingMidpoint distinguishedStartEdge walk pivot)
    (prefixHalfSegment_disjoint_reversalCycle closing walkValid)
  rw [← moveEq]
  exact prefixZero

theorem finiteStrip_finalLoop_not_mismatched {width height : ℕ}
    (vertex : HoneycombVertex)
    (pair : FinalLoopLocalWalk (finiteStrip width height) distinguishedStartEdge vertex) :
    ¬FinalLoopHasMismatchedOrientation
      (finiteStrip width height) distinguishedStartEdge vertex pair := by
  let pivot := finalLoopPivot (finiteStrip width height) distinguishedStartEdge vertex pair
  let walk := pair.1.2.2.1
  have closing := finalLoopPivot_closesAt
    (finiteStrip width height) distinguishedStartEdge vertex pair
  have walkParts := mem_domainMidEdgeWalksTo_iff.mp pair.1.2.2.2
  have walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk := walkParts.1
  have contained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk :=
    walkParts.2.1
  intro mismatched
  change FinalLoopHasMismatchedOrientation
    (finiteStrip width height) distinguishedStartEdge vertex pair at mismatched
  dsimp only [FinalLoopHasMismatchedOrientation] at mismatched
  have pointZero := reversalCycle_pointTurnSum_incomingMidpoint_eq_zero
    closing walkValid contained
  rcases mismatched with firstMismatch | secondMismatch
  · have pointNegative := reversalCycle_pointTurnSum_eq_neg_two_pi_of_mismatched_first
      closing walkValid firstMismatch.1 firstMismatch.2.1 firstMismatch.2.2
    rw [pointZero] at pointNegative
    nlinarith [Real.pi_pos]
  · have pointPositive := reversalCycle_pointTurnSum_eq_two_pi_of_mismatched_second
      closing walkValid secondMismatch.1 secondMismatch.2.1 secondMismatch.2.2
    rw [pointZero] at pointPositive
    nlinarith [Real.pi_pos]

end Submission.PolygonWinding
