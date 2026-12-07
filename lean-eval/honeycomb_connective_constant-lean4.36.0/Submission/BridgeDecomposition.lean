import Submission.Subcritical

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.BridgeDecomposition

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open Submission.Helpers Submission.MidEdge Submission.Strip Submission.WalkOperations
  Submission.WalkSegments Submission.Subcritical

def prependDirection {n : ℕ} (direction : Fin 3) (directions : Fin n → Fin 3) :
    Fin (n + 1) → Fin 3 :=
  Fin.cases direction directions

theorem ofFn_prependDirection {n : ℕ} (direction : Fin 3)
    (directions : Fin n → Fin 3) :
    List.ofFn (prependDirection direction directions) =
      direction :: List.ofFn directions := by
  rw [List.ofFn_succ]
  congr 1

theorem vertexAtFrom_prepend_zero {n : ℕ} (start : HoneycombVertex)
    (direction : Fin 3) (directions : Fin n → Fin 3) :
    vertexAtFrom start (prependDirection direction directions) 0 = start := by
  simp [vertexAtFrom]

theorem vertexAtFrom_prepend_succ {n : ℕ} (start : HoneycombVertex)
    (direction : Fin 3) (directions : Fin n → Fin 3) (index : Fin (n + 1)) :
    vertexAtFrom start (prependDirection direction directions) index.succ =
      vertexAtFrom (step start direction) directions index := by
  unfold vertexAtFrom
  rw [ofFn_prependDirection]
  simp [endpointFrom]

theorem isSelfAvoiding_prependDirection {n : ℕ} {start : HoneycombVertex}
    {direction : Fin 3} {directions : Fin n → Fin 3}
    (tailSelfAvoiding : IsSelfAvoiding directions)
    (startFresh : ∀ index : Fin (n + 1),
      start ≠ vertexAtFrom (step start direction) directions index) :
    IsSelfAvoiding (prependDirection direction directions) := by
  rw [isSelfAvoiding_iff_injective]
  rw [← injective_vertexAtFrom_iff start]
  intro left right verticesEqual
  induction left using Fin.cases with
  | zero =>
      induction right using Fin.cases with
      | zero => rfl
      | succ right =>
          rw [vertexAtFrom_prepend_zero, vertexAtFrom_prepend_succ] at verticesEqual
          exact (startFresh right verticesEqual).elim
  | succ left =>
      induction right using Fin.cases with
      | zero =>
          rw [vertexAtFrom_prepend_succ, vertexAtFrom_prepend_zero] at verticesEqual
          exact (startFresh left verticesEqual.symm).elim
      | succ right =>
          rw [vertexAtFrom_prepend_succ, vertexAtFrom_prepend_succ] at verticesEqual
          have tailInjective : Function.Injective
              (vertexAtFrom (step start direction) directions) :=
            (injective_vertexAtFrom_iff _ _).2
              ((isSelfAvoiding_iff_injective _).1 tailSelfAvoiding)
          exact congrArg Fin.succ (tailInjective verticesEqual)

def orientedVertex (increasing : Bool) (vertex : HoneycombVertex) : HoneycombVertex :=
  if increasing then vertex else reflect vertex

@[simp]
theorem orientedVertex_step (increasing : Bool) (vertex : HoneycombVertex)
    (direction : Fin 3) :
    orientedVertex increasing (step vertex direction) =
      step (orientedVertex increasing vertex) direction := by
  cases increasing <;> simp [orientedVertex, reflect_step]

theorem horizontalCoordinate_reflect (vertex : HoneycombVertex) :
    horizontalCoordinate (reflect vertex) = 2 - horizontalCoordinate vertex := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> norm_num [reflect, horizontalCoordinate, boolInt]
  all_goals omega

theorem orientedVertex_vertexAtFrom {n : ℕ} (increasing : Bool)
    (start : HoneycombVertex) (directions : Fin n → Fin 3) (index : Fin (n + 1)) :
    orientedVertex increasing (vertexAtFrom start directions index) =
      vertexAtFrom (orientedVertex increasing start) directions index := by
  cases increasing
  · change reflect (vertexAtFrom start directions index) =
      vertexAtFrom (reflect start) directions index
    unfold vertexAtFrom
    rw [reflect_endpointFrom]
  · rfl

def lowerExtension (vertex : HoneycombVertex) : HoneycombVertex :=
  if vertex.side then vertex else ⟨vertex.x - 1, vertex.y, true⟩

def upperExtension (vertex : HoneycombVertex) : HoneycombVertex :=
  if vertex.side then step vertex 1 else vertex

@[simp]
theorem lowerExtension_side (vertex : HoneycombVertex) :
    (lowerExtension vertex).side = true := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> simp [lowerExtension]

@[simp]
theorem upperExtension_side (vertex : HoneycombVertex) :
    (upperExtension vertex).side = false := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> simp [upperExtension, step]

theorem lowerExtension_step_of_false (vertex : HoneycombVertex)
    (sideFalse : vertex.side = false) :
    step (lowerExtension vertex) 1 = vertex := by
  rcases vertex with ⟨x, y, side⟩
  change side = false at sideFalse
  subst side
  norm_num [lowerExtension, step]

theorem upperExtension_eq_step_of_true (vertex : HoneycombVertex)
    (sideTrue : vertex.side = true) :
    upperExtension vertex = step vertex 1 := by
  rcases vertex with ⟨x, y, side⟩
  change side = true at sideTrue
  subst side
  norm_num [upperExtension, step]

theorem horizontalCoordinate_lowerExtension (vertex : HoneycombVertex) :
    horizontalCoordinate (lowerExtension vertex) =
      horizontalCoordinate vertex - (if vertex.side then 0 else 1) := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> norm_num [lowerExtension, horizontalCoordinate, boolInt]
  all_goals omega

theorem horizontalCoordinate_upperExtension (vertex : HoneycombVertex) :
    horizontalCoordinate (upperExtension vertex) =
      horizontalCoordinate vertex + (if vertex.side then 1 else 0) := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> norm_num [upperExtension, step, horizontalCoordinate, boolInt]
  all_goals omega

def lowerBase (vertex : HoneycombVertex) : HoneycombVertex :=
  step (lowerExtension vertex) 0

@[simp]
theorem lowerBase_side (vertex : HoneycombVertex) : (lowerBase vertex).side = false := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> norm_num [lowerBase, lowerExtension, step]

theorem horizontalCoordinate_lowerBase (vertex : HoneycombVertex) :
    horizontalCoordinate (lowerBase vertex) =
      horizontalCoordinate vertex - (if vertex.side then 2 else 3) := by
  rcases vertex with ⟨x, y, side⟩
  cases side with
  | false =>
      norm_num [lowerBase, lowerExtension, step, horizontalCoordinate, boolInt]
      ring
  | true =>
      norm_num [lowerBase, lowerExtension, step, horizontalCoordinate, boolInt]

def normalizationCellSpan (start finish : HoneycombVertex) : ℤ :=
  (finish.x + finish.y) - (start.x + start.y) +
    (if finish.side then 1 else 0) + (if start.side then 0 else 1)

def normalizationPhysicalWidth (start finish : HoneycombVertex) : ℕ :=
  (normalizationCellSpan start finish).toNat

theorem normalizationCellSpan_pos {start finish : HoneycombVertex}
    (coordinateLt : horizontalCoordinate start < horizontalCoordinate finish) :
    0 < normalizationCellSpan start finish := by
  rcases start with ⟨startX, startY, startSide⟩
  rcases finish with ⟨finishX, finishY, finishSide⟩
  cases startSide <;> cases finishSide <;>
    norm_num [normalizationCellSpan, horizontalCoordinate, boolInt] at coordinateLt ⊢ <;>
    omega

theorem upperExtension_sub_lowerBase {start finish : HoneycombVertex}
    (coordinateLt : horizontalCoordinate start < horizontalCoordinate finish) :
    horizontalCoordinate (upperExtension finish) - horizontalCoordinate (lowerBase start) =
      3 * normalizationPhysicalWidth start finish := by
  have spanPos := normalizationCellSpan_pos coordinateLt
  have spanNonneg : 0 ≤ normalizationCellSpan start finish := spanPos.le
  rw [normalizationPhysicalWidth, Int.toNat_of_nonneg spanNonneg]
  rcases start with ⟨startX, startY, startSide⟩
  rcases finish with ⟨finishX, finishY, finishSide⟩
  cases startSide <;> cases finishSide <;>
    norm_num [normalizationCellSpan, upperExtension, lowerBase, lowerExtension, step,
      horizontalCoordinate, boolInt] <;>
    ring

theorem normalizationPhysicalWidth_pos {start finish : HoneycombVertex}
    (coordinateLt : horizontalCoordinate start < horizontalCoordinate finish) :
    0 < normalizationPhysicalWidth start finish := by
  rw [normalizationPhysicalWidth]
  have spanPos := normalizationCellSpan_pos coordinateLt
  omega

def normalizationBridgeWidth (start finish : HoneycombVertex) : ℕ :=
  normalizationPhysicalWidth start finish - 1

theorem normalizationBridgeWidth_target {start finish : HoneycombVertex}
    (coordinateLt : horizontalCoordinate start < horizontalCoordinate finish) :
    (3 * normalizationBridgeWidth start finish + 3 : ℕ) =
      normalizationPhysicalWidth start finish * 3 := by
  have widthPos := normalizationPhysicalWidth_pos coordinateLt
  unfold normalizationBridgeWidth
  omega

def lowerExtensionDirections (vertex : HoneycombVertex) : List (Fin 3) :=
  if vertex.side then [] else [1]

def upperExtensionDirections (vertex : HoneycombVertex) : List (Fin 3) :=
  if vertex.side then [1] else []

theorem endpointFrom_lowerExtensionDirections (vertex : HoneycombVertex) :
    endpointFrom (lowerExtension vertex) (lowerExtensionDirections vertex) = vertex := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> norm_num [lowerExtensionDirections, lowerExtension, endpointFrom, step]

theorem endpointFrom_upperExtensionDirections (vertex : HoneycombVertex) :
    endpointFrom vertex (upperExtensionDirections vertex) = upperExtension vertex := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> norm_num [upperExtensionDirections, upperExtension, endpointFrom, step]

def normalizedBridgeDirections {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) : List (Fin 3) :=
  let finish := endpointFrom start (List.ofFn directions)
  lowerExtensionDirections start ++ List.ofFn directions ++ upperExtensionDirections finish

theorem endpointFrom_normalizedBridgeDirections {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) :
    endpointFrom (lowerExtension start) (normalizedBridgeDirections start directions) =
      upperExtension (endpointFrom start (List.ofFn directions)) := by
  rw [normalizedBridgeDirections, endpointFrom_append, endpointFrom_append,
    endpointFrom_lowerExtensionDirections, endpointFrom_upperExtensionDirections]

def IncreasingWeakBridgeCondition {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) : Prop :=
  IsSelfAvoiding directions ∧
    let finish := endpointFrom start (List.ofFn directions)
    horizontalCoordinate start < horizontalCoordinate finish ∧
      ∀ index : Fin (n + 1),
        horizontalCoordinate start ≤
          horizontalCoordinate (vertexAtFrom start directions index) ∧
        horizontalCoordinate (vertexAtFrom start directions index) ≤
          horizontalCoordinate finish

theorem horizontalCoordinate_recenter_of_base_false (base vertex : HoneycombVertex)
    (baseSide : base.side = false) :
    horizontalCoordinate (recenterEquiv base vertex) =
      horizontalCoordinate vertex - horizontalCoordinate base := by
  rcases base with ⟨baseX, baseY, side⟩
  change side = false at baseSide
  subst side
  rcases vertex with ⟨x, y, vertexSide⟩
  cases vertexSide with
  | false =>
      norm_num [recenterEquiv, translationEquiv, horizontalCoordinate, Helpers.translate,
        boolInt]
      ring
  | true =>
      norm_num [recenterEquiv, translationEquiv, horizontalCoordinate, Helpers.translate,
        boolInt]
      ring

theorem recenter_lowerExtension (vertex : HoneycombVertex) :
    recenterEquiv (lowerBase vertex) (lowerExtension vertex) =
      distinguishedStartEdge.endpoint true := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;>
    norm_num [recenterEquiv, translationEquiv, lowerBase, lowerExtension,
      distinguishedStartEdge, originEdge, origin, HoneycombEdge.endpoint,
      HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, Helpers.translate, step,
      HoneycombVertex.mk.injEq]

theorem normalized_upper_coordinate {start finish : HoneycombVertex}
    (coordinateLt : horizontalCoordinate start < horizontalCoordinate finish) :
    horizontalCoordinate
        (recenterEquiv (lowerBase start) (upperExtension finish)) =
      3 * normalizationBridgeWidth start finish + 3 := by
  rw [horizontalCoordinate_recenter_of_base_false _ _ (lowerBase_side start)]
  have difference := upperExtension_sub_lowerBase coordinateLt
  have target := normalizationBridgeWidth_target coordinateLt
  have targetInt :
      (3 * normalizationBridgeWidth start finish + 3 : ℤ) =
        normalizationPhysicalWidth start finish * 3 := by
    exact_mod_cast target
  omega

theorem normalized_original_vertex_bounds {n : ℕ} {start : HoneycombVertex}
    {directions : Fin n → Fin 3} (condition : IncreasingWeakBridgeCondition start directions)
    (index : Fin (n + 1)) :
    InInfiniteStrip (normalizationBridgeWidth start
        (endpointFrom start (List.ofFn directions)))
      (recenterEquiv (lowerBase start) (vertexAtFrom start directions index)) := by
  let finish := endpointFrom start (List.ofFn directions)
  change InInfiniteStrip (normalizationBridgeWidth start finish)
    (recenterEquiv (lowerBase start) (vertexAtFrom start directions index))
  have coordinateLt : horizontalCoordinate start < horizontalCoordinate finish := by
    simpa [finish] using condition.2.1
  have bounds : horizontalCoordinate start ≤
      horizontalCoordinate (vertexAtFrom start directions index) ∧
      horizontalCoordinate (vertexAtFrom start directions index) ≤
        horizontalCoordinate finish := by
    simpa [finish] using condition.2.2 index
  have lowerBaseCoordinate := horizontalCoordinate_lowerBase start
  have upperCoordinate := normalized_upper_coordinate coordinateLt
  rw [InInfiniteStrip,
    horizontalCoordinate_recenter_of_base_false _ _ (lowerBase_side start)]
  constructor
  · split at lowerBaseCoordinate <;> omega
  · have finishLeUpper : horizontalCoordinate finish ≤
        horizontalCoordinate (upperExtension finish) := by
      rw [horizontalCoordinate_upperExtension]
      split <;> omega
    rw [horizontalCoordinate_recenter_of_base_false _ _ (lowerBase_side start)] at upperCoordinate
    omega

theorem normalized_lower_vertex_in_strip {start finish : HoneycombVertex}
    (coordinateLt : horizontalCoordinate start < horizontalCoordinate finish) :
    InInfiniteStrip (normalizationBridgeWidth start finish)
      (distinguishedStartEdge.endpoint true) := by
  rw [InInfiniteStrip]
  constructor
  · norm_num [distinguishedStartEdge, originEdge, origin, HoneycombEdge.endpoint,
      HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step,
      horizontalCoordinate, boolInt]
  · have widthPos := normalizationPhysicalWidth_pos coordinateLt
    have target := normalizationBridgeWidth_target coordinateLt
    norm_num [distinguishedStartEdge, originEdge, origin, HoneycombEdge.endpoint,
      HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step,
      horizontalCoordinate, boolInt]
    omega

theorem normalized_upper_vertex_in_strip {start finish : HoneycombVertex}
    (coordinateLt : horizontalCoordinate start < horizontalCoordinate finish) :
    InInfiniteStrip (normalizationBridgeWidth start finish)
      (recenterEquiv (lowerBase start) (upperExtension finish)) := by
  rw [InInfiniteStrip, normalized_upper_coordinate coordinateLt]
  constructor <;> omega

noncomputable def normalizedBridgeWalk {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) :
    MidEdgeWalkData (normalizedBridgeDirections start directions).length where
  startAtTrueEndpoint := true
  directions := (normalizedBridgeDirections start directions).get
  endDirection := 0

@[simp]
theorem normalizedBridgeWalk_startVertex {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) :
    (normalizedBridgeWalk start directions).startVertex distinguishedStartEdge =
      distinguishedStartEdge.endpoint true := by
  rfl

theorem normalizedBridgeWalk_endVertex {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) :
    (normalizedBridgeWalk start directions).endVertex distinguishedStartEdge =
      recenterEquiv (lowerBase start)
        (upperExtension (endpointFrom start (List.ofFn directions))) := by
  unfold MidEdgeWalkData.endVertex normalizedBridgeWalk
  rw [List.ofFn_get]
  change endpointFrom (distinguishedStartEdge.endpoint true)
      (normalizedBridgeDirections start directions) = _
  rw [← recenter_lowerExtension start,
    ← recenterEquiv_endpointFrom, endpointFrom_normalizedBridgeDirections]

@[simp]
theorem normalizedBridgeWalk_endDirection {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) :
    (normalizedBridgeWalk start directions).endDirection = 0 := by
  rfl

theorem normalizedBridgeWalk_endVertex_side {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) :
    ((normalizedBridgeWalk start directions).endVertex distinguishedStartEdge).side = false := by
  rw [normalizedBridgeWalk_endVertex]
  have baseSideFalse := lowerBase_side start
  rcases baseEq : lowerBase start with ⟨baseX, baseY, baseSide⟩
  rw [baseEq] at baseSideFalse
  change baseSide = false at baseSideFalse
  subst baseSide
  simp [recenterEquiv, translationEquiv, Helpers.translate,
    upperExtension_side]

theorem normalizedBridgeWalk_endCoordinate {n : ℕ} {start : HoneycombVertex}
    {directions : Fin n → Fin 3} (condition : IncreasingWeakBridgeCondition start directions) :
    horizontalCoordinate
        ((normalizedBridgeWalk start directions).endVertex distinguishedStartEdge) =
      3 * normalizationBridgeWidth start
        (endpointFrom start (List.ofFn directions)) + 3 := by
  rw [normalizedBridgeWalk_endVertex]
  exact normalized_upper_coordinate condition.2.1

theorem endpointFrom_normalized_original_prefix {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (index : Fin (n + 1)) :
    endpointFrom (distinguishedStartEdge.endpoint true)
        (lowerExtensionDirections start ++ (List.ofFn directions).take index.1) =
      recenterEquiv (lowerBase start) (vertexAtFrom start directions index) := by
  rw [← recenter_lowerExtension start, ← recenterEquiv_endpointFrom,
    endpointFrom_append, endpointFrom_lowerExtensionDirections]
  rfl

theorem normalizedBridgeWalk_vertices_in_strip {n : ℕ} {start : HoneycombVertex}
    {directions : Fin n → Fin 3} (condition : IncreasingWeakBridgeCondition start directions)
    (index : Fin ((normalizedBridgeDirections start directions).length + 1)) :
    InInfiniteStrip
      (normalizationBridgeWidth start (endpointFrom start (List.ofFn directions)))
      (vertexAtFrom (distinguishedStartEdge.endpoint true)
        (normalizedBridgeDirections start directions).get index) := by
  let finish := endpointFrom start (List.ofFn directions)
  have finishEq : endpointFrom start (List.ofFn directions) = finish := rfl
  have coordinateLt : horizontalCoordinate start < horizontalCoordinate finish := by
    simpa [finish] using condition.2.1
  unfold vertexAtFrom
  rw [List.ofFn_get]
  cases startSideEq : start.side <;> cases finishSideEq : finish.side
  · have normalizedEq : normalizedBridgeDirections start directions =
        1 :: List.ofFn directions := by
      simp [normalizedBridgeDirections, lowerExtensionDirections, upperExtensionDirections,
        startSideEq, finishEq, finishSideEq]
    rw [finishEq]
    have normalizedTakeEq := congrArg (List.take index.1) normalizedEq
    rw [normalizedTakeEq]
    have indexBound : index.1 < n + 2 := by
      have bound := index.2
      have lengthEq := congrArg List.length normalizedEq
      simp at lengthEq
      omega
    by_cases indexZero : index.1 = 0
    · rw [indexZero]
      simpa [finishEq, startSideEq] using
        normalized_lower_vertex_in_strip coordinateLt
    · let originalIndex : Fin (n + 1) := ⟨index.1 - 1, by omega⟩
      have indexEq : index.1 = originalIndex.1 + 1 := by
        dsimp [originalIndex]
        omega
      have takeEq : (1 :: List.ofFn directions).take index.1 =
          lowerExtensionDirections start ++
            (List.ofFn directions).take originalIndex.1 := by
        rw [indexEq, List.take_succ_cons]
        simp [lowerExtensionDirections, startSideEq]
      rw [takeEq, endpointFrom_normalized_original_prefix]
      simpa [finishEq] using normalized_original_vertex_bounds condition originalIndex
  · have normalizedEq : normalizedBridgeDirections start directions =
        1 :: List.ofFn directions ++ [1] := by
      simp [normalizedBridgeDirections, lowerExtensionDirections, upperExtensionDirections,
        startSideEq, finishEq, finishSideEq]
    rw [finishEq]
    have normalizedTakeEq := congrArg (List.take index.1) normalizedEq
    rw [normalizedTakeEq]
    have indexBound : index.1 < n + 3 := by
      have bound := index.2
      have lengthEq := congrArg List.length normalizedEq
      simp at lengthEq
      omega
    by_cases beforeUpper : index.1 ≤ n + 1
    · by_cases indexZero : index.1 = 0
      · rw [indexZero]
        simpa [finishEq, startSideEq] using
          normalized_lower_vertex_in_strip coordinateLt
      · let originalIndex : Fin (n + 1) := ⟨index.1 - 1, by omega⟩
        have indexEq : index.1 = originalIndex.1 + 1 := by
          dsimp [originalIndex]
          omega
        have takeEq : (1 :: List.ofFn directions ++ [1]).take index.1 =
            lowerExtensionDirections start ++
              (List.ofFn directions).take originalIndex.1 := by
          rw [List.take_append_of_le_length]
          · rw [indexEq, List.take_succ_cons]
            simp [lowerExtensionDirections, startSideEq]
          · simp
            omega
        rw [takeEq, endpointFrom_normalized_original_prefix]
        simpa [finishEq] using normalized_original_vertex_bounds condition originalIndex
    · have indexLast : index.1 = n + 2 := by omega
      have fullTake : (1 :: List.ofFn directions ++ [1]).take index.1 =
          1 :: List.ofFn directions ++ [1] := by
        apply List.take_of_length_le
        simp [indexLast]
      rw [fullTake]
      rw [← normalizedEq]
      have endpointEq : endpointFrom (distinguishedStartEdge.endpoint true)
          (normalizedBridgeDirections start directions) =
          (normalizedBridgeWalk start directions).endVertex distinguishedStartEdge := by
        unfold MidEdgeWalkData.endVertex normalizedBridgeWalk
        rw [List.ofFn_get]
        rfl
      rw [endpointEq, normalizedBridgeWalk_endVertex]
      exact normalized_upper_vertex_in_strip coordinateLt
  · have normalizedEq : normalizedBridgeDirections start directions =
        List.ofFn directions := by
      simp [normalizedBridgeDirections, lowerExtensionDirections, upperExtensionDirections,
        startSideEq, finishEq, finishSideEq]
    rw [finishEq]
    have normalizedTakeEq := congrArg (List.take index.1) normalizedEq
    rw [normalizedTakeEq]
    have indexBound : index.1 < n + 1 := by
      have bound := index.2
      have lengthEq := congrArg List.length normalizedEq
      simp at lengthEq
      omega
    let originalIndex : Fin (n + 1) := ⟨index.1, indexBound⟩
    have takeEq : (List.ofFn directions).take index.1 =
        lowerExtensionDirections start ++
          (List.ofFn directions).take originalIndex.1 := by
      simp only [lowerExtensionDirections, startSideEq, if_pos, List.nil_append]
      rfl
    rw [takeEq, endpointFrom_normalized_original_prefix]
    simpa [finishEq] using normalized_original_vertex_bounds condition originalIndex
  · have normalizedEq : normalizedBridgeDirections start directions =
        List.ofFn directions ++ [1] := by
      simp [normalizedBridgeDirections, lowerExtensionDirections, upperExtensionDirections,
        startSideEq, finishEq, finishSideEq]
    rw [finishEq]
    have normalizedTakeEq := congrArg (List.take index.1) normalizedEq
    rw [normalizedTakeEq]
    have indexBound : index.1 < n + 2 := by
      have bound := index.2
      have lengthEq := congrArg List.length normalizedEq
      simp at lengthEq
      omega
    by_cases beforeUpper : index.1 ≤ n
    · let originalIndex : Fin (n + 1) := ⟨index.1, by omega⟩
      have takeEq : (List.ofFn directions ++ [1]).take index.1 =
          lowerExtensionDirections start ++
            (List.ofFn directions).take originalIndex.1 := by
        rw [List.take_append_of_le_length]
        · simp only [lowerExtensionDirections, startSideEq, if_pos, List.nil_append]
          rfl
        · simp
          exact beforeUpper
      rw [takeEq, endpointFrom_normalized_original_prefix]
      simpa [finishEq] using normalized_original_vertex_bounds condition originalIndex
    · have indexLast : index.1 = n + 1 := by omega
      have fullTake : (List.ofFn directions ++ [1]).take index.1 =
          List.ofFn directions ++ [1] := by
        apply List.take_of_length_le
        simp [indexLast]
      rw [fullTake]
      rw [← normalizedEq]
      have endpointEq : endpointFrom (distinguishedStartEdge.endpoint true)
          (normalizedBridgeDirections start directions) =
          (normalizedBridgeWalk start directions).endVertex distinguishedStartEdge := by
        unfold MidEdgeWalkData.endVertex normalizedBridgeWalk
        rw [List.ofFn_get]
        rfl
      rw [endpointEq, normalizedBridgeWalk_endVertex]
      exact normalized_upper_vertex_in_strip coordinateLt

theorem isSelfAvoiding_of_ofFn_eq {m n : ℕ} {left : Fin m → Fin 3}
    {right : Fin n → Fin 3} (directionsEqual : List.ofFn left = List.ofFn right)
    (rightSelfAvoiding : IsSelfAvoiding right) : IsSelfAvoiding left := by
  have lengthsEqual : m = n := by
    simpa using congrArg List.length directionsEqual
  subst n
  have functionsEqual : left = right := List.ofFn_injective directionsEqual
  subst right
  exact rightSelfAvoiding

private theorem lowerExtension_fresh {n : ℕ} {start : HoneycombVertex}
    {directions : Fin n → Fin 3} (condition : IncreasingWeakBridgeCondition start directions)
    (startSide : start.side = false) (index : Fin (n + 1)) :
    lowerExtension start ≠ vertexAtFrom start directions index := by
  intro verticesEqual
  have bounds := condition.2.2 index
  have lowerCoordinate := horizontalCoordinate_lowerExtension start
  rw [startSide] at lowerCoordinate
  simp only [Bool.false_eq_true, ↓reduceIte] at lowerCoordinate
  have coordinatesEqual := congrArg horizontalCoordinate verticesEqual
  omega

private theorem upperExtension_fresh {n : ℕ} {start : HoneycombVertex}
    {directions : Fin n → Fin 3} (condition : IncreasingWeakBridgeCondition start directions)
    (finishSide : (endpointFrom start (List.ofFn directions)).side = true)
    (index : Fin (n + 1)) :
    vertexAtFrom start directions index ≠
      upperExtension (endpointFrom start (List.ofFn directions)) := by
  intro verticesEqual
  have bounds := condition.2.2 index
  have upperCoordinate := horizontalCoordinate_upperExtension
    (endpointFrom start (List.ofFn directions))
  rw [finishSide] at upperCoordinate
  simp only [↓reduceIte] at upperCoordinate
  have coordinatesEqual := congrArg horizontalCoordinate verticesEqual
  omega

theorem normalizedBridgeWalk_selfAvoiding {n : ℕ} {start : HoneycombVertex}
    {directions : Fin n → Fin 3} (condition : IncreasingWeakBridgeCondition start directions) :
    IsSelfAvoiding (normalizedBridgeWalk start directions).directions := by
  let finish := endpointFrom start (List.ofFn directions)
  have finishEq : endpointFrom start (List.ofFn directions) = finish := rfl
  cases startSideEq : start.side <;> cases finishSideEq : finish.side
  · have normalizedEq : normalizedBridgeDirections start directions =
        1 :: List.ofFn directions := by
      simp [normalizedBridgeDirections, lowerExtensionDirections, upperExtensionDirections,
        startSideEq, finishEq, finishSideEq]
    have prependedSelfAvoiding : IsSelfAvoiding (prependDirection 1 directions) := by
      apply isSelfAvoiding_prependDirection condition.1
      intro index
      rw [lowerExtension_step_of_false start startSideEq]
      exact lowerExtension_fresh condition startSideEq index
    apply isSelfAvoiding_of_ofFn_eq
      (rightSelfAvoiding := prependedSelfAvoiding)
    rw [show List.ofFn (normalizedBridgeWalk start directions).directions =
        normalizedBridgeDirections start directions by
      exact List.ofFn_get _]
    rw [normalizedEq, ofFn_prependDirection]
  · have normalizedEq : normalizedBridgeDirections start directions =
        1 :: List.ofFn directions ++ [1] := by
      simp [normalizedBridgeDirections, lowerExtensionDirections, upperExtensionDirections,
        startSideEq, finishEq, finishSideEq]
    have prependedSelfAvoiding : IsSelfAvoiding (prependDirection 1 directions) := by
      apply isSelfAvoiding_prependDirection condition.1
      intro index
      rw [lowerExtension_step_of_false start startSideEq]
      exact lowerExtension_fresh condition startSideEq index
    have appendedSelfAvoiding :
        IsSelfAvoiding (appendDirection (prependDirection 1 directions) 1) := by
      rw [isSelfAvoiding_appendDirection_iff (lowerExtension start)]
      refine ⟨prependedSelfAvoiding, ?_⟩
      intro index
      have prependedEndpoint :
          endpointFrom (lowerExtension start)
              (List.ofFn (prependDirection 1 directions)) = finish := by
        rw [ofFn_prependDirection]
        change endpointFrom (step (lowerExtension start) 1) (List.ofFn directions) = finish
        rw [lowerExtension_step_of_false start startSideEq]
      rw [prependedEndpoint]
      induction index using Fin.cases with
      | zero =>
          rw [vertexAtFrom_prepend_zero]
          intro verticesEqual
          rw [← upperExtension_eq_step_of_true finish finishSideEq] at verticesEqual
          have upperCoordinate := horizontalCoordinate_upperExtension finish
          rw [finishSideEq] at upperCoordinate
          have lowerCoordinate := horizontalCoordinate_lowerExtension start
          rw [startSideEq] at lowerCoordinate
          simp only [↓reduceIte, Bool.false_eq_true] at upperCoordinate lowerCoordinate
          have coordinateLt : horizontalCoordinate start < horizontalCoordinate finish := by
            simpa [finish] using condition.2.1
          have coordinatesEqual := congrArg horizontalCoordinate verticesEqual
          omega
      | succ originalIndex =>
          rw [vertexAtFrom_prepend_succ,
            lowerExtension_step_of_false start startSideEq]
          simpa [finishEq, upperExtension_eq_step_of_true finish finishSideEq] using
            upperExtension_fresh condition (by simpa [finish] using finishSideEq) originalIndex
    apply isSelfAvoiding_of_ofFn_eq
      (rightSelfAvoiding := appendedSelfAvoiding)
    rw [show List.ofFn (normalizedBridgeWalk start directions).directions =
        normalizedBridgeDirections start directions by
      exact List.ofFn_get _]
    rw [normalizedEq, ofFn_appendDirection, ofFn_prependDirection]
  · have normalizedEq : normalizedBridgeDirections start directions =
        List.ofFn directions := by
      simp [normalizedBridgeDirections, lowerExtensionDirections, upperExtensionDirections,
        startSideEq, finishEq, finishSideEq]
    apply isSelfAvoiding_of_ofFn_eq (rightSelfAvoiding := condition.1)
    rw [show List.ofFn (normalizedBridgeWalk start directions).directions =
        normalizedBridgeDirections start directions by
      exact List.ofFn_get _]
    exact normalizedEq
  · have normalizedEq : normalizedBridgeDirections start directions =
        List.ofFn directions ++ [1] := by
      simp [normalizedBridgeDirections, lowerExtensionDirections, upperExtensionDirections,
        startSideEq, finishEq, finishSideEq]
    have appendedSelfAvoiding : IsSelfAvoiding (appendDirection directions 1) := by
      rw [isSelfAvoiding_appendDirection_iff start]
      refine ⟨condition.1, ?_⟩
      intro index
      simpa [finishEq, upperExtension_eq_step_of_true finish finishSideEq] using
        upperExtension_fresh condition (by simpa [finish] using finishSideEq) index
    apply isSelfAvoiding_of_ofFn_eq (rightSelfAvoiding := appendedSelfAvoiding)
    rw [show List.ofFn (normalizedBridgeWalk start directions).directions =
        normalizedBridgeDirections start directions by
      exact List.ofFn_get _]
    rw [normalizedEq, ofFn_appendDirection]

theorem normalizedBridgeWalk_valid {n : ℕ} {start : HoneycombVertex}
    {directions : Fin n → Fin 3} (condition : IncreasingWeakBridgeCondition start directions) :
    IsValidMidEdgeWalk distinguishedStartEdge (normalizedBridgeWalk start directions) := by
  let walk := normalizedBridgeWalk start directions
  let width := normalizationBridgeWidth start (endpointFrom start (List.ofFn directions))
  have verticesInStrip : ∀ index : Fin ((normalizedBridgeDirections start directions).length + 1),
      InInfiniteStrip width
        (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions index) := by
    intro index
    change InInfiniteStrip width
      (vertexAtFrom (distinguishedStartEdge.endpoint true)
        (normalizedBridgeDirections start directions).get index)
    simpa [width] using normalizedBridgeWalk_vertices_in_strip condition index
  have endCoordinate : horizontalCoordinate (walk.endVertex distinguishedStartEdge) =
      3 * width + 3 := by
    simpa [walk, width] using normalizedBridgeWalk_endCoordinate condition
  have endSide : (walk.endVertex distinguishedStartEdge).side = false := by
    simpa [walk] using normalizedBridgeWalk_endVertex_side start directions
  refine ⟨normalizedBridgeWalk_selfAvoiding condition, ?_, ?_, ?_⟩
  · intro index indexZero directionZero
    have lengthPos : 0 < (normalizedBridgeDirections start directions).length := by
      omega
    let first : Fin (normalizedBridgeDirections start directions).length := ⟨0, lengthPos⟩
    have indexEq : index = first := Fin.ext indexZero
    rw [indexEq] at directionZero
    have nextInStrip := verticesInStrip first.succ
    rw [vertexAtFrom_succ] at nextInStrip
    have zeroVertex : vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
        first.castSucc = walk.startVertex distinguishedStartEdge := by
      simp [vertexAtFrom, first]
    rw [zeroVertex, directionZero] at nextInStrip
    change InInfiniteStrip width
      (step (distinguishedStartEdge.endpoint true) distinguishedStartEdge.direction) at nextInStrip
    norm_num [InInfiniteStrip, distinguishedStartEdge, originEdge, origin,
      HoneycombEdge.endpoint, HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint,
      step, horizontalCoordinate, boolInt] at nextInStrip
  · intro index indexLast directionZero
    have previousInStrip := verticesInStrip index.castSucc
    have stepEq := vertexAtFrom_succ
      (walk.startVertex distinguishedStartEdge) walk.directions index
    have successorLast : index.succ = Fin.last
        (normalizedBridgeDirections start directions).length := Fin.ext (by simp; omega)
    rw [successorLast,
      ← Submission.LocalPartition.endVertex_eq_vertexAtFrom_last] at stepEq
    have walkEndZero : walk.endDirection = 0 := by
      simp [walk]
    have directionIndexZero : walk.directions index = 0 :=
      directionZero.symm.trans walkEndZero
    rw [directionIndexZero] at stepEq
    let previous := vertexAtFrom (walk.startVertex distinguishedStartEdge)
      walk.directions index.castSucc
    have previousSide : previous.side = true := by
      change (vertexAtFrom (walk.startVertex distinguishedStartEdge)
        walk.directions index.castSucc).side = true
      have sidesEqual := congrArg HoneycombVertex.side stepEq
      rcases previousEq : vertexAtFrom (walk.startVertex distinguishedStartEdge)
          walk.directions index.castSucc with ⟨x, y, side⟩
      rw [previousEq] at sidesEqual
      cases side
      · rw [endSide] at sidesEqual
        norm_num [step] at sidesEqual
      · rfl
    have coordinateStep : horizontalCoordinate (step previous 0) =
        horizontalCoordinate previous - 2 := by
      rw [horizontalCoordinate_step, previousSide]
      norm_num
    have endCoordinateEq := congrArg horizontalCoordinate stepEq
    change horizontalCoordinate (walk.endVertex distinguishedStartEdge) =
      horizontalCoordinate (step previous 0) at endCoordinateEq
    rw [coordinateStep, endCoordinate] at endCoordinateEq
    have previousUpper : horizontalCoordinate previous ≤ 3 * width + 3 := by
      simpa [previous] using previousInStrip.2
    omega
  · intro edgesEqual
    change walk.endEdge distinguishedStartEdge = distinguishedStartEdge at edgesEqual
    rcases endVertexEq : walk.endVertex distinguishedStartEdge with ⟨endX, endY, side⟩
    rw [endVertexEq] at endSide endCoordinate
    rw [MidEdgeWalkData.endEdge, endVertexEq] at edgesEqual
    change side = false at endSide
    subst side
    norm_num [walk, normalizedBridgeWalk, MidEdgeWalkData.endEdge,
      distinguishedStartEdge, originEdge, origin, incidentEdge, HoneycombEdge.mk.injEq,
      horizontalCoordinate, boolInt] at edgesEqual endCoordinate
    omega

theorem normalizedBridgeWalk_infiniteCondition {n : ℕ} {start : HoneycombVertex}
    {directions : Fin n → Fin 3} (condition : IncreasingWeakBridgeCondition start directions) :
    InfiniteBridgeCondition
      (normalizationBridgeWidth start (endpointFrom start (List.ofFn directions)))
      (normalizedBridgeDirections start directions).length
      (normalizedBridgeWalk start directions) := by
  refine ⟨?_, normalizedBridgeWalk_endDirection start directions, ?_⟩
  · intro index
    change InInfiniteStrip
      (normalizationBridgeWidth start (endpointFrom start (List.ofFn directions)))
      (vertexAtFrom (distinguishedStartEdge.endpoint true)
        (normalizedBridgeDirections start directions).get index)
    exact normalizedBridgeWalk_vertices_in_strip condition index
  · exact normalizedBridgeWalk_endCoordinate condition

theorem normalizedBridgeWalk_mem {n : ℕ} {start : HoneycombVertex}
    {directions : Fin n → Fin 3} (condition : IncreasingWeakBridgeCondition start directions) :
    normalizedBridgeWalk start directions ∈
      infiniteBridgeWalks
        (normalizationBridgeWidth start (endpointFrom start (List.ofFn directions)))
        (normalizedBridgeDirections start directions).length := by
  rw [infiniteBridgeWalks, Finset.mem_filter]
  exact ⟨by
    simpa only [midEdgeWalks, Finset.mem_filter, Finset.mem_univ, true_and]
      using normalizedBridgeWalk_valid condition,
    normalizedBridgeWalk_infiniteCondition condition⟩

def decoratedPhysicalWidth (atom : DecoratedBridgeAtom) : ℕ :=
  atom.2.1 + 1

def decoratedBridgeSpan (atom : DecoratedBridgeAtom) : ℕ :=
  3 * decoratedPhysicalWidth atom -
    ((if atom.1.1 then 2 else 3) + if atom.1.2 then 1 else 0)

noncomputable def normalizedBridgeAtom {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (condition : IncreasingWeakBridgeCondition start directions) :
    DecoratedBridgeAtom :=
  ((start.side, (endpointFrom start (List.ofFn directions)).side),
    ⟨normalizationBridgeWidth start (endpointFrom start (List.ofFn directions)),
      ⟨(normalizedBridgeDirections start directions).length,
        ⟨normalizedBridgeWalk start directions, normalizedBridgeWalk_mem condition⟩⟩⟩)

def decodedBridgeDirections (atom : DecoratedBridgeAtom) : List (Fin 3) :=
  let normalized := List.ofFn atom.2.2.2.1.directions
  let withoutLower := if atom.1.1 then normalized else normalized.tail
  if atom.1.2 then withoutLower.dropLast else withoutLower

theorem normalizedBridgeAtom_directionList {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (condition : IncreasingWeakBridgeCondition start directions) :
    List.ofFn (normalizedBridgeAtom start directions condition).2.2.2.1.directions =
      normalizedBridgeDirections start directions := by
  exact List.ofFn_get _

theorem decodedBridgeDirections_normalizedBridgeAtom {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (condition : IncreasingWeakBridgeCondition start directions) :
    decodedBridgeDirections (normalizedBridgeAtom start directions condition) =
      List.ofFn directions := by
  let finish := endpointFrom start (List.ofFn directions)
  have finishEq : endpointFrom start (List.ofFn directions) = finish := rfl
  unfold decodedBridgeDirections
  rw [normalizedBridgeAtom_directionList]
  cases startSideEq : start.side <;> cases finishSideEq : finish.side <;>
    simp [normalizedBridgeAtom, normalizedBridgeDirections,
      lowerExtensionDirections, upperExtensionDirections,
      startSideEq, finishEq, finishSideEq]

theorem normalizedBridgeAtom_physicalWidth {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (condition : IncreasingWeakBridgeCondition start directions) :
    decoratedPhysicalWidth (normalizedBridgeAtom start directions condition) =
      normalizationPhysicalWidth start (endpointFrom start (List.ofFn directions)) := by
  change normalizationBridgeWidth start (endpointFrom start (List.ofFn directions)) + 1 =
    normalizationPhysicalWidth start (endpointFrom start (List.ofFn directions))
  unfold normalizationBridgeWidth
  have widthPos := normalizationPhysicalWidth_pos condition.2.1
  omega

theorem normalizedBridgeAtom_span {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (condition : IncreasingWeakBridgeCondition start directions) :
    decoratedBridgeSpan (normalizedBridgeAtom start directions condition) =
      (horizontalCoordinate (endpointFrom start (List.ofFn directions)) -
        horizontalCoordinate start).toNat := by
  let finish := endpointFrom start (List.ofFn directions)
  have finishEq : endpointFrom start (List.ofFn directions) = finish := rfl
  have coordinateLt : horizontalCoordinate start < horizontalCoordinate finish := by
    simpa [finish] using condition.2.1
  have rawSpanPos : 0 < horizontalCoordinate finish - horizontalCoordinate start := by omega
  rw [finishEq]
  change 3 * (normalizationBridgeWidth start finish + 1) -
      ((if start.side then 2 else 3) + if finish.side then 1 else 0) =
    (horizontalCoordinate finish - horizontalCoordinate start).toNat
  have physicalWidthPos := normalizationPhysicalWidth_pos coordinateLt
  have widthEq : normalizationBridgeWidth start finish + 1 =
      normalizationPhysicalWidth start finish := by
    unfold normalizationBridgeWidth
    omega
  have rawSpanCast := Int.toNat_of_nonneg rawSpanPos.le
  have widthCoordinate := upperExtension_sub_lowerBase coordinateLt
  rw [horizontalCoordinate_upperExtension, horizontalCoordinate_lowerBase] at widthCoordinate
  cases startSideEq : start.side <;> cases finishSideEq : finish.side <;>
    simp only [startSideEq, finishSideEq, Bool.false_eq_true, ↓reduceIte] at widthCoordinate ⊢ <;>
    omega

def listVertexAt (start : HoneycombVertex) (directions : List (Fin 3))
    (index : Fin (directions.length + 1)) : HoneycombVertex :=
  endpointFrom start (directions.take index.1)

def ListSelfAvoiding (start : HoneycombVertex) (directions : List (Fin 3)) : Prop :=
  Function.Injective (listVertexAt start directions)

theorem listSelfAvoiding_iff {start : HoneycombVertex} {directions : List (Fin 3)} :
    ListSelfAvoiding start directions ↔ IsSelfAvoiding directions.get := by
  rw [isSelfAvoiding_iff_injective, ← injective_vertexAtFrom_iff start]
  unfold ListSelfAvoiding
  have functionsEqual : listVertexAt start directions =
      vertexAtFrom start directions.get := by
    funext index
    unfold listVertexAt vertexAtFrom
    rw [List.ofFn_get]
  rw [functionsEqual]

def IncreasingHalfSpaceCondition (start : HoneycombVertex)
    (directions : List (Fin 3)) : Prop :=
  ListSelfAvoiding start directions ∧
    ∀ index : Fin (directions.length + 1), 0 < index.1 →
      horizontalCoordinate start < horizontalCoordinate (listVertexAt start directions index)

noncomputable def lastMaximumIndex (start : HoneycombVertex)
    (directions : List (Fin 3)) : Fin (directions.length + 1) :=
  Classical.choose (Finset.exists_max_image
    (Finset.univ : Finset (Fin (directions.length + 1)))
    (fun index ↦ toLex
      (horizontalCoordinate (listVertexAt start directions index), index))
    Finset.univ_nonempty)

theorem lastMaximumIndex_spec (start : HoneycombVertex) (directions : List (Fin 3))
    (index : Fin (directions.length + 1)) :
    toLex (horizontalCoordinate (listVertexAt start directions index), index) ≤
      toLex (horizontalCoordinate
        (listVertexAt start directions (lastMaximumIndex start directions)),
          lastMaximumIndex start directions) := by
  exact (Classical.choose_spec (Finset.exists_max_image
    (Finset.univ : Finset (Fin (directions.length + 1)))
    (fun index ↦ toLex
      (horizontalCoordinate (listVertexAt start directions index), index))
    Finset.univ_nonempty)).2 index (Finset.mem_univ index)

theorem horizontalCoordinate_le_lastMaximum (start : HoneycombVertex)
    (directions : List (Fin 3)) (index : Fin (directions.length + 1)) :
    horizontalCoordinate (listVertexAt start directions index) ≤
      horizontalCoordinate
        (listVertexAt start directions (lastMaximumIndex start directions)) := by
  have keyLe := lastMaximumIndex_spec start directions index
  change Prod.Lex (fun left right : ℤ ↦ left < right)
    (fun left right : Fin (directions.length + 1) ↦ left ≤ right)
    (horizontalCoordinate (listVertexAt start directions index), index)
    (horizontalCoordinate
      (listVertexAt start directions (lastMaximumIndex start directions)),
        lastMaximumIndex start directions) at keyLe
  rw [Prod.lex_def] at keyLe
  rcases keyLe with coordinateLt | ⟨coordinateEq, _⟩
  · exact coordinateLt.le
  · exact coordinateEq.le

theorem index_le_lastMaximum_of_coordinate_eq (start : HoneycombVertex)
    (directions : List (Fin 3)) (index : Fin (directions.length + 1))
    (coordinateEq : horizontalCoordinate (listVertexAt start directions index) =
      horizontalCoordinate
        (listVertexAt start directions (lastMaximumIndex start directions))) :
    index ≤ lastMaximumIndex start directions := by
  have keyLe := lastMaximumIndex_spec start directions index
  change Prod.Lex (fun left right : ℤ ↦ left < right)
    (fun left right : Fin (directions.length + 1) ↦ left ≤ right)
    (horizontalCoordinate (listVertexAt start directions index), index)
    (horizontalCoordinate
      (listVertexAt start directions (lastMaximumIndex start directions)),
        lastMaximumIndex start directions) at keyLe
  rw [Prod.lex_def] at keyLe
  rcases keyLe with coordinateLt | ⟨_, indexLe⟩
  · exact (coordinateLt.ne coordinateEq).elim
  · exact indexLe

theorem lastMaximumIndex_pos {start : HoneycombVertex} {directions : List (Fin 3)}
    (directionsNonempty : directions ≠ [])
    (condition : IncreasingHalfSpaceCondition start directions) :
    0 < (lastMaximumIndex start directions).1 := by
  have lengthPos : 0 < directions.length := List.length_pos_iff.mpr directionsNonempty
  let first : Fin (directions.length + 1) := ⟨1, by omega⟩
  have startCoordinateLt : horizontalCoordinate start <
      horizontalCoordinate (listVertexAt start directions first) := condition.2 first (by simp [first])
  have firstLe := horizontalCoordinate_le_lastMaximum start directions first
  by_contra maximumZero
  have maximumIndexZero : (lastMaximumIndex start directions).1 = 0 := by omega
  have maximumVertexEq : listVertexAt start directions (lastMaximumIndex start directions) =
      start := by
    simp [listVertexAt, maximumIndexZero]
  rw [maximumVertexEq] at firstLe
  omega

noncomputable def maximumPrefix (start : HoneycombVertex) (directions : List (Fin 3)) :
    List (Fin 3) :=
  directions.take (lastMaximumIndex start directions).1

noncomputable def maximumTail (start : HoneycombVertex) (directions : List (Fin 3)) :
    List (Fin 3) :=
  directions.drop (lastMaximumIndex start directions).1

noncomputable def maximumVertex (start : HoneycombVertex) (directions : List (Fin 3)) :
    HoneycombVertex :=
  listVertexAt start directions (lastMaximumIndex start directions)

theorem maximumPrefix_append_tail (start : HoneycombVertex) (directions : List (Fin 3)) :
    maximumPrefix start directions ++ maximumTail start directions = directions := by
  exact List.take_append_drop (lastMaximumIndex start directions).1 directions

theorem maximumPrefix_length (start : HoneycombVertex) (directions : List (Fin 3)) :
    (maximumPrefix start directions).length = (lastMaximumIndex start directions).1 := by
  rw [maximumPrefix, List.length_take, Nat.min_eq_left]
  omega

theorem maximumTail_length (start : HoneycombVertex) (directions : List (Fin 3)) :
    (maximumTail start directions).length =
      directions.length - (lastMaximumIndex start directions).1 := by
  exact List.length_drop

theorem listVertexAt_maximumPrefix (start : HoneycombVertex)
    (directions : List (Fin 3))
    (index : Fin ((maximumPrefix start directions).length + 1)) :
    listVertexAt start (maximumPrefix start directions) index =
      listVertexAt start directions
        ⟨index.1, by
          have indexLt := index.2
          have prefixLength := maximumPrefix_length start directions
          have _maximumLt := (lastMaximumIndex start directions).2
          omega⟩ := by
  unfold listVertexAt maximumPrefix
  rw [List.take_take, Nat.min_eq_left]
  have indexLt := index.2
  have prefixLength := maximumPrefix_length start directions
  omega

theorem listVertexAt_maximumTail (start : HoneycombVertex)
    (directions : List (Fin 3))
    (index : Fin ((maximumTail start directions).length + 1)) :
    listVertexAt (maximumVertex start directions) (maximumTail start directions) index =
      listVertexAt start directions
        ⟨(lastMaximumIndex start directions).1 + index.1, by
          have indexLt := index.2
          have tailLength := maximumTail_length start directions
          have maximumLt := (lastMaximumIndex start directions).2
          omega⟩ := by
  change endpointFrom
      (endpointFrom start (directions.take (lastMaximumIndex start directions).1))
        ((directions.drop (lastMaximumIndex start directions).1).take index.1) =
    endpointFrom start
      (directions.take ((lastMaximumIndex start directions).1 + index.1))
  rw [← endpointFrom_append]
  rw [← List.take_add]

theorem listSelfAvoiding_maximumPrefix {start : HoneycombVertex}
    {directions : List (Fin 3)} (selfAvoiding : ListSelfAvoiding start directions) :
    ListSelfAvoiding start (maximumPrefix start directions) := by
  intro left right verticesEqual
  apply Fin.ext
  apply Fin.ext_iff.mp (selfAvoiding (show
    listVertexAt start directions
        ⟨left.1, by
          have leftLt := left.2
          have prefixLength := maximumPrefix_length start directions
          have maximumLt := (lastMaximumIndex start directions).2
          omega⟩ =
      listVertexAt start directions
        ⟨right.1, by
          have rightLt := right.2
          have prefixLength := maximumPrefix_length start directions
          have maximumLt := (lastMaximumIndex start directions).2
          omega⟩ by
          rw [← listVertexAt_maximumPrefix, ← listVertexAt_maximumPrefix]
          exact verticesEqual))

theorem listSelfAvoiding_maximumTail {start : HoneycombVertex}
    {directions : List (Fin 3)} (selfAvoiding : ListSelfAvoiding start directions) :
    ListSelfAvoiding (maximumVertex start directions) (maximumTail start directions) := by
  intro left right verticesEqual
  apply Fin.ext
  have fullIndicesEqual := selfAvoiding (show
    listVertexAt start directions
        ⟨(lastMaximumIndex start directions).1 + left.1, by
          have leftLt := left.2
          have tailLength := maximumTail_length start directions
          have maximumLt := (lastMaximumIndex start directions).2
          omega⟩ =
      listVertexAt start directions
        ⟨(lastMaximumIndex start directions).1 + right.1, by
          have rightLt := right.2
          have tailLength := maximumTail_length start directions
          have maximumLt := (lastMaximumIndex start directions).2
          omega⟩ by
            rw [← listVertexAt_maximumTail, ← listVertexAt_maximumTail]
            exact verticesEqual)
  have valuesEqual := Fin.ext_iff.mp fullIndicesEqual
  exact Nat.add_left_cancel valuesEqual

theorem listSelfAvoiding_reflect {start : HoneycombVertex}
    {directions : List (Fin 3)} (selfAvoiding : ListSelfAvoiding start directions) :
    ListSelfAvoiding (reflect start) directions := by
  intro left right verticesEqual
  apply selfAvoiding
  apply reflectionEquiv.injective
  have reflectedEqual :
      reflect (listVertexAt start directions left) =
        reflect (listVertexAt start directions right) := by
    simpa [listVertexAt, reflect_endpointFrom] using verticesEqual
  exact reflectedEqual

theorem maximumPrefix_weakBridge {start : HoneycombVertex}
    {directions : List (Fin 3)} (directionsNonempty : directions ≠ [])
    (condition : IncreasingHalfSpaceCondition start directions) :
    IncreasingWeakBridgeCondition start (maximumPrefix start directions).get := by
  have maximumPos := lastMaximumIndex_pos directionsNonempty condition
  have startLtMaximum := condition.2 (lastMaximumIndex start directions) maximumPos
  have prefixSelfAvoiding := listSelfAvoiding_maximumPrefix condition.1
  have prefixDirectionsSelfAvoiding :
      IsSelfAvoiding (maximumPrefix start directions).get :=
    listSelfAvoiding_iff.mp prefixSelfAvoiding
  refine ⟨prefixDirectionsSelfAvoiding, ?_, ?_⟩
  · rw [List.ofFn_get]
    exact startLtMaximum
  · intro index
    let prefixIndex : Fin ((maximumPrefix start directions).length + 1) :=
      ⟨index.1, by simpa using index.2⟩
    let fullIndex : Fin (directions.length + 1) :=
      ⟨prefixIndex.1, by
        have prefixIndexLt := prefixIndex.2
        have prefixLength := maximumPrefix_length start directions
        have maximumLt := (lastMaximumIndex start directions).2
        omega⟩
    have vertexEq : vertexAtFrom start (maximumPrefix start directions).get index =
        listVertexAt start directions fullIndex := by
      unfold vertexAtFrom
      rw [List.ofFn_get]
      simpa [listVertexAt, prefixIndex, fullIndex] using
        listVertexAt_maximumPrefix start directions prefixIndex
    have finishEq : endpointFrom start
        (List.ofFn (maximumPrefix start directions).get) =
        maximumVertex start directions := by
      rw [List.ofFn_get]
      rfl
    rw [vertexEq, finishEq]
    constructor
    · by_cases indexZero : fullIndex.1 = 0
      · have vertexStart : listVertexAt start directions fullIndex = start := by
          simp [listVertexAt, indexZero]
        rw [vertexStart]
      · exact (condition.2 fullIndex (by omega)).le
    · exact horizontalCoordinate_le_lastMaximum start directions fullIndex

theorem maximumTail_reflected_halfSpace {start : HoneycombVertex}
    {directions : List (Fin 3)} (condition : IncreasingHalfSpaceCondition start directions) :
    IncreasingHalfSpaceCondition (reflect (maximumVertex start directions))
      (maximumTail start directions) := by
  refine ⟨listSelfAvoiding_reflect (listSelfAvoiding_maximumTail condition.1), ?_⟩
  intro index indexPos
  let fullIndex : Fin (directions.length + 1) :=
    ⟨(lastMaximumIndex start directions).1 + index.1, by
      have indexLt := index.2
      have tailLength := maximumTail_length start directions
      have maximumLt := (lastMaximumIndex start directions).2
      omega⟩
  have tailVertexEq := listVertexAt_maximumTail start directions index
  have fullAfterMaximum : lastMaximumIndex start directions < fullIndex := by
    apply Fin.mk_lt_mk.mpr
    change (lastMaximumIndex start directions).1 < fullIndex.1
    rw [show fullIndex.1 = (lastMaximumIndex start directions).1 + index.1 by rfl]
    exact Nat.lt_add_of_pos_right indexPos
  have fullLeMaximum := horizontalCoordinate_le_lastMaximum start directions fullIndex
  have fullLtMaximum : horizontalCoordinate (listVertexAt start directions fullIndex) <
      horizontalCoordinate (maximumVertex start directions) := by
    have maximumVertexEq : maximumVertex start directions =
        listVertexAt start directions (lastMaximumIndex start directions) := rfl
    rw [maximumVertexEq]
    by_contra notLt
    have coordinateEq : horizontalCoordinate (listVertexAt start directions fullIndex) =
        horizontalCoordinate
          (listVertexAt start directions (lastMaximumIndex start directions)) := by
      omega
    have indexLe := index_le_lastMaximum_of_coordinate_eq start directions fullIndex
      coordinateEq
    exact (not_le_of_gt fullAfterMaximum) indexLe
  have reflectedVertexEq :
      listVertexAt (reflect (maximumVertex start directions))
          (maximumTail start directions) index =
        reflect (listVertexAt (maximumVertex start directions)
          (maximumTail start directions) index) := by
    simp [listVertexAt, reflect_endpointFrom]
  have tailVertexFull : listVertexAt (maximumVertex start directions)
      (maximumTail start directions) index = listVertexAt start directions fullIndex := by
    simpa [fullIndex] using tailVertexEq
  rw [reflectedVertexEq, tailVertexFull, horizontalCoordinate_reflect,
    horizontalCoordinate_reflect]
  change 2 - horizontalCoordinate (maximumVertex start directions) <
    2 - horizontalCoordinate (listVertexAt start directions fullIndex)
  omega

noncomputable def halfSpaceSpan (start : HoneycombVertex)
    (directions : List (Fin 3)) : ℕ :=
  (horizontalCoordinate (maximumVertex start directions) -
    horizontalCoordinate start).toNat

theorem normalizedMaximumPrefixAtom_span {start : HoneycombVertex}
    {directions : List (Fin 3)} (directionsNonempty : directions ≠ [])
    (condition : IncreasingHalfSpaceCondition start directions) :
    decoratedBridgeSpan
        (normalizedBridgeAtom start (maximumPrefix start directions).get
          (maximumPrefix_weakBridge directionsNonempty condition)) =
      halfSpaceSpan start directions := by
  rw [normalizedBridgeAtom_span]
  unfold halfSpaceSpan maximumVertex listVertexAt
  rw [List.ofFn_get]
  rfl

theorem reflectedTail_span_lt {start : HoneycombVertex} {directions : List (Fin 3)}
    (directionsNonempty : directions ≠ [])
    (tailNonempty : maximumTail start directions ≠ [])
    (condition : IncreasingHalfSpaceCondition start directions) :
    halfSpaceSpan (reflect (maximumVertex start directions))
        (maximumTail start directions) < halfSpaceSpan start directions := by
  let tailStart := reflect (maximumVertex start directions)
  let tailDirections := maximumTail start directions
  have tailCondition : IncreasingHalfSpaceCondition tailStart tailDirections := by
    simpa [tailStart, tailDirections] using maximumTail_reflected_halfSpace condition
  have maximumPos := lastMaximumIndex_pos directionsNonempty condition
  have tailMaximumPos := lastMaximumIndex_pos tailNonempty tailCondition
  let tailMaximumIndex := lastMaximumIndex tailStart tailDirections
  let originalTailIndex : Fin (tailDirections.length + 1) :=
    ⟨tailMaximumIndex.1, by simpa [tailMaximumIndex] using tailMaximumIndex.2⟩
  let fullIndex : Fin (directions.length + 1) :=
    ⟨(lastMaximumIndex start directions).1 + originalTailIndex.1, by
      have tailLength := maximumTail_length start directions
      have originalTailLt := originalTailIndex.2
      have originalTailLt' : originalTailIndex.1 <
          (maximumTail start directions).length + 1 := by
        simpa [tailDirections] using originalTailLt
      have maximumLt := (lastMaximumIndex start directions).2
      omega⟩
  have tailVertexFull : listVertexAt (maximumVertex start directions)
      (maximumTail start directions) originalTailIndex =
        listVertexAt start directions fullIndex := by
    simpa [fullIndex] using listVertexAt_maximumTail start directions originalTailIndex
  have reflectedTailMaximum : maximumVertex tailStart tailDirections =
      reflect (listVertexAt start directions fullIndex) := by
    unfold maximumVertex
    have indexEq : lastMaximumIndex tailStart tailDirections = originalTailIndex := by
      apply Fin.ext
      rfl
    rw [indexEq]
    change listVertexAt (reflect (maximumVertex start directions))
        (maximumTail start directions) originalTailIndex = _
    rw [show listVertexAt (reflect (maximumVertex start directions))
        (maximumTail start directions) originalTailIndex =
      reflect (listVertexAt (maximumVertex start directions)
        (maximumTail start directions) originalTailIndex) by
          simp [listVertexAt, reflect_endpointFrom]]
    rw [tailVertexFull]
  have fullIndexPos : 0 < fullIndex.1 := by
    dsimp [fullIndex]
    omega
  have startLtFull := condition.2 fullIndex fullIndexPos
  have fullLeMaximum := horizontalCoordinate_le_lastMaximum start directions fullIndex
  have headDifferencePos : 0 < horizontalCoordinate (maximumVertex start directions) -
      horizontalCoordinate start := by
    have startLtMaximum := condition.2 (lastMaximumIndex start directions) maximumPos
    exact sub_pos.mpr startLtMaximum
  unfold halfSpaceSpan
  apply (Int.toNat_lt_toNat headDifferencePos).2
  rw [reflectedTailMaximum]
  simp only [horizontalCoordinate_reflect]
  omega

structure HalfSpaceDecomposition (start : HoneycombVertex)
    (directions : List (Fin 3)) where
  atoms : List DecoratedBridgeAtom
  decoded : atoms.flatMap decodedBridgeDirections = directions
  spansStrictlyDecreasing :
    atoms.Pairwise fun left right ↦ decoratedBridgeSpan right < decoratedBridgeSpan left
  spanBound : ∀ atom ∈ atoms, decoratedBridgeSpan atom ≤ halfSpaceSpan start directions
  atomsEmpty_iff : atoms = [] ↔ directions = []

theorem exists_halfSpaceDecomposition (start : HoneycombVertex)
    (directions : List (Fin 3)) (condition : IncreasingHalfSpaceCondition start directions) :
    Nonempty (HalfSpaceDecomposition start directions) := by
  induction lengthEq : directions.length using Nat.strong_induction_on generalizing start directions with
  | ind length inductionHypothesis =>
      subst length
      by_cases directionsEmpty : directions = []
      · subst directions
        exact ⟨⟨[], rfl, .nil, by simp, by simp⟩⟩
      · let prefixCondition := maximumPrefix_weakBridge directionsEmpty condition
        let headAtom := normalizedBridgeAtom start (maximumPrefix start directions).get
          prefixCondition
        let tailStart := reflect (maximumVertex start directions)
        let tailDirections := maximumTail start directions
        have tailCondition : IncreasingHalfSpaceCondition tailStart tailDirections := by
          simpa [tailStart, tailDirections] using maximumTail_reflected_halfSpace condition
        have tailLengthLt : tailDirections.length < directions.length := by
          have maximumPos := lastMaximumIndex_pos directionsEmpty condition
          dsimp [tailDirections]
          rw [maximumTail_length]
          omega
        obtain ⟨tailDecomposition⟩ :=
          inductionHypothesis tailDirections.length tailLengthLt tailStart tailDirections
            tailCondition rfl
        refine ⟨⟨headAtom :: tailDecomposition.atoms, ?_, ?_, ?_, ?_⟩⟩
        · rw [List.flatMap_cons, show decodedBridgeDirections headAtom =
              maximumPrefix start directions by
            dsimp [headAtom, prefixCondition]
            rw [decodedBridgeDirections_normalizedBridgeAtom, List.ofFn_get]]
          rw [tailDecomposition.decoded]
          exact maximumPrefix_append_tail start directions
        · rw [List.pairwise_cons]
          refine ⟨?_, tailDecomposition.spansStrictlyDecreasing⟩
          intro atom atomMem
          by_cases tailEmpty : tailDirections = []
          · have atomsEmpty := tailDecomposition.atomsEmpty_iff.mpr tailEmpty
            rw [atomsEmpty] at atomMem
            simp at atomMem
          have tailSpanLt : halfSpaceSpan tailStart tailDirections <
              halfSpaceSpan start directions := by
            simpa [tailStart, tailDirections] using
              reflectedTail_span_lt directionsEmpty tailEmpty condition
          have atomBound := tailDecomposition.spanBound atom atomMem
          have headSpan : decoratedBridgeSpan headAtom = halfSpaceSpan start directions := by
            dsimp [headAtom, prefixCondition]
            exact normalizedMaximumPrefixAtom_span directionsEmpty condition
          rw [headSpan]
          exact atomBound.trans_lt tailSpanLt
        · intro atom atomMem
          rw [List.mem_cons] at atomMem
          rcases atomMem with rfl | atomMem
          · rw [show decoratedBridgeSpan headAtom = halfSpaceSpan start directions by
              dsimp [headAtom, prefixCondition]
              exact normalizedMaximumPrefixAtom_span directionsEmpty condition]
          · by_cases tailEmpty : tailDirections = []
            · have atomsEmpty := tailDecomposition.atomsEmpty_iff.mpr tailEmpty
              rw [atomsEmpty] at atomMem
              simp at atomMem
            have tailSpanLt : halfSpaceSpan tailStart tailDirections <
                halfSpaceSpan start directions := by
              simpa [tailStart, tailDirections] using
                reflectedTail_span_lt directionsEmpty tailEmpty condition
            exact (tailDecomposition.spanBound atom atomMem).trans tailSpanLt.le
        · constructor
          · intro impossible
            simp at impossible
          · intro directionsEq
            exact (directionsEmpty directionsEq).elim

noncomputable def lastMinimumIndex (start : HoneycombVertex)
    (directions : List (Fin 3)) : Fin (directions.length + 1) :=
  lastMaximumIndex (reflect start) directions

noncomputable def minimumPrefix (start : HoneycombVertex)
    (directions : List (Fin 3)) : List (Fin 3) :=
  maximumPrefix (reflect start) directions

noncomputable def minimumTail (start : HoneycombVertex)
    (directions : List (Fin 3)) : List (Fin 3) :=
  maximumTail (reflect start) directions

noncomputable def minimumVertex (start : HoneycombVertex)
    (directions : List (Fin 3)) : HoneycombVertex :=
  listVertexAt start directions (lastMinimumIndex start directions)

theorem listVertexAt_reflect (start : HoneycombVertex) (directions : List (Fin 3))
    (index : Fin (directions.length + 1)) :
    listVertexAt (reflect start) directions index =
      reflect (listVertexAt start directions index) := by
  simp [listVertexAt, reflect_endpointFrom]

theorem maximumVertex_reflect_eq_minimumVertex (start : HoneycombVertex)
    (directions : List (Fin 3)) :
    maximumVertex (reflect start) directions = reflect (minimumVertex start directions) := by
  unfold maximumVertex minimumVertex lastMinimumIndex
  exact listVertexAt_reflect start directions _

theorem minimumPrefix_append_tail (start : HoneycombVertex)
    (directions : List (Fin 3)) :
    minimumPrefix start directions ++ minimumTail start directions = directions := by
  exact maximumPrefix_append_tail (reflect start) directions

theorem minimumPrefix_length (start : HoneycombVertex) (directions : List (Fin 3)) :
    (minimumPrefix start directions).length = (lastMinimumIndex start directions).1 := by
  exact maximumPrefix_length (reflect start) directions

theorem minimumTail_length (start : HoneycombVertex) (directions : List (Fin 3)) :
    (minimumTail start directions).length =
      directions.length - (lastMinimumIndex start directions).1 := by
  exact maximumTail_length (reflect start) directions

theorem minimumCoordinate_le (start : HoneycombVertex) (directions : List (Fin 3))
    (index : Fin (directions.length + 1)) :
    horizontalCoordinate (minimumVertex start directions) ≤
      horizontalCoordinate (listVertexAt start directions index) := by
  have reflectedLe := horizontalCoordinate_le_lastMaximum (reflect start) directions index
  change horizontalCoordinate (listVertexAt (reflect start) directions index) ≤
    horizontalCoordinate (maximumVertex (reflect start) directions) at reflectedLe
  rw [listVertexAt_reflect, maximumVertex_reflect_eq_minimumVertex,
    horizontalCoordinate_reflect, horizontalCoordinate_reflect] at reflectedLe
  omega

theorem index_le_lastMinimum_of_coordinate_eq (start : HoneycombVertex)
    (directions : List (Fin 3)) (index : Fin (directions.length + 1))
    (coordinateEq : horizontalCoordinate (listVertexAt start directions index) =
      horizontalCoordinate (minimumVertex start directions)) :
    index ≤ lastMinimumIndex start directions := by
  apply index_le_lastMaximum_of_coordinate_eq (reflect start) directions index
  change horizontalCoordinate (listVertexAt (reflect start) directions index) =
    horizontalCoordinate (maximumVertex (reflect start) directions)
  rw [listVertexAt_reflect, maximumVertex_reflect_eq_minimumVertex,
    horizontalCoordinate_reflect, horizontalCoordinate_reflect, coordinateEq]

theorem listVertexAt_minimumTail (start : HoneycombVertex)
    (directions : List (Fin 3))
    (index : Fin ((minimumTail start directions).length + 1)) :
    listVertexAt (minimumVertex start directions) (minimumTail start directions) index =
      listVertexAt start directions
        ⟨(lastMinimumIndex start directions).1 + index.1, by
          have indexLt := index.2
          have tailLength := minimumTail_length start directions
          have minimumLt := (lastMinimumIndex start directions).2
          omega⟩ := by
  change endpointFrom
      (endpointFrom start (directions.take (lastMinimumIndex start directions).1))
        ((directions.drop (lastMinimumIndex start directions).1).take index.1) =
    endpointFrom start
      (directions.take ((lastMinimumIndex start directions).1 + index.1))
  rw [← endpointFrom_append, ← List.take_add]

theorem minimumTail_halfSpace {start : HoneycombVertex} {directions : List (Fin 3)}
    (selfAvoiding : ListSelfAvoiding start directions) :
    IncreasingHalfSpaceCondition (minimumVertex start directions)
      (minimumTail start directions) := by
  have reflectedSelfAvoiding := listSelfAvoiding_reflect selfAvoiding
  have reflectedTailSelfAvoiding := listSelfAvoiding_maximumTail reflectedSelfAvoiding
  have tailSelfAvoidingAtMinimum := listSelfAvoiding_reflect reflectedTailSelfAvoiding
  rw [maximumVertex_reflect_eq_minimumVertex, reflect_reflect] at tailSelfAvoidingAtMinimum
  refine ⟨tailSelfAvoidingAtMinimum, ?_⟩
  intro index indexPos
  let fullIndex : Fin (directions.length + 1) :=
    ⟨(lastMinimumIndex start directions).1 + index.1, by
      have indexLt := index.2
      have tailLength := minimumTail_length start directions
      have minimumLt := (lastMinimumIndex start directions).2
      omega⟩
  have vertexFull : listVertexAt (minimumVertex start directions)
      (minimumTail start directions) index = listVertexAt start directions fullIndex := by
    simpa [fullIndex] using listVertexAt_minimumTail start directions index
  rw [vertexFull]
  have minimumLe := minimumCoordinate_le start directions fullIndex
  apply lt_of_le_of_ne minimumLe
  intro coordinateEq
  have indexLe := index_le_lastMinimum_of_coordinate_eq start directions fullIndex
    coordinateEq.symm
  have indexGt : lastMinimumIndex start directions < fullIndex := by
    apply Fin.mk_lt_mk.mpr
    change (lastMinimumIndex start directions).1 < fullIndex.1
    rw [show fullIndex.1 = (lastMinimumIndex start directions).1 + index.1 by rfl]
    exact Nat.lt_add_of_pos_right indexPos
  exact (not_le_of_gt indexGt) indexLe

def strictLowerVertex (vertex : HoneycombVertex) : HoneycombVertex :=
  if vertex.side then step vertex 0 else lowerExtension vertex

def strictLowerDirection (vertex : HoneycombVertex) : Fin 3 :=
  if vertex.side then 0 else 1

theorem step_strictLowerVertex (vertex : HoneycombVertex) :
    step (strictLowerVertex vertex) (strictLowerDirection vertex) = vertex := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> norm_num [strictLowerVertex, strictLowerDirection,
    lowerExtension, step, step_same_direction]

theorem strictLowerVertex_coordinate_lt (vertex : HoneycombVertex) :
    horizontalCoordinate (strictLowerVertex vertex) < horizontalCoordinate vertex := by
  rcases vertex with ⟨x, y, side⟩
  cases side with
  | false =>
      norm_num [strictLowerVertex, lowerExtension, step, horizontalCoordinate, boolInt]
      omega
  | true =>
      norm_num [strictLowerVertex, lowerExtension, step, horizontalCoordinate, boolInt]

noncomputable def reverseHalfSpaceDirections (start : HoneycombVertex)
    (directions : List (Fin 3)) : List (Fin 3) :=
  strictLowerDirection (minimumVertex start directions) ::
    (minimumPrefix start directions).reverse

noncomputable def reverseHalfSpaceStart (start : HoneycombVertex)
    (directions : List (Fin 3)) : HoneycombVertex :=
  strictLowerVertex (minimumVertex start directions)

theorem listVertexAt_minimumPrefix (start : HoneycombVertex)
    (directions : List (Fin 3))
    (index : Fin ((minimumPrefix start directions).length + 1)) :
    listVertexAt start (minimumPrefix start directions) index =
      listVertexAt start directions
        ⟨index.1, by
          have indexLt := index.2
          have prefixLength := minimumPrefix_length start directions
          have _minimumLt := (lastMinimumIndex start directions).2
          omega⟩ := by
  unfold listVertexAt minimumPrefix maximumPrefix
  rw [List.take_take, Nat.min_eq_left]
  have indexLt := index.2
  have prefixLength := minimumPrefix_length start directions
  unfold lastMinimumIndex at prefixLength
  omega

theorem minimumPrefix_endpoint (start : HoneycombVertex)
    (directions : List (Fin 3)) :
    endpointFrom start (minimumPrefix start directions) =
      minimumVertex start directions := by
  rfl

theorem reverseHalfSpace_condition {start : HoneycombVertex}
    {directions : List (Fin 3)} (selfAvoiding : ListSelfAvoiding start directions) :
    IncreasingHalfSpaceCondition (reverseHalfSpaceStart start directions)
      (reverseHalfSpaceDirections start directions) := by
  let prefixList := minimumPrefix start directions
  let minVertex := minimumVertex start directions
  let lower := strictLowerVertex minVertex
  let lowerDirection := strictLowerDirection minVertex
  let reversed := reverseDirections prefixList.get
  have prefixListSelfAvoidingReflected :=
    listSelfAvoiding_maximumPrefix (listSelfAvoiding_reflect selfAvoiding)
  have prefixListSelfAvoiding : IsSelfAvoiding prefixList.get := by
    apply listSelfAvoiding_iff.mp
    simpa [prefixList, minimumPrefix] using prefixListSelfAvoidingReflected
  have reversedSelfAvoiding : IsSelfAvoiding reversed := by
    exact isSelfAvoiding_reverseDirections prefixListSelfAvoiding
  have minimumEndpoint : endpointFrom start (List.ofFn prefixList.get) = minVertex := by
    rw [List.ofFn_get]
    exact minimumPrefix_endpoint start directions
  have lowerStep : step lower lowerDirection = minVertex := by
    exact step_strictLowerVertex minVertex
  have lowerFresh : ∀ index : Fin (prefixList.length + 1),
      lower ≠ vertexAtFrom minVertex reversed index := by
    intro index verticesEqual
    have reverseVertex := vertexAtFrom_reverseDirections start prefixList.get index
    rw [minimumEndpoint] at reverseVertex
    let prefixListIndex : Fin (prefixList.length + 1) := index.rev
    have prefixListIndexBound :
        prefixListIndex.1 < (minimumPrefix start directions).length + 1 := by
      simpa [prefixList] using prefixListIndex.2
    let fullIndex : Fin (directions.length + 1) :=
      ⟨prefixListIndex.1, by
        have prefixListLength := minimumPrefix_length start directions
        have minimumLt := (lastMinimumIndex start directions).2
        omega⟩
    have prefixListVertexFull : vertexAtFrom start prefixList.get prefixListIndex =
        listVertexAt start directions fullIndex := by
      change endpointFrom start ((List.ofFn prefixList.get).take prefixListIndex.1) = _
      rw [List.ofFn_get]
      change listVertexAt start prefixList prefixListIndex = _
      convert listVertexAt_minimumPrefix start directions prefixListIndex using 1
    have minimumLe : horizontalCoordinate minVertex ≤
        horizontalCoordinate (listVertexAt start directions fullIndex) := by
      simpa [minVertex] using minimumCoordinate_le start directions fullIndex
    have lowerLt : horizontalCoordinate lower < horizontalCoordinate minVertex := by
      simpa [lower] using strictLowerVertex_coordinate_lt minVertex
    rw [reverseVertex] at verticesEqual
    have prefixListIndexEq : prefixListIndex = index.rev := by
      apply Fin.ext
      rfl
    rw [← prefixListIndexEq] at verticesEqual
    rw [prefixListVertexFull] at verticesEqual
    have coordinatesEqual := congrArg horizontalCoordinate verticesEqual
    omega
  have prependedSelfAvoiding : IsSelfAvoiding (prependDirection lowerDirection reversed) := by
    apply isSelfAvoiding_prependDirection reversedSelfAvoiding
    rw [lowerStep]
    exact lowerFresh
  have directionsListEq : reverseHalfSpaceDirections start directions =
      List.ofFn (prependDirection lowerDirection reversed) := by
    rw [ofFn_prependDirection, ofFn_reverseDirections, List.ofFn_get]
    rfl
  have listSelfAvoiding : ListSelfAvoiding lower
      (reverseHalfSpaceDirections start directions) := by
    apply listSelfAvoiding_iff.mpr
    apply isSelfAvoiding_of_ofFn_eq
      (rightSelfAvoiding := prependedSelfAvoiding)
    rw [List.ofFn_get, directionsListEq]
  refine ⟨by simpa [reverseHalfSpaceStart, lower, minVertex] using listSelfAvoiding, ?_⟩
  intro index indexPos
  have directionsLength : (reverseHalfSpaceDirections start directions).length =
      prefixList.length + 1 := by
    rw [directionsListEq, List.length_ofFn]
  let reverseIndex : Fin (prefixList.length + 1) := ⟨index.1 - 1, by
    have indexLt := index.2
    omega⟩
  have indexEq : index.1 = reverseIndex.1 + 1 := by
    dsimp [reverseIndex]
    omega
  have pathEq : listVertexAt lower (reverseHalfSpaceDirections start directions) index =
      vertexAtFrom minVertex reversed reverseIndex := by
    unfold listVertexAt vertexAtFrom
    change endpointFrom lower
        ((lowerDirection :: prefixList.reverse).take index.1) =
      endpointFrom minVertex ((List.ofFn reversed).take reverseIndex.1)
    rw [indexEq, List.take_succ_cons]
    change endpointFrom (step lower lowerDirection)
        (prefixList.reverse.take reverseIndex.1) = _
    rw [lowerStep]
    simp [reversed]
  rw [show reverseHalfSpaceStart start directions = lower by rfl, pathEq]
  have reverseVertex := vertexAtFrom_reverseDirections start prefixList.get reverseIndex
  rw [minimumEndpoint] at reverseVertex
  let prefixListIndex : Fin (prefixList.length + 1) := reverseIndex.rev
  have prefixListIndexBound :
      prefixListIndex.1 < (minimumPrefix start directions).length + 1 := by
    simpa [prefixList] using prefixListIndex.2
  let fullIndex : Fin (directions.length + 1) :=
    ⟨prefixListIndex.1, by
      have prefixListLength := minimumPrefix_length start directions
      have minimumLt := (lastMinimumIndex start directions).2
      omega⟩
  have prefixListVertexFull : vertexAtFrom start prefixList.get prefixListIndex =
      listVertexAt start directions fullIndex := by
    change endpointFrom start ((List.ofFn prefixList.get).take prefixListIndex.1) = _
    rw [List.ofFn_get]
    change listVertexAt start prefixList prefixListIndex = _
    convert listVertexAt_minimumPrefix start directions prefixListIndex using 1
  rw [reverseVertex]
  have prefixListIndexEq : prefixListIndex = reverseIndex.rev := by
    apply Fin.ext
    rfl
  rw [← prefixListIndexEq]
  rw [prefixListVertexFull]
  exact (strictLowerVertex_coordinate_lt minVertex).trans_le
    (minimumCoordinate_le start directions fullIndex)

def WeakBridgeCondition {n : ℕ} (increasing : Bool) (start : HoneycombVertex)
    (directions : Fin n → Fin 3) : Prop :=
  IsSelfAvoiding directions ∧
    let orientedStart := orientedVertex increasing start
    let orientedEnd := orientedVertex increasing
      (vertexAtFrom start directions (Fin.last n))
    horizontalCoordinate orientedStart < horizontalCoordinate orientedEnd ∧
      ∀ index : Fin (n + 1),
        horizontalCoordinate orientedStart ≤
          horizontalCoordinate
            (orientedVertex increasing (vertexAtFrom start directions index)) ∧
        horizontalCoordinate
            (orientedVertex increasing (vertexAtFrom start directions index)) ≤
          horizontalCoordinate orientedEnd

theorem list_eq_of_toFinset_eq_of_pairwise_key_lt {α β : Type*} [DecidableEq α]
    [LinearOrder β] (key : α → β) :
    ∀ {left right : List α},
      left.Pairwise (fun first second ↦ key second < key first) →
      right.Pairwise (fun first second ↦ key second < key first) →
      left.toFinset = right.toFinset → left = right := by
  intro left
  induction left with
  | nil =>
      intro right _ _ selectionsEqual
      have rightEmpty : right.toFinset = ∅ := selectionsEqual.symm
      simpa using rightEmpty
  | cons first rest inductionHypothesis =>
      intro right leftPairwise rightPairwise selectionsEqual
      cases right with
      | nil => simp at selectionsEqual
      | cons second remaining =>
          have firstMemRight : first ∈ second :: remaining := by
            simpa using congrArg (fun selection ↦ first ∈ selection) selectionsEqual
          have secondMemLeft : second ∈ first :: rest := by
            simpa using congrArg (fun selection ↦ second ∈ selection) selectionsEqual.symm
          have headsEqual : first = second := by
            rcases List.mem_cons.mp firstMemRight with rfl | firstMemRemaining
            · rfl
            rcases List.mem_cons.mp secondMemLeft with headsEqual | secondMemRest
            · exact headsEqual.symm
            have firstLtSecond :=
              (List.pairwise_cons.mp rightPairwise).1 first firstMemRemaining
            have secondLtFirst :=
              (List.pairwise_cons.mp leftPairwise).1 second secondMemRest
            exact (lt_asymm firstLtSecond secondLtFirst).elim
          subst second
          have firstNotMemRest : first ∉ rest := by
            exact (List.nodup_cons.mp leftPairwise.nodup).1
          have firstNotMemRemaining : first ∉ remaining := by
            exact (List.nodup_cons.mp rightPairwise.nodup).1
          have tailsEqual : rest.toFinset = remaining.toFinset := by
            have erased := congrArg (Finset.erase · first) selectionsEqual
            simpa [firstNotMemRest, firstNotMemRemaining] using erased
          congr 1
          exact inductionHypothesis leftPairwise.tail rightPairwise.tail tailsEqual

structure ArmDecomposition where
  positivePieces : List DecoratedBridgeAtom
  zeroPiece : Option ZeroWidthBridgeCode
  widthsStrictlyDecreasing :
    positivePieces.Pairwise fun left right ↦
      decoratedBridgeSpan right < decoratedBridgeSpan left

structure ReverseArmDecomposition where
  positivePieces : List DecoratedBridgeAtom
  zeroPiece : Option ZeroWidthBridgeCode
  widthsStrictlyIncreasing :
    positivePieces.Pairwise fun left right ↦
      decoratedBridgeSpan left < decoratedBridgeSpan right

structure TwoArmDecomposition where
  reverseArm : ReverseArmDecomposition
  forwardArm : ArmDecomposition

theorem ArmDecomposition.positivePieces_nodup (arm : ArmDecomposition) :
    arm.positivePieces.Nodup := by
  apply arm.widthsStrictlyDecreasing.imp
  intro left right widthLt piecesEqual
  subst right
  exact (Nat.lt_irrefl _ widthLt).elim

theorem ReverseArmDecomposition.positivePieces_nodup
    (arm : ReverseArmDecomposition) : arm.positivePieces.Nodup := by
  apply arm.widthsStrictlyIncreasing.imp
  intro left right widthLt piecesEqual
  subst right
  exact (Nat.lt_irrefl _ widthLt).elim

noncomputable def TwoArmDecomposition.selectionCode
    (decomposition : TwoArmDecomposition) : TwoArmSelectionCode :=
  ((decomposition.reverseArm.zeroPiece, decomposition.forwardArm.zeroPiece),
    (decomposition.reverseArm.positivePieces.toFinset,
      decomposition.forwardArm.positivePieces.toFinset))

theorem ArmDecomposition.mem_positiveSelection_iff
    (arm : ArmDecomposition) (atom : DecoratedBridgeAtom) :
    atom ∈ arm.positivePieces.toFinset ↔ atom ∈ arm.positivePieces := by
  simp

theorem ReverseArmDecomposition.mem_positiveSelection_iff
    (arm : ReverseArmDecomposition) (atom : DecoratedBridgeAtom) :
    atom ∈ arm.positivePieces.toFinset ↔ atom ∈ arm.positivePieces := by
  simp

theorem ArmDecomposition.card_positiveSelection (arm : ArmDecomposition) :
    arm.positivePieces.toFinset.card = arm.positivePieces.length := by
  exact List.toFinset_card_of_nodup arm.positivePieces_nodup

theorem ReverseArmDecomposition.card_positiveSelection
    (arm : ReverseArmDecomposition) :
    arm.positivePieces.toFinset.card = arm.positivePieces.length := by
  exact List.toFinset_card_of_nodup arm.positivePieces_nodup

theorem ArmDecomposition.eq_of_zeroPiece_eq_of_selection_eq
    (left right : ArmDecomposition)
    (zeroEqual : left.zeroPiece = right.zeroPiece)
    (selectionEqual : left.positivePieces.toFinset = right.positivePieces.toFinset) :
    left = right := by
  rcases left with ⟨leftPieces, leftZero, leftStrict⟩
  rcases right with ⟨rightPieces, rightZero, rightStrict⟩
  simp only at zeroEqual selectionEqual
  subst rightZero
  have piecesEqual : leftPieces = rightPieces :=
    list_eq_of_toFinset_eq_of_pairwise_key_lt decoratedBridgeSpan
      leftStrict rightStrict selectionEqual
  subst rightPieces
  rfl

theorem ReverseArmDecomposition.eq_of_zeroPiece_eq_of_selection_eq
    (left right : ReverseArmDecomposition)
    (zeroEqual : left.zeroPiece = right.zeroPiece)
    (selectionEqual : left.positivePieces.toFinset = right.positivePieces.toFinset) :
    left = right := by
  rcases left with ⟨leftPieces, leftZero, leftStrict⟩
  rcases right with ⟨rightPieces, rightZero, rightStrict⟩
  simp only at zeroEqual selectionEqual
  subst rightZero
  have leftStrictDual : leftPieces.Pairwise fun left right ↦
      OrderDual.toDual (decoratedBridgeSpan right) <
        OrderDual.toDual (decoratedBridgeSpan left) := by
    simpa using leftStrict
  have rightStrictDual : rightPieces.Pairwise fun left right ↦
      OrderDual.toDual (decoratedBridgeSpan right) <
        OrderDual.toDual (decoratedBridgeSpan left) := by
    simpa using rightStrict
  have piecesEqual : leftPieces = rightPieces :=
    list_eq_of_toFinset_eq_of_pairwise_key_lt
      (fun atom ↦ OrderDual.toDual (decoratedBridgeSpan atom))
      leftStrictDual rightStrictDual selectionEqual
  subst rightPieces
  rfl

theorem TwoArmDecomposition.selectionCode_injective :
    Function.Injective TwoArmDecomposition.selectionCode := by
  intro left right codesEqual
  have reverseZeroEqual : left.reverseArm.zeroPiece = right.reverseArm.zeroPiece := by
    exact congrArg (fun code ↦ code.1.1) codesEqual
  have forwardZeroEqual : left.forwardArm.zeroPiece = right.forwardArm.zeroPiece := by
    exact congrArg (fun code ↦ code.1.2) codesEqual
  have reverseSelectionEqual :
      left.reverseArm.positivePieces.toFinset =
        right.reverseArm.positivePieces.toFinset := by
    exact congrArg (fun code ↦ code.2.1) codesEqual
  have forwardSelectionEqual :
      left.forwardArm.positivePieces.toFinset =
        right.forwardArm.positivePieces.toFinset := by
    exact congrArg (fun code ↦ code.2.2) codesEqual
  have reverseEqual := ReverseArmDecomposition.eq_of_zeroPiece_eq_of_selection_eq
    left.reverseArm right.reverseArm reverseZeroEqual reverseSelectionEqual
  have forwardEqual := ArmDecomposition.eq_of_zeroPiece_eq_of_selection_eq
    left.forwardArm right.forwardArm forwardZeroEqual forwardSelectionEqual
  cases left
  cases right
  simp_all

def TwoArmDecomposition.decodedDirections
    (decomposition : TwoArmDecomposition) : List (Fin 3) :=
  (decomposition.reverseArm.positivePieces.reverse.flatMap
      decodedBridgeDirections).tail.reverse ++
    decomposition.forwardArm.positivePieces.flatMap decodedBridgeDirections

def TwoArmDecomposition.armDirectionLength
    (decomposition : TwoArmDecomposition) : ℕ :=
  (decomposition.reverseArm.positivePieces.reverse.flatMap
      decodedBridgeDirections).length +
    (decomposition.forwardArm.positivePieces.flatMap decodedBridgeDirections).length

theorem exists_twoArmDecomposition (start : HoneycombVertex)
    (directions : List (Fin 3)) (selfAvoiding : ListSelfAvoiding start directions) :
    ∃ decomposition : TwoArmDecomposition,
      decomposition.decodedDirections = directions ∧
        decomposition.armDirectionLength = directions.length + 1 := by
  obtain ⟨reverseDecomposition⟩ := exists_halfSpaceDecomposition
    (reverseHalfSpaceStart start directions)
    (reverseHalfSpaceDirections start directions)
    (reverseHalfSpace_condition selfAvoiding)
  obtain ⟨forwardDecomposition⟩ := exists_halfSpaceDecomposition
    (minimumVertex start directions) (minimumTail start directions)
    (minimumTail_halfSpace selfAvoiding)
  let decomposition : TwoArmDecomposition :=
    { reverseArm :=
        { positivePieces := reverseDecomposition.atoms.reverse
          zeroPiece := none
          widthsStrictlyIncreasing := by
            exact List.pairwise_reverse.mpr reverseDecomposition.spansStrictlyDecreasing }
      forwardArm :=
        { positivePieces := forwardDecomposition.atoms
          zeroPiece := none
          widthsStrictlyDecreasing := forwardDecomposition.spansStrictlyDecreasing } }
  refine ⟨decomposition, ?_, ?_⟩
  · change (reverseDecomposition.atoms.reverse.reverse.flatMap
        decodedBridgeDirections).tail.reverse ++
      forwardDecomposition.atoms.flatMap decodedBridgeDirections = directions
    rw [List.reverse_reverse, reverseDecomposition.decoded, forwardDecomposition.decoded]
    change (strictLowerDirection (minimumVertex start directions) ::
        (minimumPrefix start directions).reverse).tail.reverse ++
      minimumTail start directions = directions
    simpa using minimumPrefix_append_tail start directions
  · change (reverseDecomposition.atoms.reverse.reverse.flatMap
        decodedBridgeDirections).length +
      (forwardDecomposition.atoms.flatMap decodedBridgeDirections).length =
        directions.length + 1
    rw [List.reverse_reverse, reverseDecomposition.decoded, forwardDecomposition.decoded]
    simp only [reverseHalfSpaceDirections, List.length_cons, List.length_reverse]
    have prefixLength := minimumPrefix_length start directions
    have tailLength := minimumTail_length start directions
    omega

noncomputable def twoArmDecompositionFor (start : HoneycombVertex)
    (directions : List (Fin 3)) (selfAvoiding : ListSelfAvoiding start directions) :
    TwoArmDecomposition :=
  Classical.choose (exists_twoArmDecomposition start directions selfAvoiding)

theorem twoArmDecompositionFor_decoded (start : HoneycombVertex)
    (directions : List (Fin 3)) (selfAvoiding : ListSelfAvoiding start directions) :
    (twoArmDecompositionFor start directions selfAvoiding).decodedDirections = directions :=
  (Classical.choose_spec (exists_twoArmDecomposition start directions selfAvoiding)).1

theorem twoArmDecompositionFor_armDirectionLength (start : HoneycombVertex)
    (directions : List (Fin 3)) (selfAvoiding : ListSelfAvoiding start directions) :
    (twoArmDecompositionFor start directions selfAvoiding).armDirectionLength =
      directions.length + 1 :=
  (Classical.choose_spec (exists_twoArmDecomposition start directions selfAvoiding)).2

abbrev FixedStartWalkEntry (startEdge : HoneycombEdge) :=
  Σ length : ℕ, { walk : MidEdgeWalkData length //
    walk ∈ midEdgeWalks startEdge length }

abbrev FixedStartCode := (Bool × Fin 3) × TwoArmSelectionCode

theorem fixedStartWalkEntry_valid (startEdge : HoneycombEdge)
    (entry : FixedStartWalkEntry startEdge) :
    IsValidMidEdgeWalk startEdge entry.2.1 := by
  have entryMem : entry.2.1 ∈ midEdgeWalks startEdge entry.1 := entry.2.2
  unfold midEdgeWalks at entryMem
  exact (Finset.mem_filter.mp entryMem).2

theorem fixedStartWalkEntry_listSelfAvoiding (startEdge : HoneycombEdge)
    (entry : FixedStartWalkEntry startEdge) :
    ListSelfAvoiding (entry.2.1.startVertex startEdge)
      (List.ofFn entry.2.1.directions) := by
  apply listSelfAvoiding_iff.mpr
  apply isSelfAvoiding_of_ofFn_eq
    (rightSelfAvoiding := (fixedStartWalkEntry_valid startEdge entry).1)
  rw [List.ofFn_get]

noncomputable def fixedStartCode (startEdge : HoneycombEdge)
    (entry : FixedStartWalkEntry startEdge) : FixedStartCode :=
  let walk := entry.2.1
  let selfAvoiding : ListSelfAvoiding (walk.startVertex startEdge)
      (List.ofFn walk.directions) :=
    fixedStartWalkEntry_listSelfAvoiding startEdge entry
  ((walk.startAtTrueEndpoint, walk.endDirection),
    (twoArmDecompositionFor (walk.startVertex startEdge)
      (List.ofFn walk.directions) selfAvoiding).selectionCode)

theorem fixedStartCode_injective (startEdge : HoneycombEdge) :
    Function.Injective (fixedStartCode startEdge) := by
  rintro ⟨leftLength, ⟨leftWalk, leftMem⟩⟩
    ⟨rightLength, ⟨rightWalk, rightMem⟩⟩ codesEqual
  let leftEntry : FixedStartWalkEntry startEdge :=
    ⟨leftLength, ⟨leftWalk, leftMem⟩⟩
  let rightEntry : FixedStartWalkEntry startEdge :=
    ⟨rightLength, ⟨rightWalk, rightMem⟩⟩
  let leftSelfAvoiding : ListSelfAvoiding (leftWalk.startVertex startEdge)
      (List.ofFn leftWalk.directions) :=
    fixedStartWalkEntry_listSelfAvoiding startEdge leftEntry
  let rightSelfAvoiding : ListSelfAvoiding (rightWalk.startVertex startEdge)
      (List.ofFn rightWalk.directions) :=
    fixedStartWalkEntry_listSelfAvoiding startEdge rightEntry
  let leftDecomposition := twoArmDecompositionFor (leftWalk.startVertex startEdge)
    (List.ofFn leftWalk.directions) leftSelfAvoiding
  let rightDecomposition := twoArmDecompositionFor (rightWalk.startVertex startEdge)
    (List.ofFn rightWalk.directions) rightSelfAvoiding
  have startSidesEqual : leftWalk.startAtTrueEndpoint = rightWalk.startAtTrueEndpoint :=
    congrArg (fun code ↦ code.1.1) codesEqual
  have endDirectionsEqual : leftWalk.endDirection = rightWalk.endDirection :=
    congrArg (fun code ↦ code.1.2) codesEqual
  have selectionsEqual : leftDecomposition.selectionCode =
      rightDecomposition.selectionCode := by
    exact congrArg Prod.snd codesEqual
  have decompositionsEqual : leftDecomposition = rightDecomposition :=
    TwoArmDecomposition.selectionCode_injective selectionsEqual
  have directionListsEqual : List.ofFn leftWalk.directions =
      List.ofFn rightWalk.directions := by
    rw [← twoArmDecompositionFor_decoded (leftWalk.startVertex startEdge)
      (List.ofFn leftWalk.directions) leftSelfAvoiding]
    rw [← twoArmDecompositionFor_decoded (rightWalk.startVertex startEdge)
      (List.ofFn rightWalk.directions) rightSelfAvoiding]
    exact congrArg TwoArmDecomposition.decodedDirections decompositionsEqual
  have lengthsEqual : leftLength = rightLength := by
    simpa using congrArg List.length directionListsEqual
  subst rightLength
  have directionsEqual : leftWalk.directions = rightWalk.directions :=
    List.ofFn_injective directionListsEqual
  have walksEqual : leftWalk = rightWalk := by
    cases leftWalk
    cases rightWalk
    simp_all
  subst rightWalk
  rfl

theorem criticalFugacity_lt_one : criticalFugacity < 1 := by
  rw [criticalFugacity, div_lt_one (by positivity)]
  apply (Real.lt_sqrt (by norm_num)).2
  nlinarith [Real.sqrt_nonneg 2]

theorem normalizedBridgeLength_le_decodedLength_add_two
    (atom : DecoratedBridgeAtom) :
    atom.2.2.1 ≤ (decodedBridgeDirections atom).length + 2 := by
  unfold decodedBridgeDirections
  cases atom.1.1 <;> cases atom.1.2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_dropLast,
      List.length_tail, List.length_ofFn] <;>
    omega

theorem decodedBridgeWeight_le {x : ℝ} (x_pos : 0 < x) (x_le_one : x ≤ 1)
    (atom : DecoratedBridgeAtom) :
    x ^ (decodedBridgeDirections atom).length ≤ decoratedBridgeAtomWeight x atom := by
  have exponentLe : atom.2.2.1 + 1 ≤
      (decodedBridgeDirections atom).length + 3 := by
    have lengthLe := normalizedBridgeLength_le_decodedLength_add_two atom
    omega
  have powerLe : x ^ ((decodedBridgeDirections atom).length + 3) ≤
      x ^ (atom.2.2.1 + 1) :=
    pow_le_pow_of_le_one x_pos.le x_le_one exponentLe
  calc
    x ^ (decodedBridgeDirections atom).length =
        x⁻¹ ^ 3 * x ^ ((decodedBridgeDirections atom).length + 3) := by
      rw [pow_add]
      field_simp
    _ ≤ x⁻¹ ^ 3 * x ^ (atom.2.2.1 + 1) :=
      mul_le_mul_of_nonneg_left powerLe (pow_nonneg (inv_nonneg.mpr x_pos.le) 3)
    _ = decoratedBridgeAtomWeight x atom := rfl

theorem decodedBridgeListWeight_le {x : ℝ} (x_pos : 0 < x) (x_le_one : x ≤ 1) :
    ∀ atoms : List DecoratedBridgeAtom,
      x ^ (atoms.flatMap decodedBridgeDirections).length ≤
        (atoms.map (decoratedBridgeAtomWeight x)).prod := by
  intro atoms
  induction atoms with
  | nil => simp
  | cons atom rest inductionHypothesis =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.prod_cons,
        pow_add]
      exact mul_le_mul (decodedBridgeWeight_le x_pos x_le_one atom) inductionHypothesis
        (pow_nonneg x_pos.le _) (mul_nonneg
          (pow_nonneg (inv_nonneg.mpr x_pos.le) 3)
          (pow_nonneg x_pos.le _))

theorem decodedBridgeSelectionWeight_le {x : ℝ} (x_pos : 0 < x)
    (x_le_one : x ≤ 1) (atoms : List DecoratedBridgeAtom) (atomsNodup : atoms.Nodup) :
    x ^ (atoms.flatMap decodedBridgeDirections).length ≤
      bridgeSelectionWeight x atoms.toFinset := by
  change x ^ (atoms.flatMap decodedBridgeDirections).length ≤
    atoms.toFinset.prod (decoratedBridgeAtomWeight x)
  rw [List.prod_toFinset (decoratedBridgeAtomWeight x) atomsNodup]
  exact decodedBridgeListWeight_le x_pos x_le_one atoms

theorem twoArmSelectionWeight_nonneg {x : ℝ} (x_nonneg : 0 ≤ x)
    (code : TwoArmSelectionCode) : 0 ≤ twoArmSelectionWeight x code := by
  apply mul_nonneg <;>
    apply Finset.prod_nonneg <;>
    intro atom atomMem <;>
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr x_nonneg) 3)
      (pow_nonneg x_nonneg (atom.2.2.1 + 1))

theorem twoArmDecomposition_weight_le {x : ℝ} (x_pos : 0 < x)
    (x_le_one : x ≤ 1) (decomposition : TwoArmDecomposition) :
    x ^ decomposition.armDirectionLength ≤
      twoArmSelectionWeight x decomposition.selectionCode := by
  let reversePieces := decomposition.reverseArm.positivePieces.reverse
  let forwardPieces := decomposition.forwardArm.positivePieces
  have reverseNodup : reversePieces.Nodup := by
    exact (List.nodup_reverse.mpr decomposition.reverseArm.positivePieces_nodup)
  have reverseBound := decodedBridgeSelectionWeight_le x_pos x_le_one
    reversePieces reverseNodup
  have forwardBound := decodedBridgeSelectionWeight_le x_pos x_le_one
    forwardPieces decomposition.forwardArm.positivePieces_nodup
  change x ^ ((reversePieces.flatMap decodedBridgeDirections).length +
      (forwardPieces.flatMap decodedBridgeDirections).length) ≤
    bridgeSelectionWeight x decomposition.reverseArm.positivePieces.toFinset *
      bridgeSelectionWeight x decomposition.forwardArm.positivePieces.toFinset
  rw [pow_add]
  have reverseSelectionEq : reversePieces.toFinset =
      decomposition.reverseArm.positivePieces.toFinset := by
    exact List.toFinset_reverse
  rw [reverseSelectionEq] at reverseBound
  exact mul_le_mul reverseBound forwardBound
    (pow_nonneg x_pos.le _)
    (Finset.prod_nonneg fun atom _ ↦ mul_nonneg
      (pow_nonneg (inv_nonneg.mpr x_pos.le) 3)
      (pow_nonneg x_pos.le (atom.2.2.1 + 1)))

theorem fixedStartWalkEntry_weight_le (startEdge : HoneycombEdge) {x : ℝ}
    (x_pos : 0 < x) (x_le_one : x ≤ 1) (entry : FixedStartWalkEntry startEdge) :
    x ^ (entry.1 + 1) ≤ twoArmSelectionWeight x (fixedStartCode startEdge entry).2 := by
  let selfAvoiding := fixedStartWalkEntry_listSelfAvoiding startEdge entry
  let decomposition := twoArmDecompositionFor (entry.2.1.startVertex startEdge)
    (List.ofFn entry.2.1.directions) selfAvoiding
  have lengthEq : decomposition.armDirectionLength = entry.1 + 1 := by
    rw [show entry.1 = (List.ofFn entry.2.1.directions).length by simp]
    exact twoArmDecompositionFor_armDirectionLength
      (entry.2.1.startVertex startEdge) (List.ofFn entry.2.1.directions) selfAvoiding
  have decompositionBound := twoArmDecomposition_weight_le x_pos x_le_one decomposition
  rw [lengthEq] at decompositionBound
  simpa [fixedStartCode, selfAvoiding, decomposition] using decompositionBound

theorem fixedStartCodeWeight_summable {x : ℝ} (x_pos : 0 < x)
    (x_lt : x < criticalFugacity) :
    Summable (fun code : FixedStartCode ↦ twoArmSelectionWeight x code.2) := by
  apply (summable_prod_of_nonneg (f := fun code :
      (Bool × Fin 3) × TwoArmSelectionCode ↦ twoArmSelectionWeight x code.2)
    (fun code ↦ twoArmSelectionWeight_nonneg x_pos.le code.2)).2
  constructor
  · intro endpointData
    exact twoArmSelectionWeight_summable x_pos x_lt
  · exact Summable.of_finite

theorem fixedStartWalkEntryWeight_summable (startEdge : HoneycombEdge) {x : ℝ}
    (x_pos : 0 < x) (x_lt : x < criticalFugacity) :
    Summable (fun entry : FixedStartWalkEntry startEdge ↦ x ^ (entry.1 + 1)) := by
  have x_le_one : x ≤ 1 := (x_lt.trans criticalFugacity_lt_one).le
  have codeSummable := fixedStartCodeWeight_summable x_pos x_lt
  have majorantSummable : Summable (fun entry : FixedStartWalkEntry startEdge ↦
      twoArmSelectionWeight x (fixedStartCode startEdge entry).2) := by
    simpa [Function.comp_def] using
      codeSummable.comp_injective (fixedStartCode_injective startEdge)
  apply Summable.of_nonneg_of_le
    (fun entry ↦ pow_nonneg x_pos.le (entry.1 + 1))
    (fixedStartWalkEntry_weight_le startEdge x_pos x_le_one)
    majorantSummable

private theorem fixedStartWalkFiber_tsum (startEdge : HoneycombEdge)
    (length : ℕ) (x : ℝ) :
    (∑' _walk : { walk // walk ∈ midEdgeWalks startEdge length }, x ^ (length + 1)) =
      midEdgeSeriesTerm startEdge x length := by
  classical
  rw [tsum_fintype]
  simp [midEdgeSeriesTerm, midEdgeWalkCount]

theorem midEdgeSeries_subcritical_summable (startEdge : HoneycombEdge) {x : ℝ}
    (x_pos : 0 < x) (x_lt : x < criticalFugacity) :
    Summable (midEdgeSeriesTerm startEdge x) := by
  have entrySummable := fixedStartWalkEntryWeight_summable startEdge x_pos x_lt
  have sigmaParts := (summable_sigma_of_nonneg
    (fun entry : FixedStartWalkEntry startEdge ↦ pow_nonneg x_pos.le (entry.1 + 1))).mp
      entrySummable
  simpa only [fixedStartWalkFiber_tsum] using sigmaParts.2

theorem subcritical_vertexSeries_summable (x : ℝ) (x_nonneg : 0 ≤ x)
    (x_lt : x < criticalFugacity) : Summable (vertexSeriesTerm x) := by
  by_cases x_zero : x = 0
  · subst x
    apply summable_of_ne_finset_zero (s := {0})
    intro length lengthNotMem
    have lengthNe : length ≠ 0 := by simpa using lengthNotMem
    simp [vertexSeriesTerm, lengthNe]
  · have x_pos : 0 < x := lt_of_le_of_ne x_nonneg (Ne.symm x_zero)
    apply summable_vertexSeries_of_summable_originMidEdgeSeries x_pos
    intro direction
    exact midEdgeSeries_subcritical_summable (originEdge direction) x_pos x_lt

end Submission.BridgeDecomposition
