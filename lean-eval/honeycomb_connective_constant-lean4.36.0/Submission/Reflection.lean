import Submission.Strip

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.Reflection

open Submission.Helpers Submission.MidEdge Submission.Geometry Submission.Observable
  Submission.Strip


def conjugateDirection (direction : Fin 3) : Fin 3 :=
  match direction.1 with
  | 0 => 0
  | 1 => 2
  | _ => 1


def conjugateVertex (vertex : HoneycombVertex) : HoneycombVertex :=
  ⟨vertex.y, vertex.x, vertex.side⟩


def conjugateEdge (edge : HoneycombEdge) : HoneycombEdge :=
  ⟨edge.y, edge.x, conjugateDirection edge.direction⟩


def conjugateWalk {n : ℕ} (walk : MidEdgeWalkData n) : MidEdgeWalkData n where
  startAtTrueEndpoint := walk.startAtTrueEndpoint
  directions := fun index ↦ conjugateDirection (walk.directions index)
  endDirection := conjugateDirection walk.endDirection


@[simp]
theorem ofFn_conjugateDirections {n : ℕ} (directions : Fin n → Fin 3) :
    List.ofFn (fun index ↦ conjugateDirection (directions index)) =
      (List.ofFn directions).map conjugateDirection := by
  rw [List.map_ofFn]
  rfl


@[simp]
theorem ofFn_conjugateWalk {n : ℕ} (walk : MidEdgeWalkData n) :
    List.ofFn (conjugateWalk walk).directions =
      (List.ofFn walk.directions).map conjugateDirection := by
  exact ofFn_conjugateDirections walk.directions


@[simp]
theorem conjugateDirection_involutive (direction : Fin 3) :
    conjugateDirection (conjugateDirection direction) = direction := by
  fin_cases direction <;> rfl


@[simp]
theorem conjugateVertex_involutive (vertex : HoneycombVertex) :
    conjugateVertex (conjugateVertex vertex) = vertex := by
  rcases vertex with ⟨x, y, side⟩
  rfl


@[simp]
theorem conjugateEdge_involutive (edge : HoneycombEdge) :
    conjugateEdge (conjugateEdge edge) = edge := by
  rcases edge with ⟨x, y, direction⟩
  simp [conjugateEdge]


@[simp]
theorem conjugateWalk_involutive {n : ℕ} (walk : MidEdgeWalkData n) :
    conjugateWalk (conjugateWalk walk) = walk := by
  rcases walk with ⟨startAtTrueEndpoint, directions, endDirection⟩
  simp [conjugateWalk]


theorem conjugateDirection_injective : Function.Injective conjugateDirection :=
  Function.Involutive.injective conjugateDirection_involutive


theorem conjugateVertex_injective : Function.Injective conjugateVertex :=
  Function.Involutive.injective conjugateVertex_involutive


theorem conjugateEdge_injective : Function.Injective conjugateEdge :=
  Function.Involutive.injective conjugateEdge_involutive


theorem conjugateWalk_injective {n : ℕ} :
    Function.Injective (conjugateWalk : MidEdgeWalkData n → MidEdgeWalkData n) :=
  Function.Involutive.injective conjugateWalk_involutive


@[simp]
theorem conjugateVertex_step (vertex : HoneycombVertex) (direction : Fin 3) :
    conjugateVertex (step vertex direction) =
      step (conjugateVertex vertex) (conjugateDirection direction) := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;> simp [conjugateVertex, conjugateDirection, step]


@[simp]
theorem conjugateVertex_endpointFrom (start : HoneycombVertex) (directions : List (Fin 3)) :
    conjugateVertex (endpointFrom start directions) =
      endpointFrom (conjugateVertex start) (directions.map conjugateDirection) := by
  induction directions generalizing start with
  | nil => rfl
  | cons direction directions ih =>
      change conjugateVertex (endpointFrom (step start direction) directions) = _
      rw [ih, conjugateVertex_step]
      rfl


@[simp]
theorem conjugateEdge_falseEndpoint (edge : HoneycombEdge) :
    (conjugateEdge edge).falseEndpoint = conjugateVertex edge.falseEndpoint := by
  rcases edge with ⟨x, y, direction⟩
  rfl


@[simp]
theorem conjugateEdge_trueEndpoint (edge : HoneycombEdge) :
    (conjugateEdge edge).trueEndpoint = conjugateVertex edge.trueEndpoint := by
  rw [HoneycombEdge.trueEndpoint, HoneycombEdge.trueEndpoint,
    conjugateEdge_falseEndpoint, conjugateVertex_step]
  rfl


@[simp]
theorem conjugateEdge_incidentEdge (vertex : HoneycombVertex) (direction : Fin 3) :
    conjugateEdge (incidentEdge vertex direction) =
      incidentEdge (conjugateVertex vertex) (conjugateDirection direction) := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [conjugateEdge, conjugateVertex, conjugateDirection, incidentEdge, step]


@[simp]
theorem conjugateEdge_distinguishedStartEdge :
    conjugateEdge distinguishedStartEdge = distinguishedStartEdge := by
  rfl


@[simp]
theorem conjugateWalk_startVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    (conjugateWalk walk).startVertex (conjugateEdge startEdge) =
      conjugateVertex (walk.startVertex startEdge) := by
  rcases startEdge with ⟨x, y, direction⟩
  rcases walk with ⟨startAtTrueEndpoint, directions, endDirection⟩
  cases startAtTrueEndpoint <;>
    simp [MidEdgeWalkData.startVertex, HoneycombEdge.endpoint, conjugateWalk]


@[simp]
theorem conjugateWalk_endVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    (conjugateWalk walk).endVertex (conjugateEdge startEdge) =
      conjugateVertex (walk.endVertex startEdge) := by
  unfold MidEdgeWalkData.endVertex
  rw [conjugateWalk_startVertex]
  rw [ofFn_conjugateWalk]
  rw [← conjugateVertex_endpointFrom]


@[simp]
theorem conjugateWalk_endEdge {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    (conjugateWalk walk).endEdge (conjugateEdge startEdge) =
      conjugateEdge (walk.endEdge startEdge) := by
  rw [MidEdgeWalkData.endEdge, MidEdgeWalkData.endEdge, conjugateWalk_endVertex]
  exact (conjugateEdge_incidentEdge _ _).symm


@[simp]
theorem conjugateVertex_vertexAtFrom {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (index : Fin (n + 1)) :
    conjugateVertex (vertexAtFrom start directions index) =
      vertexAtFrom (conjugateVertex start) (fun i ↦ conjugateDirection (directions i)) index := by
  unfold vertexAtFrom
  rw [conjugateVertex_endpointFrom]
  congr 1
  rw [List.map_take]
  rw [ofFn_conjugateDirections]


@[simp]
theorem conjugateVertex_vertexAt {n : ℕ} (directions : Fin n → Fin 3)
    (index : Fin (n + 1)) :
    conjugateVertex (vertexAt directions index) =
      vertexAt (fun i ↦ conjugateDirection (directions i)) index := by
  unfold vertexAt endpoint
  change conjugateVertex (endpointFrom origin ((List.ofFn directions).take index.1)) = _
  rw [conjugateVertex_endpointFrom]
  simp [origin, conjugateVertex, List.map_take]
  rfl


theorem conjugateWalk_valid {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk) :
    IsValidMidEdgeWalk (conjugateEdge startEdge) (conjugateWalk walk) := by
    rcases walkValid with ⟨selfAvoiding, first_ne, last_ne, endEdge_ne⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isSelfAvoiding_iff_injective] at selfAvoiding ⊢
      intro left right verticesEqual
      apply selfAvoiding
      apply conjugateVertex_injective
      change vertexAt (fun i ↦ conjugateDirection (walk.directions i)) left =
        vertexAt (fun i ↦ conjugateDirection (walk.directions i)) right at verticesEqual
      simpa using verticesEqual
    · intro index index_zero directionsEqual
      apply first_ne index index_zero
      exact conjugateDirection_injective directionsEqual
    · intro index index_last directionsEqual
      apply last_ne index index_last
      exact conjugateDirection_injective directionsEqual
    · intro endEdgeEqual
      apply endEdge_ne
      apply conjugateEdge_injective
      simpa using endEdgeEqual


theorem conjugateWalk_valid_iff {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    IsValidMidEdgeWalk (conjugateEdge startEdge) (conjugateWalk walk) ↔
      IsValidMidEdgeWalk startEdge walk := by
  constructor
  · intro conjugateValid
    have twiceValid := conjugateWalk_valid conjugateValid
    simpa using twiceValid
  · exact conjugateWalk_valid


@[simp]
theorem turnSign_conjugateDirection (incoming outgoing : Fin 3) :
    turnSign (conjugateDirection incoming) (conjugateDirection outgoing) =
      -turnSign incoming outgoing := by
  fin_cases incoming <;> fin_cases outgoing <;>
    norm_num [turnSign, conjugateDirection]


@[simp]
theorem turnAngle_conjugateDirection (incoming outgoing : Fin 3) :
    turnAngle (conjugateDirection incoming) (conjugateDirection outgoing) =
      -turnAngle incoming outgoing := by
  simp [turnAngle]


@[simp]
theorem directionWinding_map_conjugateDirection (directions : List (Fin 3)) :
    directionWinding (directions.map conjugateDirection) = -directionWinding directions := by
  induction directions with
  | nil => simp
  | cons first rest ih =>
      cases rest with
      | nil => simp
      | cons second rest =>
          change turnAngle (conjugateDirection first) (conjugateDirection second) +
              directionWinding ((second :: rest).map conjugateDirection) =
            -(turnAngle first second + directionWinding (second :: rest))
          rw [turnAngle_conjugateDirection]
          rw [ih]
          ring


@[simp]
theorem conjugateWalk_winding {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    midEdgeWinding (conjugateEdge startEdge) (conjugateWalk walk) =
      -midEdgeWinding startEdge walk := by
  unfold midEdgeWinding
  rw [show
    (conjugateEdge startEdge).direction :: List.ofFn (conjugateWalk walk).directions ++
        [(conjugateWalk walk).endDirection] =
      (startEdge.direction :: List.ofFn walk.directions ++ [walk.endDirection]).map
        conjugateDirection by simp [conjugateEdge, conjugateWalk]]
  exact directionWinding_map_conjugateDirection _


@[simp]
theorem horizontalCoordinate_conjugateVertex (vertex : HoneycombVertex) :
    horizontalCoordinate (conjugateVertex vertex) = horizontalCoordinate vertex := by
  rcases vertex with ⟨x, y, side⟩
  simp [horizontalCoordinate, conjugateVertex]
  ring


@[simp]
theorem upperSlantCoordinate_conjugateVertex (vertex : HoneycombVertex) :
    upperSlantCoordinate (conjugateVertex vertex) = lowerSlantCoordinate vertex := by
  rfl


@[simp]
theorem lowerSlantCoordinate_conjugateVertex (vertex : HoneycombVertex) :
    lowerSlantCoordinate (conjugateVertex vertex) = upperSlantCoordinate vertex := by
  rfl


theorem inFiniteStrip_conjugateVertex_iff (width height : ℕ) (vertex : HoneycombVertex) :
    InFiniteStrip width height (conjugateVertex vertex) ↔ InFiniteStrip width height vertex := by
  simp only [InFiniteStrip, InInfiniteStrip, horizontalCoordinate_conjugateVertex,
    upperSlantCoordinate_conjugateVertex, lowerSlantCoordinate_conjugateVertex]
  tauto


theorem mem_finiteStrip_conjugateVertex_iff (width height : ℕ) (vertex : HoneycombVertex) :
    conjugateVertex vertex ∈ (finiteStrip width height).vertices ↔
      vertex ∈ (finiteStrip width height).vertices := by
  rw [mem_finiteStrip_iff, mem_finiteStrip_iff]
  exact inFiniteStrip_conjugateVertex_iff width height vertex


theorem conjugateWalk_contained_iff {n width height : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    WalkContainedIn (finiteStrip width height) (conjugateEdge startEdge)
        (conjugateWalk walk) ↔
      WalkContainedIn (finiteStrip width height) startEdge walk := by
  constructor
  · intro conjugateContained index
    apply (mem_finiteStrip_conjugateVertex_iff width height _).mp
    have vertexMem := conjugateContained index
    rw [conjugateWalk_startVertex] at vertexMem
    change vertexAtFrom (conjugateVertex (walk.startVertex startEdge))
      (fun i ↦ conjugateDirection (walk.directions i)) index ∈
        (finiteStrip width height).vertices at vertexMem
    simpa using vertexMem
  · intro walkContained index
    have vertexMem :=
      (mem_finiteStrip_conjugateVertex_iff width height _).mpr (walkContained index)
    rw [conjugateWalk_startVertex]
    change vertexAtFrom (conjugateVertex (walk.startVertex startEdge))
      (fun i ↦ conjugateDirection (walk.directions i)) index ∈
        (finiteStrip width height).vertices
    simpa using vertexMem


theorem finiteStrip_boundary_conjugateEdge_iff {width height : ℕ} (edge : HoneycombEdge) :
    (finiteStrip width height).IsBoundaryEdge (conjugateEdge edge) ↔
      (finiteStrip width height).IsBoundaryEdge edge := by
  simp only [FiniteDomain.IsBoundaryEdge, conjugateEdge_falseEndpoint,
    conjugateEdge_trueEndpoint, mem_finiteStrip_conjugateVertex_iff]


theorem isLeftBoundaryEdge_conjugateEdge_iff {width height : ℕ} (edge : HoneycombEdge) :
    IsLeftBoundaryEdge width height (conjugateEdge edge) ↔
      IsLeftBoundaryEdge width height edge := by
  simp [IsLeftBoundaryEdge, finiteStrip_boundary_conjugateEdge_iff]


theorem isRightBoundaryEdge_conjugateEdge_iff {width height : ℕ} (edge : HoneycombEdge) :
    IsRightBoundaryEdge width height (conjugateEdge edge) ↔
      IsRightBoundaryEdge width height edge := by
  simp [IsRightBoundaryEdge, finiteStrip_boundary_conjugateEdge_iff]


theorem isTopBoundaryEdge_conjugateEdge_iff_isBottom {width height : ℕ}
    (edge : HoneycombEdge) :
    IsTopBoundaryEdge width height (conjugateEdge edge) ↔
      IsBottomBoundaryEdge width height edge := by
  simp [IsTopBoundaryEdge, IsBottomBoundaryEdge, finiteStrip_boundary_conjugateEdge_iff]


theorem isBottomBoundaryEdge_conjugateEdge_iff_isTop {width height : ℕ}
    (edge : HoneycombEdge) :
    IsBottomBoundaryEdge width height (conjugateEdge edge) ↔
      IsTopBoundaryEdge width height edge := by
  have reflected := isTopBoundaryEdge_conjugateEdge_iff_isBottom
    (width := width) (height := height) (conjugateEdge edge)
  simpa using reflected.symm


theorem mem_topBoundaryEdges_conjugateEdge_iff_bottom {width height : ℕ}
    (edge : HoneycombEdge) :
    conjugateEdge edge ∈ topBoundaryEdges width height ↔
      edge ∈ bottomBoundaryEdges width height := by
  rw [mem_topBoundaryEdges, mem_bottomBoundaryEdges]
  simp only [mem_domainBoundaryEdges, finiteStrip_boundary_conjugateEdge_iff,
    isTopBoundaryEdge_conjugateEdge_iff_isBottom,
    isLeftBoundaryEdge_conjugateEdge_iff, isRightBoundaryEdge_conjugateEdge_iff]
  constructor
  · rintro ⟨⟨edgeIncident, edgeBoundary⟩, edgeBottom, notLeft, notRight⟩
    refine ⟨⟨?_, edgeBoundary⟩, edgeBottom, notLeft, notRight⟩
    rcases Finset.mem_image.mp edgeIncident with ⟨entry, entryMem, entryEq⟩
    rcases entry with ⟨vertex, direction⟩
    apply Finset.mem_image.mpr
    refine ⟨(conjugateVertex vertex, conjugateDirection direction), ?_, ?_⟩
    · simpa [mem_finiteStrip_conjugateVertex_iff] using entryMem
    · simpa using congrArg conjugateEdge entryEq
  · rintro ⟨⟨edgeIncident, edgeBoundary⟩, edgeBottom, notLeft, notRight⟩
    refine ⟨⟨?_, edgeBoundary⟩, edgeBottom, notLeft, notRight⟩
    rcases Finset.mem_image.mp edgeIncident with ⟨entry, entryMem, entryEq⟩
    rcases entry with ⟨vertex, direction⟩
    apply Finset.mem_image.mpr
    refine ⟨(conjugateVertex vertex, conjugateDirection direction), ?_, ?_⟩
    · simpa [mem_finiteStrip_conjugateVertex_iff] using entryMem
    · simpa using congrArg conjugateEdge entryEq


theorem mem_bottomBoundaryEdges_conjugateEdge_iff_top {width height : ℕ}
    (edge : HoneycombEdge) :
    conjugateEdge edge ∈ bottomBoundaryEdges width height ↔
      edge ∈ topBoundaryEdges width height := by
  have reflected := mem_topBoundaryEdges_conjugateEdge_iff_bottom
    (width := width) (height := height) (conjugateEdge edge)
  simpa using reflected.symm


noncomputable def topBoundaryWalks (width height n : ℕ) : Finset (MidEdgeWalkData n) :=
  (domainMidEdgeWalks (finiteStrip width height) distinguishedStartEdge n).filter fun walk ↦
    walk.endEdge distinguishedStartEdge ∈ topBoundaryEdges width height


noncomputable def bottomBoundaryWalks (width height n : ℕ) : Finset (MidEdgeWalkData n) :=
  (domainMidEdgeWalks (finiteStrip width height) distinguishedStartEdge n).filter fun walk ↦
    walk.endEdge distinguishedStartEdge ∈ bottomBoundaryEdges width height


theorem mem_domainMidEdgeWalks_conjugateWalk_iff {width height n : ℕ}
    (walk : MidEdgeWalkData n) :
    conjugateWalk walk ∈
        domainMidEdgeWalks (finiteStrip width height) distinguishedStartEdge n ↔
      walk ∈ domainMidEdgeWalks (finiteStrip width height) distinguishedStartEdge n := by
  simp only [domainMidEdgeWalks, midEdgeWalks, Finset.mem_filter, Finset.mem_univ, true_and]
  have validIff := conjugateWalk_valid_iff distinguishedStartEdge walk
  simp only [conjugateEdge_distinguishedStartEdge] at validIff
  have containedIff := conjugateWalk_contained_iff
    (n := n) (width := width) (height := height) distinguishedStartEdge walk
  simp only [conjugateEdge_distinguishedStartEdge] at containedIff
  exact and_congr validIff containedIff


theorem mem_topBoundaryWalks_conjugateWalk_iff_bottom {width height n : ℕ}
    (walk : MidEdgeWalkData n) :
    conjugateWalk walk ∈ topBoundaryWalks width height n ↔
      walk ∈ bottomBoundaryWalks width height n := by
  simp only [topBoundaryWalks, bottomBoundaryWalks, Finset.mem_filter]
  rw [mem_domainMidEdgeWalks_conjugateWalk_iff]
  have endEdgeEq := conjugateWalk_endEdge distinguishedStartEdge walk
  simp only [conjugateEdge_distinguishedStartEdge] at endEdgeEq
  rw [endEdgeEq]
  rw [mem_topBoundaryEdges_conjugateEdge_iff_bottom]


def topBottomWalkEquiv (width height n : ℕ) :
    {walk // walk ∈ topBoundaryWalks width height n} ≃
      {walk // walk ∈ bottomBoundaryWalks width height n} where
  toFun walk := ⟨conjugateWalk walk.1,
    (mem_topBoundaryWalks_conjugateWalk_iff_bottom (conjugateWalk walk.1)).mp (by
      rw [conjugateWalk_involutive]
      exact walk.2)⟩
  invFun walk := ⟨conjugateWalk walk.1,
    (mem_topBoundaryWalks_conjugateWalk_iff_bottom walk.1).mpr walk.2⟩
  left_inv walk := by simp
  right_inv walk := by simp

end Submission.Reflection
