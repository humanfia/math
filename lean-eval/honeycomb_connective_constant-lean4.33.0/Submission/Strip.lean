import Submission.Observable

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.Strip

open Submission.Helpers Submission.MidEdge Submission.Observable


def boolInt (side : Bool) : ℤ :=
  if side then 1 else 0


/-- Twice the real coordinate after shifting the distinguished midpoint to the origin. -/
def horizontalCoordinate (vertex : HoneycombVertex) : ℤ :=
  3 * (vertex.x + vertex.y) + 2 * boolInt vertex.side


/-- Twice `sqrt 3 * im - re` after shifting the distinguished midpoint to the origin. -/
def upperSlantCoordinate (vertex : HoneycombVertex) : ℤ :=
  1 - 6 * vertex.x - 2 * boolInt vertex.side


/-- Twice `-sqrt 3 * im - re` after shifting the distinguished midpoint to the origin. -/
def lowerSlantCoordinate (vertex : HoneycombVertex) : ℤ :=
  1 - 6 * vertex.y - 2 * boolInt vertex.side


def InInfiniteStrip (width : ℕ) (vertex : HoneycombVertex) : Prop :=
  1 ≤ horizontalCoordinate vertex ∧ horizontalCoordinate vertex ≤ 3 * width + 3


def stripCellWidth (width : ℕ) : ℕ :=
  width + 1


theorem infiniteStrip_upper_eq_cellWidth (width : ℕ) :
    3 * width + 3 = 3 * stripCellWidth width := by
  simp only [stripCellWidth]
  omega


def InFiniteStrip (width height : ℕ) (vertex : HoneycombVertex) : Prop :=
  InInfiniteStrip width vertex ∧
    upperSlantCoordinate vertex ≤ 6 * height + 1 ∧
    lowerSlantCoordinate vertex ≤ 6 * height + 1


instance (width : ℕ) (vertex : HoneycombVertex) : Decidable (InInfiniteStrip width vertex) := by
  unfold InInfiniteStrip
  infer_instance


instance (width height : ℕ) (vertex : HoneycombVertex) :
    Decidable (InFiniteStrip width height vertex) := by
  unfold InFiniteStrip
  infer_instance


def stripBoxRadius (width height : ℕ) : ℤ :=
  width + height + 2


noncomputable def stripVertexBox (width height : ℕ) : Finset HoneycombVertex :=
  ((((Finset.Icc (-stripBoxRadius width height) (stripBoxRadius width height)).product
      (Finset.Icc (-stripBoxRadius width height) (stripBoxRadius width height))).product
      (Finset.univ : Finset Bool)).image fun entry ↦
        ⟨entry.1.1, entry.1.2, entry.2⟩)


noncomputable def finiteStrip (width height : ℕ) : FiniteDomain where
  vertices := (stripVertexBox width height).filter (InFiniteStrip width height)


noncomputable def domainIncidentEdges (domain : FiniteDomain) : Finset HoneycombEdge :=
  (domain.vertices ×ˢ (Finset.univ : Finset (Fin 3))).image fun entry ↦
    incidentEdge entry.1 entry.2


noncomputable def domainBoundaryEdges (domain : FiniteDomain) : Finset HoneycombEdge :=
  (domainIncidentEdges domain).filter domain.IsBoundaryEdge


theorem mem_stripVertexBox_iff {width height : ℕ} {vertex : HoneycombVertex} :
    vertex ∈ stripVertexBox width height ↔
      |vertex.x| ≤ stripBoxRadius width height ∧
        |vertex.y| ≤ stripBoxRadius width height := by
  rcases vertex with ⟨x, y, side⟩
  simp [stripVertexBox, abs_le]


theorem inFiniteStrip_coordinate_bounds {width height : ℕ} {vertex : HoneycombVertex}
    (vertexInStrip : InFiniteStrip width height vertex) :
    |vertex.x| ≤ stripBoxRadius width height ∧
      |vertex.y| ≤ stripBoxRadius width height := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;>
    simp only [InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
      lowerSlantCoordinate, boolInt, stripBoxRadius, Bool.false_eq_true, ↓reduceIte, abs_le]
      at vertexInStrip ⊢ <;>
    omega


theorem mem_finiteStrip_iff {width height : ℕ} {vertex : HoneycombVertex} :
    vertex ∈ (finiteStrip width height).vertices ↔ InFiniteStrip width height vertex := by
  constructor
  · intro vertexMem
    exact (Finset.mem_filter.mp vertexMem).2
  · intro vertexInStrip
    apply Finset.mem_filter.mpr
    exact ⟨mem_stripVertexBox_iff.mpr (inFiniteStrip_coordinate_bounds vertexInStrip),
      vertexInStrip⟩


theorem inFiniteStrip_mono {width₁ width₂ height₁ height₂ : ℕ}
    (width_le : width₁ ≤ width₂) (height_le : height₁ ≤ height₂)
    {vertex : HoneycombVertex} (vertexInStrip : InFiniteStrip width₁ height₁ vertex) :
    InFiniteStrip width₂ height₂ vertex := by
  rcases vertexInStrip with
    ⟨⟨horizontalLower, horizontalUpper⟩, upperBound, lowerBound⟩
  refine ⟨⟨horizontalLower, ?_⟩, ?_, ?_⟩
  · omega
  · exact upperBound.trans (by omega)
  · exact lowerBound.trans (by omega)


theorem finiteStrip_vertices_mono {width₁ width₂ height₁ height₂ : ℕ}
    (width_le : width₁ ≤ width₂) (height_le : height₁ ≤ height₂) :
    (finiteStrip width₁ height₁).vertices ⊆ (finiteStrip width₂ height₂).vertices := by
  intro vertex vertexMem
  rw [mem_finiteStrip_iff] at vertexMem ⊢
  exact inFiniteStrip_mono width_le height_le vertexMem


theorem walkContained_finiteStrip_mono {n width₁ width₂ height₁ height₂ : ℕ}
    (width_le : width₁ ≤ width₂) (height_le : height₁ ≤ height₂)
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width₁ height₁) startEdge walk) :
    WalkContainedIn (finiteStrip width₂ height₂) startEdge walk := by
  intro index
  exact finiteStrip_vertices_mono width_le height_le (walkContained index)


theorem falseEndpoint_mem_domainIncidentEdges {domain : FiniteDomain} {edge : HoneycombEdge}
    (endpointMem : edge.falseEndpoint ∈ domain.vertices) :
    edge ∈ domainIncidentEdges domain := by
  apply Finset.mem_image.mpr
  exact ⟨(edge.falseEndpoint, edge.direction), by simp [endpointMem], by simp⟩


theorem trueEndpoint_mem_domainIncidentEdges {domain : FiniteDomain} {edge : HoneycombEdge}
    (endpointMem : edge.trueEndpoint ∈ domain.vertices) :
    edge ∈ domainIncidentEdges domain := by
  apply Finset.mem_image.mpr
  exact ⟨(edge.trueEndpoint, edge.direction), by simp [endpointMem], by simp⟩


theorem not_mem_finiteStrip_of_horizontal_lt {width height : ℕ}
    {vertex : HoneycombVertex} (horizontal_lt : horizontalCoordinate vertex < 1) :
    vertex ∉ (finiteStrip width height).vertices := by
  rw [mem_finiteStrip_iff]
  intro vertexInStrip
  exact (not_lt_of_ge vertexInStrip.1.1) horizontal_lt


theorem not_mem_finiteStrip_of_horizontal_gt {width height : ℕ}
    {vertex : HoneycombVertex} (horizontal_gt : 3 * width + 3 < horizontalCoordinate vertex) :
    vertex ∉ (finiteStrip width height).vertices := by
  rw [mem_finiteStrip_iff]
  intro vertexInStrip
  exact (not_lt_of_ge vertexInStrip.1.2) horizontal_gt


def distinguishedStartEdge : HoneycombEdge :=
  originEdge 0


@[simp]
theorem distinguishedStartEdge_eq :
    distinguishedStartEdge = ⟨0, 0, 0⟩ :=
  rfl


noncomputable def IsLeftBoundaryEdge (width height : ℕ) (edge : HoneycombEdge) : Prop :=
  (finiteStrip width height).IsBoundaryEdge edge ∧
    (horizontalCoordinate edge.falseEndpoint < 1 ∨
      horizontalCoordinate edge.trueEndpoint < 1)


noncomputable def IsRightBoundaryEdge (width height : ℕ) (edge : HoneycombEdge) : Prop :=
  (finiteStrip width height).IsBoundaryEdge edge ∧
    (3 * width + 3 < horizontalCoordinate edge.falseEndpoint ∨
      3 * width + 3 < horizontalCoordinate edge.trueEndpoint)


noncomputable def IsTopBoundaryEdge (width height : ℕ) (edge : HoneycombEdge) : Prop :=
  (finiteStrip width height).IsBoundaryEdge edge ∧
    (6 * height + 1 < upperSlantCoordinate edge.falseEndpoint ∨
      6 * height + 1 < upperSlantCoordinate edge.trueEndpoint)


noncomputable def IsBottomBoundaryEdge (width height : ℕ) (edge : HoneycombEdge) : Prop :=
  (finiteStrip width height).IsBoundaryEdge edge ∧
    (6 * height + 1 < lowerSlantCoordinate edge.falseEndpoint ∨
      6 * height + 1 < lowerSlantCoordinate edge.trueEndpoint)


noncomputable instance (width height : ℕ) (edge : HoneycombEdge) :
    Decidable (IsLeftBoundaryEdge width height edge) := by
  unfold IsLeftBoundaryEdge
  infer_instance


noncomputable instance (width height : ℕ) (edge : HoneycombEdge) :
    Decidable (IsRightBoundaryEdge width height edge) := by
  unfold IsRightBoundaryEdge
  infer_instance


noncomputable instance (width height : ℕ) (edge : HoneycombEdge) :
    Decidable (IsTopBoundaryEdge width height edge) := by
  unfold IsTopBoundaryEdge
  infer_instance


noncomputable instance (width height : ℕ) (edge : HoneycombEdge) :
    Decidable (IsBottomBoundaryEdge width height edge) := by
  unfold IsBottomBoundaryEdge
  infer_instance


noncomputable def leftBoundaryEdges (width height : ℕ) : Finset HoneycombEdge :=
  (domainBoundaryEdges (finiteStrip width height)).filter fun edge ↦
    IsLeftBoundaryEdge width height edge ∧ edge ≠ distinguishedStartEdge


noncomputable def rightBoundaryEdges (width height : ℕ) : Finset HoneycombEdge :=
  (domainBoundaryEdges (finiteStrip width height)).filter
    (IsRightBoundaryEdge width height)


noncomputable def topBoundaryEdges (width height : ℕ) : Finset HoneycombEdge :=
  (domainBoundaryEdges (finiteStrip width height)).filter fun edge ↦
    IsTopBoundaryEdge width height edge ∧
      ¬IsLeftBoundaryEdge width height edge ∧
      ¬IsRightBoundaryEdge width height edge


noncomputable def bottomBoundaryEdges (width height : ℕ) : Finset HoneycombEdge :=
  (domainBoundaryEdges (finiteStrip width height)).filter fun edge ↦
    IsBottomBoundaryEdge width height edge ∧
      ¬IsLeftBoundaryEdge width height edge ∧
      ¬IsRightBoundaryEdge width height edge


noncomputable def targetWalkPartition (domain : FiniteDomain)
    (startEdge targetEdge : HoneycombEdge) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range domain.vertices.card,
    (domainMidEdgeWalksTo domain startEdge targetEdge n).card * x ^ (n + 1)


noncomputable def boundaryWalkPartition (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (targetEdges : Finset HoneycombEdge) (x : ℝ) : ℝ :=
  ∑ targetEdge ∈ targetEdges, targetWalkPartition domain startEdge targetEdge x


noncomputable def finiteArchPartition (width height : ℕ) (x : ℝ) : ℝ :=
  boundaryWalkPartition (finiteStrip width height) distinguishedStartEdge
    (leftBoundaryEdges width height) x


noncomputable def finiteBridgePartition (width height : ℕ) (x : ℝ) : ℝ :=
  boundaryWalkPartition (finiteStrip width height) distinguishedStartEdge
    (rightBoundaryEdges width height) x


noncomputable def finiteExitPartition (width height : ℕ) (x : ℝ) : ℝ :=
  boundaryWalkPartition (finiteStrip width height) distinguishedStartEdge
    (topBoundaryEdges width height ∪ bottomBoundaryEdges width height) x


theorem mem_domainBoundaryEdges {domain : FiniteDomain} {edge : HoneycombEdge} :
    edge ∈ domainBoundaryEdges domain ↔
      edge ∈ domainIncidentEdges domain ∧ domain.IsBoundaryEdge edge := by
  simp [domainBoundaryEdges]


theorem mem_leftBoundaryEdges {width height : ℕ} {edge : HoneycombEdge} :
    edge ∈ leftBoundaryEdges width height ↔
      edge ∈ domainBoundaryEdges (finiteStrip width height) ∧
        IsLeftBoundaryEdge width height edge ∧ edge ≠ distinguishedStartEdge := by
  simpa only [leftBoundaryEdges, Finset.mem_filter]


theorem leftBoundaryEdges_mono_height {width height₁ height₂ : ℕ}
    (height_le : height₁ ≤ height₂) :
    leftBoundaryEdges width height₁ ⊆ leftBoundaryEdges width height₂ := by
  intro edge edgeMem
  rw [mem_leftBoundaryEdges] at edgeMem ⊢
  rcases edgeMem with ⟨edgeBoundaryMem, leftBoundary, edge_ne_start⟩
  have smallBoundary := (mem_domainBoundaryEdges.mp edgeBoundaryMem).2
  rcases leftBoundary.2 with falseHorizontal | trueHorizontal
  · have falseNotSmall := not_mem_finiteStrip_of_horizontal_lt
      (width := width) (height := height₁) falseHorizontal
    have falseNotLarge := not_mem_finiteStrip_of_horizontal_lt
      (width := width) (height := height₂) falseHorizontal
    have trueSmall : edge.trueEndpoint ∈ (finiteStrip width height₁).vertices := by
      by_contra trueNotSmall
      exact smallBoundary (propext ⟨fun falseMem ↦ (falseNotSmall falseMem).elim,
        fun trueMem ↦ (trueNotSmall trueMem).elim⟩)
    have trueLarge := finiteStrip_vertices_mono le_rfl height_le trueSmall
    have largeBoundary : (finiteStrip width height₂).IsBoundaryEdge edge := by
      intro membershipEqual
      exact falseNotLarge (membershipEqual.mpr trueLarge)
    exact ⟨mem_domainBoundaryEdges.mpr
      ⟨trueEndpoint_mem_domainIncidentEdges trueLarge, largeBoundary⟩,
      ⟨largeBoundary, Or.inl falseHorizontal⟩, edge_ne_start⟩
  · have trueNotSmall := not_mem_finiteStrip_of_horizontal_lt
      (width := width) (height := height₁) trueHorizontal
    have trueNotLarge := not_mem_finiteStrip_of_horizontal_lt
      (width := width) (height := height₂) trueHorizontal
    have falseSmall : edge.falseEndpoint ∈ (finiteStrip width height₁).vertices := by
      by_contra falseNotSmall
      exact smallBoundary (propext ⟨fun falseMem ↦ (falseNotSmall falseMem).elim,
        fun trueMem ↦ (trueNotSmall trueMem).elim⟩)
    have falseLarge := finiteStrip_vertices_mono le_rfl height_le falseSmall
    have largeBoundary : (finiteStrip width height₂).IsBoundaryEdge edge := by
      intro membershipEqual
      exact trueNotLarge (membershipEqual.mp falseLarge)
    exact ⟨mem_domainBoundaryEdges.mpr
      ⟨falseEndpoint_mem_domainIncidentEdges falseLarge, largeBoundary⟩,
      ⟨largeBoundary, Or.inr trueHorizontal⟩, edge_ne_start⟩


theorem mem_rightBoundaryEdges {width height : ℕ} {edge : HoneycombEdge} :
    edge ∈ rightBoundaryEdges width height ↔
      edge ∈ domainBoundaryEdges (finiteStrip width height) ∧
        IsRightBoundaryEdge width height edge := by
  simp [rightBoundaryEdges]


theorem rightBoundaryEdges_mono_height {width height₁ height₂ : ℕ}
    (height_le : height₁ ≤ height₂) :
    rightBoundaryEdges width height₁ ⊆ rightBoundaryEdges width height₂ := by
  intro edge edgeMem
  rw [mem_rightBoundaryEdges] at edgeMem ⊢
  rcases edgeMem with ⟨edgeBoundaryMem, rightBoundary⟩
  have smallBoundary := (mem_domainBoundaryEdges.mp edgeBoundaryMem).2
  rcases rightBoundary.2 with falseHorizontal | trueHorizontal
  · have falseNotSmall := not_mem_finiteStrip_of_horizontal_gt
      (height := height₁) falseHorizontal
    have falseNotLarge := not_mem_finiteStrip_of_horizontal_gt
      (height := height₂) falseHorizontal
    have trueSmall : edge.trueEndpoint ∈ (finiteStrip width height₁).vertices := by
      by_contra trueNotSmall
      exact smallBoundary (propext ⟨fun falseMem ↦ (falseNotSmall falseMem).elim,
        fun trueMem ↦ (trueNotSmall trueMem).elim⟩)
    have trueLarge := finiteStrip_vertices_mono le_rfl height_le trueSmall
    have largeBoundary : (finiteStrip width height₂).IsBoundaryEdge edge := by
      intro membershipEqual
      exact falseNotLarge (membershipEqual.mpr trueLarge)
    exact ⟨mem_domainBoundaryEdges.mpr
      ⟨trueEndpoint_mem_domainIncidentEdges trueLarge, largeBoundary⟩,
      ⟨largeBoundary, Or.inl falseHorizontal⟩⟩
  · have trueNotSmall := not_mem_finiteStrip_of_horizontal_gt
      (height := height₁) trueHorizontal
    have trueNotLarge := not_mem_finiteStrip_of_horizontal_gt
      (height := height₂) trueHorizontal
    have falseSmall : edge.falseEndpoint ∈ (finiteStrip width height₁).vertices := by
      by_contra falseNotSmall
      exact smallBoundary (propext ⟨fun falseMem ↦ (falseNotSmall falseMem).elim,
        fun trueMem ↦ (trueNotSmall trueMem).elim⟩)
    have falseLarge := finiteStrip_vertices_mono le_rfl height_le falseSmall
    have largeBoundary : (finiteStrip width height₂).IsBoundaryEdge edge := by
      intro membershipEqual
      exact trueNotLarge (membershipEqual.mp falseLarge)
    exact ⟨mem_domainBoundaryEdges.mpr
      ⟨falseEndpoint_mem_domainIncidentEdges falseLarge, largeBoundary⟩,
      ⟨largeBoundary, Or.inr trueHorizontal⟩⟩


theorem mem_topBoundaryEdges {width height : ℕ} {edge : HoneycombEdge} :
    edge ∈ topBoundaryEdges width height ↔
      edge ∈ domainBoundaryEdges (finiteStrip width height) ∧
        IsTopBoundaryEdge width height edge ∧
        ¬IsLeftBoundaryEdge width height edge ∧
        ¬IsRightBoundaryEdge width height edge := by
  simp [topBoundaryEdges]


theorem mem_bottomBoundaryEdges {width height : ℕ} {edge : HoneycombEdge} :
    edge ∈ bottomBoundaryEdges width height ↔
      edge ∈ domainBoundaryEdges (finiteStrip width height) ∧
        IsBottomBoundaryEdge width height edge ∧
        ¬IsLeftBoundaryEdge width height edge ∧
        ¬IsRightBoundaryEdge width height edge := by
  simp [bottomBoundaryEdges]


theorem isLeftBoundaryEdge_direction {width height : ℕ} {edge : HoneycombEdge}
    (edgeLeft : IsLeftBoundaryEdge width height edge) : edge.direction = 0 := by
  rcases edgeLeft with ⟨edgeBoundary, outsideLower⟩
  rw [FiniteDomain.IsBoundaryEdge] at edgeBoundary
  rcases edge with ⟨x, y, direction⟩
  fin_cases direction <;>
    simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      horizontalCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte] at outsideLower <;>
    try rfl
  all_goals
    exfalso
    apply edgeBoundary
    apply propext
    rw [mem_finiteStrip_iff, mem_finiteStrip_iff]
    simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
      lowerSlantCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte]
    omega


theorem isRightBoundaryEdge_direction {width height : ℕ} {edge : HoneycombEdge}
    (edgeRight : IsRightBoundaryEdge width height edge) : edge.direction = 0 := by
  rcases edgeRight with ⟨edgeBoundary, outsideUpper⟩
  rw [FiniteDomain.IsBoundaryEdge] at edgeBoundary
  rcases edge with ⟨x, y, direction⟩
  fin_cases direction <;>
    simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      horizontalCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte] at outsideUpper <;>
    try rfl
  all_goals
    exfalso
    apply edgeBoundary
    apply propext
    rw [mem_finiteStrip_iff, mem_finiteStrip_iff]
    simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
      lowerSlantCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte]
    omega


theorem reviewedCounterexample_not_rightBoundary :
    ¬IsRightBoundaryEdge 1 1 (⟨1, 1, 1⟩ : HoneycombEdge) := by
  rintro ⟨_, outsideUpper⟩
  change 6 < 6 ∨ 6 < 5 at outsideUpper
  omega


set_option maxRecDepth 2048 in
theorem reviewedCounterexample_not_mem_rightBoundaryEdges :
    (⟨1, 1, 1⟩ : HoneycombEdge) ∉ rightBoundaryEdges 1 1 := by
  intro edgeMem
  apply reviewedCounterexample_not_rightBoundary
  exact (Finset.mem_filter.mp edgeMem).2


def reviewedCounterexampleWalk : MidEdgeWalkData 2 where
  startAtTrueEndpoint := true
  directions := ![2, 0]
  endDirection := 1


@[simp]
theorem reviewedCounterexampleWalk_endEdge :
    reviewedCounterexampleWalk.endEdge distinguishedStartEdge = ⟨1, 1, 1⟩ := by
  rfl


theorem reviewedCounterexampleWalk_not_end_on_rightBoundary :
    reviewedCounterexampleWalk.endEdge distinguishedStartEdge ∉ rightBoundaryEdges 1 1 := by
  rw [reviewedCounterexampleWalk_endEdge]
  exact reviewedCounterexample_not_mem_rightBoundaryEdges


theorem isTopBoundaryEdge_direction {width height : ℕ} {edge : HoneycombEdge}
    (edgeTop : IsTopBoundaryEdge width height edge) : edge.direction = 1 := by
  rcases edgeTop with ⟨edgeBoundary, outsideUpper⟩
  rw [FiniteDomain.IsBoundaryEdge] at edgeBoundary
  rcases edge with ⟨x, y, direction⟩
  fin_cases direction <;>
    simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      upperSlantCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte] at outsideUpper <;>
    try rfl
  all_goals
    exfalso
    apply edgeBoundary
    apply propext
    rw [mem_finiteStrip_iff, mem_finiteStrip_iff]
    simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
      lowerSlantCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte]
    omega


theorem isBottomBoundaryEdge_direction {width height : ℕ} {edge : HoneycombEdge}
    (edgeBottom : IsBottomBoundaryEdge width height edge) : edge.direction = 2 := by
  rcases edgeBottom with ⟨edgeBoundary, outsideLower⟩
  rw [FiniteDomain.IsBoundaryEdge] at edgeBoundary
  rcases edge with ⟨x, y, direction⟩
  fin_cases direction <;>
    simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      lowerSlantCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte] at outsideLower <;>
    try rfl
  all_goals
    exfalso
    apply edgeBoundary
    apply propext
    rw [mem_finiteStrip_iff, mem_finiteStrip_iff]
    simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
      lowerSlantCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte]
    omega


theorem isLeftBoundaryEdge_trueEndpoint_mem {width height : ℕ} {edge : HoneycombEdge}
    (edgeLeft : IsLeftBoundaryEdge width height edge) :
    edge.trueEndpoint ∈ (finiteStrip width height).vertices := by
  have edgeDirection := isLeftBoundaryEdge_direction edgeLeft
  rcases edgeLeft with ⟨edgeBoundary, outsideLower⟩
  rw [FiniteDomain.IsBoundaryEdge] at edgeBoundary
  rcases edge with ⟨x, y, direction⟩
  change direction = 0 at edgeDirection
  subst direction
  norm_num [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    horizontalCoordinate, boolInt] at edgeBoundary outsideLower ⊢
  have falseHorizontal : horizontalCoordinate (⟨x, y, false⟩ : HoneycombVertex) < 1 := by
    simp only [horizontalCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte]
    omega
  have falseEndpointOutside :
      (⟨x, y, false⟩ : HoneycombVertex) ∉ (finiteStrip width height).vertices := by
    exact not_mem_finiteStrip_of_horizontal_lt falseHorizontal
  by_contra trueEndpointOutside
  apply edgeBoundary
  exact ⟨fun falseMem ↦ (falseEndpointOutside falseMem).elim,
    fun trueMem ↦ (trueEndpointOutside trueMem).elim⟩


theorem isRightBoundaryEdge_falseEndpoint_mem {width height : ℕ} {edge : HoneycombEdge}
    (edgeRight : IsRightBoundaryEdge width height edge) :
    edge.falseEndpoint ∈ (finiteStrip width height).vertices := by
  have edgeDirection := isRightBoundaryEdge_direction edgeRight
  rcases edgeRight with ⟨edgeBoundary, outsideUpper⟩
  rw [FiniteDomain.IsBoundaryEdge] at edgeBoundary
  rcases edge with ⟨x, y, direction⟩
  change direction = 0 at edgeDirection
  subst direction
  norm_num [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    horizontalCoordinate, boolInt] at edgeBoundary outsideUpper ⊢
  have trueHorizontal : 3 * (width : ℤ) + 3 <
      horizontalCoordinate (⟨x, y, true⟩ : HoneycombVertex) := by
    simp only [horizontalCoordinate, boolInt, ↓reduceIte]
    omega
  have trueEndpointOutside :
      (⟨x, y, true⟩ : HoneycombVertex) ∉ (finiteStrip width height).vertices := by
    exact not_mem_finiteStrip_of_horizontal_gt trueHorizontal
  by_contra falseEndpointOutside
  apply edgeBoundary
  exact ⟨fun falseMem ↦ (falseEndpointOutside falseMem).elim,
    fun trueMem ↦ (trueEndpointOutside trueMem).elim⟩


theorem isTopBoundaryEdge_falseEndpoint_mem {width height : ℕ} {edge : HoneycombEdge}
    (edgeTop : IsTopBoundaryEdge width height edge) :
    edge.falseEndpoint ∈ (finiteStrip width height).vertices := by
  have edgeDirection := isTopBoundaryEdge_direction edgeTop
  rcases edgeTop with ⟨edgeBoundary, outsideUpper⟩
  rw [FiniteDomain.IsBoundaryEdge] at edgeBoundary
  rcases edge with ⟨x, y, direction⟩
  change direction = 1 at edgeDirection
  subst direction
  norm_num [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    upperSlantCoordinate, boolInt] at edgeBoundary outsideUpper ⊢
  have trueEndpointOutside :
      (⟨x - 1, y, true⟩ : HoneycombVertex) ∉ (finiteStrip width height).vertices := by
    rw [mem_finiteStrip_iff]
    intro vertexInStrip
    simp only [InFiniteStrip, upperSlantCoordinate, boolInt, ↓reduceIte] at vertexInStrip
    omega
  by_contra falseEndpointOutside
  apply edgeBoundary
  exact ⟨fun falseMem ↦ (falseEndpointOutside falseMem).elim,
    fun trueMem ↦ (trueEndpointOutside trueMem).elim⟩


theorem isBottomBoundaryEdge_falseEndpoint_mem {width height : ℕ} {edge : HoneycombEdge}
    (edgeBottom : IsBottomBoundaryEdge width height edge) :
    edge.falseEndpoint ∈ (finiteStrip width height).vertices := by
  have edgeDirection := isBottomBoundaryEdge_direction edgeBottom
  rcases edgeBottom with ⟨edgeBoundary, outsideLower⟩
  rw [FiniteDomain.IsBoundaryEdge] at edgeBoundary
  rcases edge with ⟨x, y, direction⟩
  change direction = 2 at edgeDirection
  subst direction
  norm_num [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    lowerSlantCoordinate, boolInt] at edgeBoundary outsideLower ⊢
  have trueEndpointOutside :
      (⟨x, y - 1, true⟩ : HoneycombVertex) ∉ (finiteStrip width height).vertices := by
    rw [mem_finiteStrip_iff]
    intro vertexInStrip
    simp only [InFiniteStrip, lowerSlantCoordinate, boolInt, ↓reduceIte] at vertexInStrip
    omega
  by_contra falseEndpointOutside
  apply edgeBoundary
  exact ⟨fun falseMem ↦ (falseEndpointOutside falseMem).elim,
    fun trueMem ↦ (trueEndpointOutside trueMem).elim⟩


theorem outside_finiteStrip_classification {width height : ℕ}
    {vertex : HoneycombVertex} (vertexOutside : vertex ∉ (finiteStrip width height).vertices) :
    horizontalCoordinate vertex < 1 ∨
      3 * width + 3 < horizontalCoordinate vertex ∨
      6 * height + 1 < upperSlantCoordinate vertex ∨
      6 * height + 1 < lowerSlantCoordinate vertex := by
  rw [mem_finiteStrip_iff] at vertexOutside
  simp only [InFiniteStrip, InInfiniteStrip, not_and_or, not_le] at vertexOutside
  omega


theorem boundaryEdge_raw_classification {width height : ℕ} {edge : HoneycombEdge}
    (edgeBoundary : (finiteStrip width height).IsBoundaryEdge edge) :
    IsLeftBoundaryEdge width height edge ∨
      IsRightBoundaryEdge width height edge ∨
      IsTopBoundaryEdge width height edge ∨
      IsBottomBoundaryEdge width height edge := by
  by_cases falseEndpointMem : edge.falseEndpoint ∈ (finiteStrip width height).vertices
  · have trueEndpointNotMem : edge.trueEndpoint ∉ (finiteStrip width height).vertices := by
      intro trueEndpointMem
      exact edgeBoundary (propext ⟨fun _ ↦ trueEndpointMem, fun _ ↦ falseEndpointMem⟩)
    rcases outside_finiteStrip_classification trueEndpointNotMem with
      horizontalLower | horizontalUpper | slantUpper | slantLower
    · exact Or.inl ⟨edgeBoundary, Or.inr horizontalLower⟩
    · exact Or.inr (Or.inl ⟨edgeBoundary, Or.inr horizontalUpper⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨edgeBoundary, Or.inr slantUpper⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨edgeBoundary, Or.inr slantLower⟩))
  · have trueEndpointMem : edge.trueEndpoint ∈ (finiteStrip width height).vertices := by
      by_contra trueEndpointNotMem
      exact edgeBoundary (propext ⟨fun falseMem ↦ (falseEndpointMem falseMem).elim,
        fun trueMem ↦ (trueEndpointNotMem trueMem).elim⟩)
    rcases outside_finiteStrip_classification falseEndpointMem with
      horizontalLower | horizontalUpper | slantUpper | slantLower
    · exact Or.inl ⟨edgeBoundary, Or.inl horizontalLower⟩
    · exact Or.inr (Or.inl ⟨edgeBoundary, Or.inl horizontalUpper⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨edgeBoundary, Or.inl slantUpper⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨edgeBoundary, Or.inl slantLower⟩))


theorem mem_start_or_assignedBoundary_of_mem_domainBoundaryEdges
    {width height : ℕ} {edge : HoneycombEdge}
    (edgeMem : edge ∈ domainBoundaryEdges (finiteStrip width height)) :
    edge = distinguishedStartEdge ∨
      edge ∈ leftBoundaryEdges width height ∨
      edge ∈ rightBoundaryEdges width height ∨
      edge ∈ topBoundaryEdges width height ∨
      edge ∈ bottomBoundaryEdges width height := by
  have edgeBoundary := (mem_domainBoundaryEdges.mp edgeMem).2
  rcases boundaryEdge_raw_classification edgeBoundary with
    edgeLeft | edgeRight | edgeTop | edgeBottom
  · by_cases edge_eq_start : edge = distinguishedStartEdge
    · exact Or.inl edge_eq_start
    · exact Or.inr (Or.inl (mem_leftBoundaryEdges.mpr
        ⟨edgeMem, edgeLeft, edge_eq_start⟩))
  · exact Or.inr (Or.inr (Or.inl (mem_rightBoundaryEdges.mpr ⟨edgeMem, edgeRight⟩)))
  · by_cases edgeLeft : IsLeftBoundaryEdge width height edge
    · by_cases edge_eq_start : edge = distinguishedStartEdge
      · exact Or.inl edge_eq_start
      · exact Or.inr (Or.inl (mem_leftBoundaryEdges.mpr
          ⟨edgeMem, edgeLeft, edge_eq_start⟩))
    · by_cases edgeRight : IsRightBoundaryEdge width height edge
      · exact Or.inr (Or.inr (Or.inl (mem_rightBoundaryEdges.mpr ⟨edgeMem, edgeRight⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_topBoundaryEdges.mpr
          ⟨edgeMem, edgeTop, edgeLeft, edgeRight⟩))))
  · by_cases edgeLeft : IsLeftBoundaryEdge width height edge
    · by_cases edge_eq_start : edge = distinguishedStartEdge
      · exact Or.inl edge_eq_start
      · exact Or.inr (Or.inl (mem_leftBoundaryEdges.mpr
          ⟨edgeMem, edgeLeft, edge_eq_start⟩))
    · by_cases edgeRight : IsRightBoundaryEdge width height edge
      · exact Or.inr (Or.inr (Or.inl (mem_rightBoundaryEdges.mpr ⟨edgeMem, edgeRight⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_bottomBoundaryEdges.mpr
          ⟨edgeMem, edgeBottom, edgeLeft, edgeRight⟩))))


theorem leftBoundaryEdges_disjoint_topBoundaryEdges (width height : ℕ) :
    Disjoint (leftBoundaryEdges width height) (topBoundaryEdges width height) := by
  rw [Finset.disjoint_left]
  intro edge edgeLeft edgeTop
  exact (mem_topBoundaryEdges.mp edgeTop).2.2.1
    (mem_leftBoundaryEdges.mp edgeLeft).2.1


theorem rightBoundaryEdges_disjoint_topBoundaryEdges (width height : ℕ) :
    Disjoint (rightBoundaryEdges width height) (topBoundaryEdges width height) := by
  rw [Finset.disjoint_left]
  intro edge edgeRight edgeTop
  exact (mem_topBoundaryEdges.mp edgeTop).2.2.2
    (mem_rightBoundaryEdges.mp edgeRight).2


theorem leftBoundaryEdges_disjoint_bottomBoundaryEdges (width height : ℕ) :
    Disjoint (leftBoundaryEdges width height) (bottomBoundaryEdges width height) := by
  rw [Finset.disjoint_left]
  intro edge edgeLeft edgeBottom
  exact (mem_bottomBoundaryEdges.mp edgeBottom).2.2.1
    (mem_leftBoundaryEdges.mp edgeLeft).2.1


theorem rightBoundaryEdges_disjoint_bottomBoundaryEdges (width height : ℕ) :
    Disjoint (rightBoundaryEdges width height) (bottomBoundaryEdges width height) := by
  rw [Finset.disjoint_left]
  intro edge edgeRight edgeBottom
  exact (mem_bottomBoundaryEdges.mp edgeBottom).2.2.2
    (mem_rightBoundaryEdges.mp edgeRight).2


theorem leftBoundaryEdges_disjoint_rightBoundaryEdges (width height : ℕ) :
    Disjoint (leftBoundaryEdges width height) (rightBoundaryEdges width height) := by
  rw [Finset.disjoint_left]
  intro edge edgeLeft edgeRight
  have leftInequality := (mem_leftBoundaryEdges.mp edgeLeft).2.1.2
  have rightInequality := (mem_rightBoundaryEdges.mp edgeRight).2.2
  rcases edge with ⟨x, y, direction⟩
  fin_cases direction <;>
    simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      horizontalCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte,
      ] at leftInequality rightInequality <;>
    rcases leftInequality with leftInequality | leftInequality <;>
    rcases rightInequality with rightInequality | rightInequality <;>
    omega


theorem topBoundaryEdges_disjoint_bottomBoundaryEdges (width height : ℕ)
    (_height_pos : 1 ≤ height) :
    Disjoint (topBoundaryEdges width height) (bottomBoundaryEdges width height) := by
  rw [Finset.disjoint_left]
  intro edge edgeTop edgeBottom
  have topDirection := isTopBoundaryEdge_direction (mem_topBoundaryEdges.mp edgeTop).2.1
  have bottomDirection :=
    isBottomBoundaryEdge_direction (mem_bottomBoundaryEdges.mp edgeBottom).2.1
  omega


theorem distinguishedStartEdge_not_mem_leftBoundaryEdges (width height : ℕ) :
    distinguishedStartEdge ∉ leftBoundaryEdges width height := by
  intro edgeMem
  exact (mem_leftBoundaryEdges.mp edgeMem).2.2 rfl


theorem distinguishedStartEdge_not_mem_rightBoundaryEdges (width height : ℕ) :
    distinguishedStartEdge ∉ rightBoundaryEdges width height := by
  intro edgeMem
  have outsideUpper := (mem_rightBoundaryEdges.mp edgeMem).2.2
  norm_num [distinguishedStartEdge, originEdge, origin, HoneycombEdge.falseEndpoint,
    HoneycombEdge.trueEndpoint, step, horizontalCoordinate, boolInt] at outsideUpper
  omega


theorem distinguishedStartEdge_not_mem_topBoundaryEdges (width height : ℕ) :
    distinguishedStartEdge ∉ topBoundaryEdges width height := by
  intro edgeMem
  have edgeDirection :=
    isTopBoundaryEdge_direction (mem_topBoundaryEdges.mp edgeMem).2.1
  norm_num [distinguishedStartEdge, originEdge] at edgeDirection


theorem distinguishedStartEdge_not_mem_bottomBoundaryEdges (width height : ℕ) :
    distinguishedStartEdge ∉ bottomBoundaryEdges width height := by
  intro edgeMem
  have edgeDirection :=
    isBottomBoundaryEdge_direction (mem_bottomBoundaryEdges.mp edgeMem).2.1
  norm_num [distinguishedStartEdge, originEdge] at edgeDirection
  omega


theorem distinguishedStartEdge_disjoint_assignedBoundaryEdges (width height : ℕ) :
    Disjoint ({distinguishedStartEdge} : Finset HoneycombEdge)
      (leftBoundaryEdges width height ∪ rightBoundaryEdges width height ∪
        topBoundaryEdges width height ∪ bottomBoundaryEdges width height) := by
  rw [Finset.disjoint_left]
  intro edge edgeStart edgeAssigned
  simp only [Finset.mem_singleton] at edgeStart
  subst edge
  simp only [Finset.mem_union] at edgeAssigned
  rcases edgeAssigned with ((edgeLeft | edgeRight) | edgeTop) | edgeBottom
  · exact distinguishedStartEdge_not_mem_leftBoundaryEdges width height edgeLeft
  · exact distinguishedStartEdge_not_mem_rightBoundaryEdges width height edgeRight
  · exact distinguishedStartEdge_not_mem_topBoundaryEdges width height edgeTop
  · exact distinguishedStartEdge_not_mem_bottomBoundaryEdges width height edgeBottom


theorem boundaryWalkPartition_nonneg {domain : FiniteDomain}
    {startEdge : HoneycombEdge} {targetEdges : Finset HoneycombEdge}
    {x : ℝ} (x_nonneg : 0 ≤ x) :
  0 ≤ boundaryWalkPartition domain startEdge targetEdges x := by
  unfold boundaryWalkPartition targetWalkPartition
  positivity


theorem targetWalkPartition_nonneg {domain : FiniteDomain}
    {startEdge targetEdge : HoneycombEdge} {x : ℝ} (x_nonneg : 0 ≤ x) :
    0 ≤ targetWalkPartition domain startEdge targetEdge x := by
  unfold targetWalkPartition
  positivity


theorem targetWalkPartition_mono {smaller larger : FiniteDomain}
    (vertices_subset : smaller.vertices ⊆ larger.vertices)
    (startEdge targetEdge : HoneycombEdge) {x : ℝ} (x_nonneg : 0 ≤ x) :
    targetWalkPartition smaller startEdge targetEdge x ≤
      targetWalkPartition larger startEdge targetEdge x := by
  have card_le : smaller.vertices.card ≤ larger.vertices.card :=
    Finset.card_le_card vertices_subset
  unfold targetWalkPartition
  calc
    (∑ n ∈ Finset.range smaller.vertices.card,
        (domainMidEdgeWalksTo smaller startEdge targetEdge n).card * x ^ (n + 1)) ≤
        ∑ n ∈ Finset.range smaller.vertices.card,
          (domainMidEdgeWalksTo larger startEdge targetEdge n).card * x ^ (n + 1) := by
      apply Finset.sum_le_sum
      intro n _
      gcongr
      exact domainMidEdgeWalksTo_mono vertices_subset startEdge targetEdge
    _ ≤ ∑ n ∈ Finset.range larger.vertices.card,
        (domainMidEdgeWalksTo larger startEdge targetEdge n).card * x ^ (n + 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono card_le)
      intro n _ _
      positivity


theorem boundaryWalkPartition_mono {smaller larger : FiniteDomain}
    (vertices_subset : smaller.vertices ⊆ larger.vertices)
    (startEdge : HoneycombEdge) {smallerTargets largerTargets : Finset HoneycombEdge}
    (targets_subset : smallerTargets ⊆ largerTargets) {x : ℝ} (x_nonneg : 0 ≤ x) :
    boundaryWalkPartition smaller startEdge smallerTargets x ≤
      boundaryWalkPartition larger startEdge largerTargets x := by
  unfold boundaryWalkPartition
  calc
    (∑ targetEdge ∈ smallerTargets, targetWalkPartition smaller startEdge targetEdge x) ≤
        ∑ targetEdge ∈ smallerTargets,
          targetWalkPartition larger startEdge targetEdge x := by
      apply Finset.sum_le_sum
      intro targetEdge _
      exact targetWalkPartition_mono vertices_subset startEdge targetEdge x_nonneg
    _ ≤ ∑ targetEdge ∈ largerTargets,
        targetWalkPartition larger startEdge targetEdge x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg targets_subset
      intro targetEdge _ _
      exact targetWalkPartition_nonneg x_nonneg


theorem finiteArchPartition_mono_height (width : ℕ) {x : ℝ} (x_nonneg : 0 ≤ x) :
    Monotone fun height ↦ finiteArchPartition width height x := by
  intro height₁ height₂ height_le
  exact boundaryWalkPartition_mono
    (finiteStrip_vertices_mono le_rfl height_le) distinguishedStartEdge
    (leftBoundaryEdges_mono_height height_le) x_nonneg


theorem finiteBridgePartition_mono_height (width : ℕ) {x : ℝ} (x_nonneg : 0 ≤ x) :
    Monotone fun height ↦ finiteBridgePartition width height x := by
  intro height₁ height₂ height_le
  exact boundaryWalkPartition_mono
    (finiteStrip_vertices_mono le_rfl height_le) distinguishedStartEdge
    (rightBoundaryEdges_mono_height height_le) x_nonneg


theorem finiteArchPartition_nonneg {width height : ℕ} {x : ℝ}
    (x_nonneg : 0 ≤ x) : 0 ≤ finiteArchPartition width height x := by
  exact boundaryWalkPartition_nonneg x_nonneg


theorem finiteBridgePartition_nonneg {width height : ℕ} {x : ℝ}
    (x_nonneg : 0 ≤ x) : 0 ≤ finiteBridgePartition width height x := by
  exact boundaryWalkPartition_nonneg x_nonneg


theorem finiteExitPartition_nonneg {width height : ℕ} {x : ℝ}
    (x_nonneg : 0 ≤ x) : 0 ≤ finiteExitPartition width height x := by
  exact boundaryWalkPartition_nonneg x_nonneg


@[simp]
theorem horizontalCoordinate_origin : horizontalCoordinate origin = 0 := by
  rfl


@[simp]
theorem upperSlantCoordinate_origin : upperSlantCoordinate origin = 1 := by
  rfl


@[simp]
theorem lowerSlantCoordinate_origin : lowerSlantCoordinate origin = 1 := by
  rfl


theorem distinguishedStartEdge_boundary (width height : ℕ) (height_pos : 1 ≤ height) :
    (finiteStrip width height).IsBoundaryEdge distinguishedStartEdge := by
  have falseEndpoint_not_mem :
      distinguishedStartEdge.falseEndpoint ∉ (finiteStrip width height).vertices := by
    intro endpointMem
    have stripMem := (Finset.mem_filter.mp endpointMem).2
    norm_num [InFiniteStrip, InInfiniteStrip, distinguishedStartEdge,
      originEdge, origin, HoneycombEdge.falseEndpoint, horizontalCoordinate, boolInt] at stripMem
  have trueEndpoint_mem :
      distinguishedStartEdge.trueEndpoint ∈ (finiteStrip width height).vertices := by
    apply Finset.mem_filter.mpr
    constructor
    · simp [stripVertexBox, stripBoxRadius, distinguishedStartEdge,
        originEdge, origin, HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step]
      omega
    · norm_num [InFiniteStrip, InInfiniteStrip, distinguishedStartEdge,
        originEdge, origin, HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step,
        horizontalCoordinate, upperSlantCoordinate, lowerSlantCoordinate, boolInt]
      omega
  unfold FiniteDomain.IsBoundaryEdge
  intro membershipEqual
  exact falseEndpoint_not_mem (membershipEqual.symm ▸ trueEndpoint_mem)


theorem distinguishedStartEdge_mem_domainBoundaryEdges (width height : ℕ)
    (height_pos : 1 ≤ height) :
    distinguishedStartEdge ∈ domainBoundaryEdges (finiteStrip width height) := by
  have trueEndpoint_mem :
      distinguishedStartEdge.trueEndpoint ∈ (finiteStrip width height).vertices := by
    rw [mem_finiteStrip_iff]
    norm_num [InFiniteStrip, InInfiniteStrip, distinguishedStartEdge,
      originEdge, origin, HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step,
      horizontalCoordinate, upperSlantCoordinate, lowerSlantCoordinate, boolInt]
    omega
  exact mem_domainBoundaryEdges.mpr
    ⟨trueEndpoint_mem_domainIncidentEdges trueEndpoint_mem,
      distinguishedStartEdge_boundary width height height_pos⟩


theorem domainBoundaryEdges_eq_assigned (width height : ℕ) (height_pos : 1 ≤ height) :
    domainBoundaryEdges (finiteStrip width height) =
      insert distinguishedStartEdge
        (leftBoundaryEdges width height ∪ rightBoundaryEdges width height ∪
          topBoundaryEdges width height ∪ bottomBoundaryEdges width height) := by
  ext edge
  constructor
  · intro edgeMem
    rcases mem_start_or_assignedBoundary_of_mem_domainBoundaryEdges edgeMem with
      edgeStart | edgeLeft | edgeRight | edgeTop | edgeBottom
    · simp [edgeStart]
    · simp [edgeLeft]
    · simp [edgeRight]
    · simp [edgeTop]
    · simp [edgeBottom]
  · intro edgeMem
    rw [Finset.mem_insert] at edgeMem
    rcases edgeMem with edgeStart | edgeAssigned
    · subst edge
      exact distinguishedStartEdge_mem_domainBoundaryEdges width height height_pos
    have edgeCases :
        edge ∈ leftBoundaryEdges width height ∨
          edge ∈ rightBoundaryEdges width height ∨
          edge ∈ topBoundaryEdges width height ∨
          edge ∈ bottomBoundaryEdges width height := by
      simpa only [Finset.mem_union, or_assoc] using edgeAssigned
    rcases edgeCases with edgeLeft | edgeRight | edgeTop | edgeBottom
    · exact (mem_leftBoundaryEdges.mp edgeLeft).1
    · exact (mem_rightBoundaryEdges.mp edgeRight).1
    · exact (mem_topBoundaryEdges.mp edgeTop).1
    · exact (mem_bottomBoundaryEdges.mp edgeBottom).1


@[simp]
theorem horizontalCoordinate_step (vertex : HoneycombVertex) (direction : Fin 3) :
    horizontalCoordinate (step vertex direction) =
      if vertex.side then
        horizontalCoordinate vertex - (if direction.1 = 0 then 2 else -1)
      else
        horizontalCoordinate vertex + (if direction.1 = 0 then 2 else -1) := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    norm_num [horizontalCoordinate, boolInt, step]
  all_goals omega


@[simp]
theorem upperSlantCoordinate_step (vertex : HoneycombVertex) (direction : Fin 3) :
    upperSlantCoordinate (step vertex direction) =
      if vertex.side then
        upperSlantCoordinate vertex - (if direction.1 = 1 then 4 else -2)
      else
        upperSlantCoordinate vertex + (if direction.1 = 1 then 4 else -2) := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    norm_num [upperSlantCoordinate, boolInt, step]
  all_goals omega


@[simp]
theorem lowerSlantCoordinate_step (vertex : HoneycombVertex) (direction : Fin 3) :
    lowerSlantCoordinate (step vertex direction) =
      if vertex.side then
        lowerSlantCoordinate vertex - (if direction.1 = 2 then 4 else -2)
      else
        lowerSlantCoordinate vertex + (if direction.1 = 2 then 4 else -2) := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    norm_num [lowerSlantCoordinate, boolInt, step]
  all_goals omega

end Submission.Strip
