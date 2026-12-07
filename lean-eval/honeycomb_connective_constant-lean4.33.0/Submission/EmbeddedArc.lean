import Submission.BoundaryWinding
import Submission.StripTopology

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.EmbeddedArc

open Submission.Helpers Submission.MidEdge Submission.WalkOperations Submission.LocalPartition
  Submission.Observable Submission.Strip Submission.StripTopology Submission.BoundaryWinding


def scaledEdgeVector (direction : Fin 3) : ℝ × ℝ :=
  match direction.1 with
  | 0 => (1, 1)
  | 1 => (-2, 1)
  | _ => (1, -2)


noncomputable def scaledEdgeMidpoint (edge : HoneycombEdge) : ℝ × ℝ :=
  (2 : ℝ)⁻¹ •
    (scaledVertexEmbedding edge.falseEndpoint + scaledVertexEmbedding edge.trueEndpoint)


def midEdgeStripCarrier (width height : ℕ) : Set (ℝ × ℝ) :=
  {point | -(3 * (height : ℝ)) - 1 ≤ point.1 ∧
    -(3 * (height : ℝ)) - 1 ≤ point.2 ∧
    1 ≤ point.1 + point.2 ∧
    point.1 + point.2 ≤ 3 * (width : ℝ) + 4}


def midEdgeStripInterior (width height : ℕ) : Set (ℝ × ℝ) :=
  {point | -(3 * (height : ℝ)) - 1 < point.1 ∧
    -(3 * (height : ℝ)) - 1 < point.2 ∧
    1 < point.1 + point.2 ∧
    point.1 + point.2 < 3 * (width : ℝ) + 4}


def midEdgeStripBoundary (width height : ℕ) : Set (ℝ × ℝ) :=
  midEdgeStripCarrier width height \ midEdgeStripInterior width height


def lowerLeftCarrierCorner (height : ℕ) : ℝ × ℝ :=
  (-(3 * (height : ℝ)) - 1, 3 * (height : ℝ) + 2)


def upperLeftCarrierCorner (width height : ℕ) : ℝ × ℝ :=
  (-(3 * (height : ℝ)) - 1,
    3 * (width : ℝ) + 3 * (height : ℝ) + 5)


def lowerRightCarrierCorner (height : ℕ) : ℝ × ℝ :=
  (3 * (height : ℝ) + 2, -(3 * (height : ℝ)) - 1)


def upperRightCarrierCorner (width height : ℕ) : ℝ × ℝ :=
  (3 * (width : ℝ) + 3 * (height : ℝ) + 5,
    -(3 * (height : ℝ)) - 1)


theorem midEdgeStripCarrier_convex (width height : ℕ) :
    Convex ℝ (midEdgeStripCarrier width height) := by
  intro left leftMem right rightMem leftWeight rightWeight
    leftWeight_nonneg rightWeight_nonneg weights_sum
  rcases left with ⟨leftX, leftY⟩
  rcases right with ⟨rightX, rightY⟩
  simp only [midEdgeStripCarrier, Set.mem_setOf_eq] at leftMem rightMem ⊢
  rcases leftMem with ⟨leftXLower, leftYLower, leftSumLower, leftSumUpper⟩
  rcases rightMem with ⟨rightXLower, rightYLower, rightSumLower, rightSumUpper⟩
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith


theorem midEdgeStripInterior_convex (width height : ℕ) :
    Convex ℝ (midEdgeStripInterior width height) := by
  intro left leftMem right rightMem leftWeight rightWeight
    leftWeight_nonneg rightWeight_nonneg weights_sum
  by_cases leftWeight_zero : leftWeight = 0
  · subst leftWeight
    have rightWeight_one : rightWeight = 1 := by linarith
    simpa [rightWeight_one] using rightMem
  have leftWeight_pos : 0 < leftWeight :=
    lt_of_le_of_ne leftWeight_nonneg (Ne.symm leftWeight_zero)
  rcases left with ⟨leftX, leftY⟩
  rcases right with ⟨rightX, rightY⟩
  simp only [midEdgeStripInterior, Set.mem_setOf_eq] at leftMem rightMem ⊢
  rcases leftMem with ⟨leftXLower, leftYLower, leftSumLower, leftSumUpper⟩
  rcases rightMem with ⟨rightXLower, rightYLower, rightSumLower, rightSumUpper⟩
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  constructor
  · have strictPart : 0 < leftWeight *
        (leftX - (-(3 * (height : ℝ)) - 1)) :=
      mul_pos leftWeight_pos (sub_pos.mpr leftXLower)
    have weakPart : 0 ≤ rightWeight *
        (rightX - (-(3 * (height : ℝ)) - 1)) :=
      mul_nonneg rightWeight_nonneg (sub_nonneg.mpr rightXLower.le)
    nlinarith
  constructor
  · have strictPart : 0 < leftWeight *
        (leftY - (-(3 * (height : ℝ)) - 1)) :=
      mul_pos leftWeight_pos (sub_pos.mpr leftYLower)
    have weakPart : 0 ≤ rightWeight *
        (rightY - (-(3 * (height : ℝ)) - 1)) :=
      mul_nonneg rightWeight_nonneg (sub_nonneg.mpr rightYLower.le)
    nlinarith
  constructor
  · have strictPart : 0 < leftWeight * ((leftX + leftY) - 1) :=
      mul_pos leftWeight_pos (sub_pos.mpr leftSumLower)
    have weakPart : 0 ≤ rightWeight * ((rightX + rightY) - 1) :=
      mul_nonneg rightWeight_nonneg (sub_nonneg.mpr rightSumLower.le)
    nlinarith
  · have strictPart : 0 < leftWeight *
        ((3 * (width : ℝ) + 4) - (leftX + leftY)) :=
      mul_pos leftWeight_pos (sub_pos.mpr leftSumUpper)
    have weakPart : 0 ≤ rightWeight *
        ((3 * (width : ℝ) + 4) - (rightX + rightY)) :=
      mul_nonneg rightWeight_nonneg (sub_nonneg.mpr rightSumUpper.le)
    nlinarith


theorem openSegment_carrier_interior_subset_midEdgeStripInterior
    {width height : ℕ} {boundaryPoint interiorPoint : ℝ × ℝ}
    (boundaryMem : boundaryPoint ∈ midEdgeStripCarrier width height)
    (interiorMem : interiorPoint ∈ midEdgeStripInterior width height) :
    openSegment ℝ boundaryPoint interiorPoint ⊆ midEdgeStripInterior width height := by
  rintro point pointMem
  rw [openSegment_eq_image] at pointMem
  obtain ⟨weight, ⟨weight_pos, weight_lt⟩, rfl⟩ := pointMem
  rcases boundaryPoint with ⟨boundaryX, boundaryY⟩
  rcases interiorPoint with ⟨interiorX, interiorY⟩
  simp only [midEdgeStripCarrier, midEdgeStripInterior, Set.mem_setOf_eq]
    at boundaryMem interiorMem ⊢
  rcases boundaryMem with
    ⟨boundaryXLower, boundaryYLower, boundarySumLower, boundarySumUpper⟩
  rcases interiorMem with
    ⟨interiorXLower, interiorYLower, interiorSumLower, interiorSumUpper⟩
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  have one_sub_pos : 0 < 1 - weight := sub_pos.mpr weight_lt
  constructor
  · have weakPart : 0 ≤ (1 - weight) *
        (boundaryX - (-(3 * (height : ℝ)) - 1)) :=
      mul_nonneg one_sub_pos.le (sub_nonneg.mpr boundaryXLower)
    have strictPart : 0 < weight *
        (interiorX - (-(3 * (height : ℝ)) - 1)) :=
      mul_pos weight_pos (sub_pos.mpr interiorXLower)
    nlinarith
  constructor
  · have weakPart : 0 ≤ (1 - weight) *
        (boundaryY - (-(3 * (height : ℝ)) - 1)) :=
      mul_nonneg one_sub_pos.le (sub_nonneg.mpr boundaryYLower)
    have strictPart : 0 < weight *
        (interiorY - (-(3 * (height : ℝ)) - 1)) :=
      mul_pos weight_pos (sub_pos.mpr interiorYLower)
    nlinarith
  constructor
  · have weakPart : 0 ≤ (1 - weight) *
        ((boundaryX + boundaryY) - 1) :=
      mul_nonneg one_sub_pos.le (sub_nonneg.mpr boundarySumLower)
    have strictPart : 0 < weight * ((interiorX + interiorY) - 1) :=
      mul_pos weight_pos (sub_pos.mpr interiorSumLower)
    nlinarith
  · have weakPart : 0 ≤ (1 - weight) *
        ((3 * (width : ℝ) + 4) - (boundaryX + boundaryY)) :=
      mul_nonneg one_sub_pos.le (sub_nonneg.mpr boundarySumUpper)
    have strictPart : 0 < weight *
        ((3 * (width : ℝ) + 4) - (interiorX + interiorY)) :=
      mul_pos weight_pos (sub_pos.mpr interiorSumUpper)
    nlinarith


theorem openSegment_interior_carrier_subset_midEdgeStripInterior
    {width height : ℕ} {interiorPoint boundaryPoint : ℝ × ℝ}
    (interiorMem : interiorPoint ∈ midEdgeStripInterior width height)
    (boundaryMem : boundaryPoint ∈ midEdgeStripCarrier width height) :
    openSegment ℝ interiorPoint boundaryPoint ⊆ midEdgeStripInterior width height := by
  rw [openSegment_symm]
  exact openSegment_carrier_interior_subset_midEdgeStripInterior boundaryMem interiorMem


theorem lowerLeftCarrierCorner_mem (width height : ℕ) :
    lowerLeftCarrierCorner height ∈ midEdgeStripCarrier width height := by
  simp only [lowerLeftCarrierCorner, midEdgeStripCarrier, Set.mem_setOf_eq]
  have width_nonneg : (0 : ℝ) ≤ width := by positivity
  have height_nonneg : (0 : ℝ) ≤ height := by positivity
  constructor
  · rfl
  constructor
  · nlinarith
  constructor <;> nlinarith


theorem upperLeftCarrierCorner_mem (width height : ℕ) :
    upperLeftCarrierCorner width height ∈ midEdgeStripCarrier width height := by
  simp only [upperLeftCarrierCorner, midEdgeStripCarrier, Set.mem_setOf_eq]
  have width_nonneg : (0 : ℝ) ≤ width := by positivity
  have height_nonneg : (0 : ℝ) ≤ height := by positivity
  constructor
  · rfl
  constructor
  · nlinarith
  constructor <;> nlinarith


theorem lowerRightCarrierCorner_mem (width height : ℕ) :
    lowerRightCarrierCorner height ∈ midEdgeStripCarrier width height := by
  simp only [lowerRightCarrierCorner, midEdgeStripCarrier, Set.mem_setOf_eq]
  have width_nonneg : (0 : ℝ) ≤ width := by positivity
  have height_nonneg : (0 : ℝ) ≤ height := by positivity
  constructor
  · nlinarith
  constructor
  · rfl
  constructor <;> nlinarith


theorem upperRightCarrierCorner_mem (width height : ℕ) :
    upperRightCarrierCorner width height ∈ midEdgeStripCarrier width height := by
  simp only [upperRightCarrierCorner, midEdgeStripCarrier, Set.mem_setOf_eq]
  have width_nonneg : (0 : ℝ) ≤ width := by positivity
  have height_nonneg : (0 : ℝ) ≤ height := by positivity
  constructor
  · nlinarith
  constructor
  · rfl
  constructor <;> nlinarith


@[simp]
theorem lowerLeftCarrierCorner_lowerFacet (height : ℕ) :
    (lowerLeftCarrierCorner height).1 + (lowerLeftCarrierCorner height).2 = 1 := by
  simp only [lowerLeftCarrierCorner]
  ring


@[simp]
theorem lowerLeftCarrierCorner_leftFacet (height : ℕ) :
    (lowerLeftCarrierCorner height).1 = -(3 * (height : ℝ)) - 1 := by
  rfl


@[simp]
theorem upperLeftCarrierCorner_upperFacet (width height : ℕ) :
    (upperLeftCarrierCorner width height).1 +
      (upperLeftCarrierCorner width height).2 = 3 * (width : ℝ) + 4 := by
  simp only [upperLeftCarrierCorner]
  ring


@[simp]
theorem upperLeftCarrierCorner_leftFacet (width height : ℕ) :
    (upperLeftCarrierCorner width height).1 = -(3 * (height : ℝ)) - 1 := by
  rfl


@[simp]
theorem lowerRightCarrierCorner_lowerFacet (height : ℕ) :
    (lowerRightCarrierCorner height).1 + (lowerRightCarrierCorner height).2 = 1 := by
  simp only [lowerRightCarrierCorner]
  ring


@[simp]
theorem lowerRightCarrierCorner_bottomFacet (height : ℕ) :
    (lowerRightCarrierCorner height).2 = -(3 * (height : ℝ)) - 1 := by
  rfl


@[simp]
theorem upperRightCarrierCorner_upperFacet (width height : ℕ) :
    (upperRightCarrierCorner width height).1 +
      (upperRightCarrierCorner width height).2 = 3 * (width : ℝ) + 4 := by
  simp only [upperRightCarrierCorner]
  ring


@[simp]
theorem upperRightCarrierCorner_bottomFacet (width height : ℕ) :
    (upperRightCarrierCorner width height).2 = -(3 * (height : ℝ)) - 1 := by
  rfl


theorem finiteStrip_vertex_mem_midEdgeStripInterior {width height : ℕ}
    {vertex : HoneycombVertex} (vertexMem : vertex ∈ (finiteStrip width height).vertices) :
    scaledVertexEmbedding vertex ∈ midEdgeStripInterior width height := by
  have vertexInStrip := mem_finiteStrip_iff.mp vertexMem
  rcases vertex with ⟨x, y, side⟩
  cases side <;>
    simp only [InFiniteStrip, InInfiniteStrip, horizontalCoordinate,
      upperSlantCoordinate, lowerSlantCoordinate, scaledVertexEmbedding,
      midEdgeStripInterior, Set.mem_setOf_eq, boolInt, Bool.false_eq_true,
      ↓reduceIte] at vertexInStrip ⊢ <;>
    norm_cast at vertexInStrip ⊢ <;> omega


theorem finiteStrip_vertex_mem_midEdgeStripCarrier {width height : ℕ}
    {vertex : HoneycombVertex} (vertexMem : vertex ∈ (finiteStrip width height).vertices) :
    scaledVertexEmbedding vertex ∈ midEdgeStripCarrier width height := by
  have interiorMem := finiteStrip_vertex_mem_midEdgeStripInterior vertexMem
  simp only [midEdgeStripInterior, midEdgeStripCarrier, Set.mem_setOf_eq] at interiorMem ⊢
  exact ⟨interiorMem.1.le, interiorMem.2.1.le, interiorMem.2.2.1.le,
    interiorMem.2.2.2.le⟩


theorem distinguishedStartMidpoint_mem_midEdgeStripCarrier (width height : ℕ) :
    scaledEdgeMidpoint distinguishedStartEdge ∈ midEdgeStripCarrier width height := by
  have midpoint_eq : scaledEdgeMidpoint distinguishedStartEdge =
      ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹) := by
    ext <;> norm_num [scaledEdgeMidpoint, distinguishedStartEdge, originEdge,
      HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, origin, step,
      scaledVertexEmbedding, boolInt]
  rw [midpoint_eq]
  simp only [midEdgeStripCarrier, Set.mem_setOf_eq]
  constructor
  · have height_nonneg : (0 : ℝ) ≤ height := by positivity
    norm_num
    nlinarith
  constructor
  · have height_nonneg : (0 : ℝ) ≤ height := by positivity
    norm_num
    nlinarith
  constructor
  · norm_num
  · have width_nonneg : (0 : ℝ) ≤ width := by positivity
    norm_num
    nlinarith


theorem distinguishedStartMidpoint_on_lowerFacet :
    (scaledEdgeMidpoint distinguishedStartEdge).1 +
      (scaledEdgeMidpoint distinguishedStartEdge).2 = 1 := by
  norm_num [scaledEdgeMidpoint, distinguishedStartEdge, originEdge,
    HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, origin, step,
    scaledVertexEmbedding, boolInt]


theorem sum_eq_of_mem_segment_of_endpoint_sums {left right point : ℝ × ℝ}
    {value : ℝ} (pointMem : point ∈ segment ℝ left right)
    (leftSum : left.1 + left.2 = value) (rightSum : right.1 + right.2 = value) :
    point.1 + point.2 = value := by
  rw [segment_eq_image] at pointMem
  obtain ⟨weight, _, rfl⟩ := pointMem
  change ((1 - weight) * left.1 + weight * right.1) +
      ((1 - weight) * left.2 + weight * right.2) = value
  calc
    _ = (1 - weight) * (left.1 + left.2) +
        weight * (right.1 + right.2) := by ring
    _ = (1 - weight) * value + weight * value := by rw [leftSum, rightSum]
    _ = value := by ring


theorem fst_eq_of_mem_segment_of_endpoint_fst {left right point : ℝ × ℝ}
    {value : ℝ} (pointMem : point ∈ segment ℝ left right)
    (leftFst : left.1 = value) (rightFst : right.1 = value) :
    point.1 = value := by
  rw [segment_eq_image] at pointMem
  obtain ⟨weight, _, rfl⟩ := pointMem
  change (1 - weight) * left.1 + weight * right.1 = value
  rw [leftFst, rightFst]
  ring


theorem snd_eq_of_mem_segment_of_endpoint_snd {left right point : ℝ × ℝ}
    {value : ℝ} (pointMem : point ∈ segment ℝ left right)
    (leftSnd : left.2 = value) (rightSnd : right.2 = value) :
    point.2 = value := by
  rw [segment_eq_image] at pointMem
  obtain ⟨weight, _, rfl⟩ := pointMem
  change (1 - weight) * left.2 + weight * right.2 = value
  rw [leftSnd, rightSnd]
  ring


theorem lowerFacetSegment_subset_midEdgeStripBoundary {width height : ℕ}
    {left right : ℝ × ℝ}
    (leftMem : left ∈ midEdgeStripCarrier width height)
    (rightMem : right ∈ midEdgeStripCarrier width height)
    (leftFacet : left.1 + left.2 = 1) (rightFacet : right.1 + right.2 = 1) :
    segment ℝ left right ⊆ midEdgeStripBoundary width height := by
  intro point pointMem
  constructor
  · exact (midEdgeStripCarrier_convex width height).segment_subset
      leftMem rightMem pointMem
  · intro pointInterior
    have pointFacet := sum_eq_of_mem_segment_of_endpoint_sums
      pointMem leftFacet rightFacet
    exact (ne_of_gt pointInterior.2.2.1) pointFacet


theorem upperFacetSegment_subset_midEdgeStripBoundary {width height : ℕ}
    {left right : ℝ × ℝ}
    (leftMem : left ∈ midEdgeStripCarrier width height)
    (rightMem : right ∈ midEdgeStripCarrier width height)
    (leftFacet : left.1 + left.2 = 3 * (width : ℝ) + 4)
    (rightFacet : right.1 + right.2 = 3 * (width : ℝ) + 4) :
    segment ℝ left right ⊆ midEdgeStripBoundary width height := by
  intro point pointMem
  constructor
  · exact (midEdgeStripCarrier_convex width height).segment_subset
      leftMem rightMem pointMem
  · intro pointInterior
    have pointFacet := sum_eq_of_mem_segment_of_endpoint_sums
      pointMem leftFacet rightFacet
    exact (ne_of_lt pointInterior.2.2.2) pointFacet


theorem leftFacetSegment_subset_midEdgeStripBoundary {width height : ℕ}
    {left right : ℝ × ℝ}
    (leftMem : left ∈ midEdgeStripCarrier width height)
    (rightMem : right ∈ midEdgeStripCarrier width height)
    (leftFacet : left.1 = -(3 * (height : ℝ)) - 1)
    (rightFacet : right.1 = -(3 * (height : ℝ)) - 1) :
    segment ℝ left right ⊆ midEdgeStripBoundary width height := by
  intro point pointMem
  constructor
  · exact (midEdgeStripCarrier_convex width height).segment_subset
      leftMem rightMem pointMem
  · intro pointInterior
    have pointFacet := fst_eq_of_mem_segment_of_endpoint_fst
      pointMem leftFacet rightFacet
    exact (ne_of_gt pointInterior.1) pointFacet


theorem bottomFacetSegment_subset_midEdgeStripBoundary {width height : ℕ}
    {left right : ℝ × ℝ}
    (leftMem : left ∈ midEdgeStripCarrier width height)
    (rightMem : right ∈ midEdgeStripCarrier width height)
    (leftFacet : left.2 = -(3 * (height : ℝ)) - 1)
    (rightFacet : right.2 = -(3 * (height : ℝ)) - 1) :
    segment ℝ left right ⊆ midEdgeStripBoundary width height := by
  intro point pointMem
  constructor
  · exact (midEdgeStripCarrier_convex width height).segment_subset
      leftMem rightMem pointMem
  · intro pointInterior
    have pointFacet := snd_eq_of_mem_segment_of_endpoint_snd
      pointMem leftFacet rightFacet
    exact (ne_of_gt pointInterior.2.1) pointFacet


theorem leftBoundaryMidpoint_mem_midEdgeStripCarrier {width height : ℕ}
    {edge : HoneycombEdge} (edgeLeft : IsLeftBoundaryEdge width height edge) :
    scaledEdgeMidpoint edge ∈ midEdgeStripCarrier width height := by
  have edgeDirection := isLeftBoundaryEdge_direction edgeLeft
  have insideStrip := mem_finiteStrip_iff.mp (isLeftBoundaryEdge_trueEndpoint_mem edgeLeft)
  have outside := edgeLeft.2
  rcases edge with ⟨x, y, direction⟩
  change direction = 0 at edgeDirection
  subst direction
  simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    horizontalCoordinate, scaledEdgeMidpoint, scaledVertexEmbedding,
    midEdgeStripCarrier, Set.mem_setOf_eq, InFiniteStrip, InInfiniteStrip,
    upperSlantCoordinate, lowerSlantCoordinate, boolInt, Bool.false_eq_true,
    ↓reduceIte, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul] at insideStrip outside ⊢
  norm_num at insideStrip outside ⊢
  rcases insideStrip with ⟨⟨horizontalLower, horizontalUpper⟩, upperBound, lowerBound⟩
  have xLower : -(height : ℤ) ≤ x := by omega
  have yLower : -(height : ℤ) ≤ y := by omega
  have sum_eq : x + y = 0 := by omega
  have xLowerReal : -(height : ℝ) ≤ (x : ℝ) := by exact_mod_cast xLower
  have yLowerReal : -(height : ℝ) ≤ (y : ℝ) := by exact_mod_cast yLower
  have sumReal : (x : ℝ) + (y : ℝ) = 0 := by exact_mod_cast sum_eq
  have width_nonneg : (0 : ℝ) ≤ width := by positivity
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith


theorem leftBoundaryMidpoint_on_lowerFacet {width height : ℕ}
    {edge : HoneycombEdge} (edgeLeft : IsLeftBoundaryEdge width height edge) :
    (scaledEdgeMidpoint edge).1 + (scaledEdgeMidpoint edge).2 = 1 := by
  have edgeDirection := isLeftBoundaryEdge_direction edgeLeft
  have insideStrip := mem_finiteStrip_iff.mp (isLeftBoundaryEdge_trueEndpoint_mem edgeLeft)
  have outside := edgeLeft.2
  rcases edge with ⟨x, y, direction⟩
  change direction = 0 at edgeDirection
  subst direction
  simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    horizontalCoordinate, scaledEdgeMidpoint, scaledVertexEmbedding,
    InFiniteStrip, InInfiniteStrip, upperSlantCoordinate, lowerSlantCoordinate,
    boolInt, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, Prod.smul_mk,
    smul_eq_mul] at insideStrip outside ⊢
  norm_num at insideStrip outside ⊢
  have sum_eq : x + y = 0 := by omega
  have sumReal : (x : ℝ) + (y : ℝ) = 0 := by exact_mod_cast sum_eq
  nlinarith


theorem rightBoundaryMidpoint_mem_midEdgeStripCarrier {width height : ℕ}
    {edge : HoneycombEdge} (edgeRight : IsRightBoundaryEdge width height edge) :
    scaledEdgeMidpoint edge ∈ midEdgeStripCarrier width height := by
  have edgeDirection := isRightBoundaryEdge_direction edgeRight
  have insideStrip := mem_finiteStrip_iff.mp (isRightBoundaryEdge_falseEndpoint_mem edgeRight)
  have outside := edgeRight.2
  rcases edge with ⟨x, y, direction⟩
  change direction = 0 at edgeDirection
  subst direction
  simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    horizontalCoordinate, scaledEdgeMidpoint, scaledVertexEmbedding,
    midEdgeStripCarrier, Set.mem_setOf_eq, InFiniteStrip, InInfiniteStrip,
    upperSlantCoordinate, lowerSlantCoordinate, boolInt, Bool.false_eq_true,
    ↓reduceIte, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul] at insideStrip outside ⊢
  norm_num at insideStrip outside ⊢
  rcases insideStrip with ⟨⟨horizontalLower, horizontalUpper⟩, upperBound, lowerBound⟩
  have xLower : -(height : ℤ) ≤ x := by omega
  have yLower : -(height : ℤ) ≤ y := by omega
  have sum_eq : x + y = width + 1 := by omega
  have xLowerReal : -(height : ℝ) ≤ (x : ℝ) := by exact_mod_cast xLower
  have yLowerReal : -(height : ℝ) ≤ (y : ℝ) := by exact_mod_cast yLower
  have sumReal : (x : ℝ) + (y : ℝ) = width + 1 := by exact_mod_cast sum_eq
  have width_nonneg : (0 : ℝ) ≤ width := by positivity
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith


theorem rightBoundaryMidpoint_on_upperFacet {width height : ℕ}
    {edge : HoneycombEdge} (edgeRight : IsRightBoundaryEdge width height edge) :
    (scaledEdgeMidpoint edge).1 + (scaledEdgeMidpoint edge).2 =
      3 * (width : ℝ) + 4 := by
  have edgeDirection := isRightBoundaryEdge_direction edgeRight
  have insideStrip := mem_finiteStrip_iff.mp (isRightBoundaryEdge_falseEndpoint_mem edgeRight)
  have outside := edgeRight.2
  rcases edge with ⟨x, y, direction⟩
  change direction = 0 at edgeDirection
  subst direction
  simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    horizontalCoordinate, scaledEdgeMidpoint, scaledVertexEmbedding,
    InFiniteStrip, InInfiniteStrip, upperSlantCoordinate, lowerSlantCoordinate,
    boolInt, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, Prod.smul_mk,
    smul_eq_mul] at insideStrip outside ⊢
  norm_num at insideStrip outside ⊢
  have sum_eq : x + y = width + 1 := by omega
  have sumReal : (x : ℝ) + (y : ℝ) = width + 1 := by exact_mod_cast sum_eq
  nlinarith


theorem topBoundaryMidpoint_mem_midEdgeStripCarrier {width height : ℕ}
    {edge : HoneycombEdge} (edgeTop : IsTopBoundaryEdge width height edge) :
    scaledEdgeMidpoint edge ∈ midEdgeStripCarrier width height := by
  have edgeDirection := isTopBoundaryEdge_direction edgeTop
  have insideStrip := mem_finiteStrip_iff.mp (isTopBoundaryEdge_falseEndpoint_mem edgeTop)
  have outside := edgeTop.2
  rcases edge with ⟨x, y, direction⟩
  change direction = 1 at edgeDirection
  subst direction
  simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    horizontalCoordinate, scaledEdgeMidpoint, scaledVertexEmbedding,
    midEdgeStripCarrier, Set.mem_setOf_eq, InFiniteStrip, InInfiniteStrip,
    upperSlantCoordinate, lowerSlantCoordinate, boolInt, Bool.false_eq_true,
    ↓reduceIte, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul] at insideStrip outside ⊢
  norm_num at insideStrip outside ⊢
  rcases insideStrip with ⟨⟨horizontalLower, horizontalUpper⟩, upperBound, lowerBound⟩
  have x_eq : x = -(height : ℤ) := by omega
  have yLower : -(height : ℤ) ≤ y := by omega
  have sumLower : 1 ≤ x + y := by omega
  have sumUpper : x + y ≤ width + 1 := by omega
  have xReal : (x : ℝ) = -(height : ℝ) := by exact_mod_cast x_eq
  have yLowerReal : -(height : ℝ) ≤ (y : ℝ) := by exact_mod_cast yLower
  have sumLowerReal : (1 : ℝ) ≤ (x : ℝ) + y := by exact_mod_cast sumLower
  have sumUpperReal : (x : ℝ) + y ≤ width + 1 := by exact_mod_cast sumUpper
  have width_nonneg : (0 : ℝ) ≤ width := by positivity
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith


theorem topBoundaryMidpoint_on_leftFacet {width height : ℕ}
    {edge : HoneycombEdge} (edgeTop : IsTopBoundaryEdge width height edge) :
    (scaledEdgeMidpoint edge).1 = -(3 * (height : ℝ)) - 1 := by
  have edgeDirection := isTopBoundaryEdge_direction edgeTop
  have insideStrip := mem_finiteStrip_iff.mp (isTopBoundaryEdge_falseEndpoint_mem edgeTop)
  have outside := edgeTop.2
  rcases edge with ⟨x, y, direction⟩
  change direction = 1 at edgeDirection
  subst direction
  simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    scaledEdgeMidpoint, scaledVertexEmbedding, upperSlantCoordinate,
    InFiniteStrip, InInfiniteStrip, horizontalCoordinate, lowerSlantCoordinate,
    boolInt, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, Prod.smul_mk,
    smul_eq_mul] at insideStrip outside ⊢
  norm_num at insideStrip outside ⊢
  have x_eq : x = -(height : ℤ) := by omega
  have xReal : (x : ℝ) = -(height : ℝ) := by exact_mod_cast x_eq
  nlinarith


theorem bottomBoundaryMidpoint_mem_midEdgeStripCarrier {width height : ℕ}
    {edge : HoneycombEdge} (edgeBottom : IsBottomBoundaryEdge width height edge) :
    scaledEdgeMidpoint edge ∈ midEdgeStripCarrier width height := by
  have edgeDirection := isBottomBoundaryEdge_direction edgeBottom
  have insideStrip := mem_finiteStrip_iff.mp (isBottomBoundaryEdge_falseEndpoint_mem edgeBottom)
  have outside := edgeBottom.2
  rcases edge with ⟨x, y, direction⟩
  change direction = 2 at edgeDirection
  subst direction
  simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    horizontalCoordinate, scaledEdgeMidpoint, scaledVertexEmbedding,
    midEdgeStripCarrier, Set.mem_setOf_eq, InFiniteStrip, InInfiniteStrip,
    upperSlantCoordinate, lowerSlantCoordinate, boolInt, Bool.false_eq_true,
    ↓reduceIte, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul] at insideStrip outside ⊢
  norm_num at insideStrip outside ⊢
  rcases insideStrip with ⟨⟨horizontalLower, horizontalUpper⟩, upperBound, lowerBound⟩
  have xLower : -(height : ℤ) ≤ x := by omega
  have y_eq : y = -(height : ℤ) := by omega
  have sumLower : 1 ≤ x + y := by omega
  have sumUpper : x + y ≤ width + 1 := by omega
  have xLowerReal : -(height : ℝ) ≤ (x : ℝ) := by exact_mod_cast xLower
  have yReal : (y : ℝ) = -(height : ℝ) := by exact_mod_cast y_eq
  have sumLowerReal : (1 : ℝ) ≤ (x : ℝ) + y := by exact_mod_cast sumLower
  have sumUpperReal : (x : ℝ) + y ≤ width + 1 := by exact_mod_cast sumUpper
  have width_nonneg : (0 : ℝ) ≤ width := by positivity
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith


theorem bottomBoundaryMidpoint_on_bottomFacet {width height : ℕ}
    {edge : HoneycombEdge} (edgeBottom : IsBottomBoundaryEdge width height edge) :
    (scaledEdgeMidpoint edge).2 = -(3 * (height : ℝ)) - 1 := by
  have edgeDirection := isBottomBoundaryEdge_direction edgeBottom
  have insideStrip := mem_finiteStrip_iff.mp (isBottomBoundaryEdge_falseEndpoint_mem edgeBottom)
  have outside := edgeBottom.2
  rcases edge with ⟨x, y, direction⟩
  change direction = 2 at edgeDirection
  subst direction
  simp only [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    scaledEdgeMidpoint, scaledVertexEmbedding, lowerSlantCoordinate,
    InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
    boolInt, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, Prod.smul_mk,
    smul_eq_mul] at insideStrip outside ⊢
  norm_num at insideStrip outside ⊢
  have y_eq : y = -(height : ℤ) := by omega
  have yReal : (y : ℝ) = -(height : ℝ) := by exact_mod_cast y_eq
  nlinarith


noncomputable def leftExteriorCap (endEdge : HoneycombEdge) : Set (ℝ × ℝ) :=
  segment ℝ (scaledEdgeMidpoint endEdge)
    (scaledEdgeMidpoint distinguishedStartEdge)


noncomputable def rightExteriorCap (width height : ℕ)
    (endEdge : HoneycombEdge) : Set (ℝ × ℝ) :=
  segment ℝ (scaledEdgeMidpoint endEdge) (upperLeftCarrierCorner width height) ∪
    (segment ℝ (upperLeftCarrierCorner width height) (lowerLeftCarrierCorner height) ∪
      segment ℝ (lowerLeftCarrierCorner height)
        (scaledEdgeMidpoint distinguishedStartEdge))


noncomputable def topExteriorCap (height : ℕ)
    (endEdge : HoneycombEdge) : Set (ℝ × ℝ) :=
  segment ℝ (scaledEdgeMidpoint endEdge) (lowerLeftCarrierCorner height) ∪
    segment ℝ (lowerLeftCarrierCorner height)
      (scaledEdgeMidpoint distinguishedStartEdge)


noncomputable def bottomExteriorCap (height : ℕ)
    (endEdge : HoneycombEdge) : Set (ℝ × ℝ) :=
  segment ℝ (scaledEdgeMidpoint endEdge) (lowerRightCarrierCorner height) ∪
    segment ℝ (lowerRightCarrierCorner height)
      (scaledEdgeMidpoint distinguishedStartEdge)


theorem leftExteriorCap_subset_midEdgeStripBoundary {width height : ℕ}
    {endEdge : HoneycombEdge} (endEdgeLeft : IsLeftBoundaryEdge width height endEdge) :
    leftExteriorCap endEdge ⊆ midEdgeStripBoundary width height := by
  exact lowerFacetSegment_subset_midEdgeStripBoundary
    (leftBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeLeft)
    (distinguishedStartMidpoint_mem_midEdgeStripCarrier width height)
    (leftBoundaryMidpoint_on_lowerFacet endEdgeLeft)
    distinguishedStartMidpoint_on_lowerFacet


theorem rightExteriorCap_subset_midEdgeStripBoundary {width height : ℕ}
    {endEdge : HoneycombEdge} (endEdgeRight : IsRightBoundaryEdge width height endEdge) :
    rightExteriorCap width height endEdge ⊆ midEdgeStripBoundary width height := by
  apply Set.union_subset
  · exact upperFacetSegment_subset_midEdgeStripBoundary
      (rightBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeRight)
      (upperLeftCarrierCorner_mem width height)
      (rightBoundaryMidpoint_on_upperFacet endEdgeRight)
      (upperLeftCarrierCorner_upperFacet width height)
  apply Set.union_subset
  · exact leftFacetSegment_subset_midEdgeStripBoundary
      (upperLeftCarrierCorner_mem width height)
      (lowerLeftCarrierCorner_mem width height)
      (upperLeftCarrierCorner_leftFacet width height)
      (lowerLeftCarrierCorner_leftFacet height)
  · exact lowerFacetSegment_subset_midEdgeStripBoundary
      (lowerLeftCarrierCorner_mem width height)
      (distinguishedStartMidpoint_mem_midEdgeStripCarrier width height)
      (lowerLeftCarrierCorner_lowerFacet height)
      distinguishedStartMidpoint_on_lowerFacet


theorem topExteriorCap_subset_midEdgeStripBoundary {width height : ℕ}
    {endEdge : HoneycombEdge} (endEdgeTop : IsTopBoundaryEdge width height endEdge) :
    topExteriorCap height endEdge ⊆ midEdgeStripBoundary width height := by
  apply Set.union_subset
  · exact leftFacetSegment_subset_midEdgeStripBoundary
      (topBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeTop)
      (lowerLeftCarrierCorner_mem width height)
      (topBoundaryMidpoint_on_leftFacet endEdgeTop)
      (lowerLeftCarrierCorner_leftFacet height)
  · exact lowerFacetSegment_subset_midEdgeStripBoundary
      (lowerLeftCarrierCorner_mem width height)
      (distinguishedStartMidpoint_mem_midEdgeStripCarrier width height)
      (lowerLeftCarrierCorner_lowerFacet height)
      distinguishedStartMidpoint_on_lowerFacet


theorem bottomExteriorCap_subset_midEdgeStripBoundary {width height : ℕ}
    {endEdge : HoneycombEdge}
    (endEdgeBottom : IsBottomBoundaryEdge width height endEdge) :
    bottomExteriorCap height endEdge ⊆ midEdgeStripBoundary width height := by
  apply Set.union_subset
  · exact bottomFacetSegment_subset_midEdgeStripBoundary
      (bottomBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeBottom)
      (lowerRightCarrierCorner_mem width height)
      (bottomBoundaryMidpoint_on_bottomFacet endEdgeBottom)
      (lowerRightCarrierCorner_bottomFacet height)
  · exact lowerFacetSegment_subset_midEdgeStripBoundary
      (lowerRightCarrierCorner_mem width height)
      (distinguishedStartMidpoint_mem_midEdgeStripCarrier width height)
      (lowerRightCarrierCorner_lowerFacet height)
      distinguishedStartMidpoint_on_lowerFacet


theorem exteriorCap_disjoint_midEdgeStripInterior {width height : ℕ}
    {cap : Set (ℝ × ℝ)} (capBoundary : cap ⊆ midEdgeStripBoundary width height) :
    Disjoint cap (midEdgeStripInterior width height) := by
  rw [Set.disjoint_left]
  intro point pointCap pointInterior
  exact (capBoundary pointCap).2 pointInterior


noncomputable def walkArcPoint {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (index : Fin (n + 3)) : ℝ × ℝ :=
  if index_zero : index.1 = 0 then
    scaledEdgeMidpoint startEdge
  else if index_last : index.1 = n + 2 then
    scaledEdgeMidpoint (walk.endEdge startEdge)
  else
    scaledVertexEmbedding
      (vertexAtFrom (walk.startVertex startEdge) walk.directions
        ⟨index.1 - 1, by omega⟩)


@[simp]
theorem walkArcPoint_zero {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    walkArcPoint startEdge walk 0 = scaledEdgeMidpoint startEdge := by
  simp [walkArcPoint]


@[simp]
theorem walkArcPoint_visitedVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (index : Fin (n + 1)) :
    walkArcPoint startEdge walk index.castSucc.succ =
      scaledVertexEmbedding
        (vertexAtFrom (walk.startVertex startEdge) walk.directions index) := by
  unfold walkArcPoint
  split <;> rename_i index_zero
  · simp only [Fin.val_succ, Fin.val_castSucc] at index_zero
    omega
  split <;> rename_i index_last
  · simp only [Fin.val_succ, Fin.val_castSucc] at index_last
    omega
  · congr 2


@[simp]
theorem walkArcPoint_last {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    walkArcPoint startEdge walk (Fin.last (n + 2)) =
      scaledEdgeMidpoint (walk.endEdge startEdge) := by
  simp [walkArcPoint]


theorem scaledVertexEmbedding_injective : Function.Injective scaledVertexEmbedding := by
  rintro ⟨leftX, leftY, leftSide⟩ ⟨rightX, rightY, rightSide⟩ verticesEqual
  have xEqual := congrArg Prod.fst verticesEqual
  have yEqual := congrArg Prod.snd verticesEqual
  cases leftSide <;> cases rightSide <;>
    norm_num [scaledVertexEmbedding, boolInt] at xEqual yEqual ⊢ <;>
    norm_cast at xEqual yEqual <;> omega


theorem scaledVertexEmbedding_trueEndpoint (edge : HoneycombEdge) :
    scaledVertexEmbedding edge.trueEndpoint =
      scaledVertexEmbedding edge.falseEndpoint + scaledEdgeVector edge.direction := by
  rcases edge with ⟨x, y, direction⟩
  fin_cases direction <;>
    norm_num [scaledVertexEmbedding, scaledEdgeVector, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, step] <;> ring


theorem scaledEdgeMidpoint_eq_falseEndpoint_add (edge : HoneycombEdge) :
    scaledEdgeMidpoint edge =
      scaledVertexEmbedding edge.falseEndpoint + (2 : ℝ)⁻¹ • scaledEdgeVector edge.direction := by
  rw [scaledEdgeMidpoint, scaledVertexEmbedding_trueEndpoint]
  ext <;> simp <;> ring


theorem scaledEdgeMidpoint_eq_trueEndpoint_sub (edge : HoneycombEdge) :
    scaledEdgeMidpoint edge =
      scaledVertexEmbedding edge.trueEndpoint - (2 : ℝ)⁻¹ • scaledEdgeVector edge.direction := by
  rw [scaledEdgeMidpoint_eq_falseEndpoint_add, scaledVertexEmbedding_trueEndpoint]
  ext <;> simp <;> ring


private theorem int_eq_zero_of_cast_between_neg_one_one {value : ℤ}
    (lower : (-1 : ℝ) < value) (upper : (value : ℝ) < 1) : value = 0 := by
  by_contra value_ne
  have cases : value ≤ -1 ∨ 1 ≤ value := by omega
  rcases cases with value_le | value_ge
  · have cast_le : (value : ℝ) ≤ -1 := by exact_mod_cast value_le
    linarith
  · have cast_ge : (1 : ℝ) ≤ value := by exact_mod_cast value_ge
    linarith


private theorem not_int_cast_between_neg_one_zero {value : ℤ}
    (lower : (-1 : ℝ) < value) (upper : (value : ℝ) < 0) : False := by
  have value_eq := int_eq_zero_of_cast_between_neg_one_one lower (upper.trans (by norm_num))
  subst value
  norm_num at upper


private theorem not_int_cast_between_zero_one {value : ℤ}
    (lower : (0 : ℝ) < value) (upper : (value : ℝ) < 1) : False := by
  have value_eq := int_eq_zero_of_cast_between_neg_one_one ((by norm_num : (-1 : ℝ) < 0).trans lower) upper
  subst value
  norm_num at lower


private theorem not_weight_eq_int_cast {weight : ℝ} {value : ℤ}
    (weight_pos : 0 < weight) (weight_lt : weight < 1)
    (weight_eq : weight = value) : False := by
  apply not_int_cast_between_zero_one (value := value)
  · rw [← weight_eq]
    exact weight_pos
  · rw [← weight_eq]
    exact weight_lt


theorem openSegments_disjoint_of_edges_ne {leftEdge rightEdge : HoneycombEdge}
    (edges_ne : leftEdge ≠ rightEdge) :
    Disjoint
      (openSegment ℝ (scaledVertexEmbedding leftEdge.falseEndpoint)
        (scaledVertexEmbedding leftEdge.trueEndpoint))
      (openSegment ℝ (scaledVertexEmbedding rightEdge.falseEndpoint)
        (scaledVertexEmbedding rightEdge.trueEndpoint)) := by
  rw [Set.disjoint_left]
  intro point pointLeft pointRight
  rw [openSegment_eq_image] at pointLeft pointRight
  rcases pointLeft with ⟨leftWeight, leftWeightMem, rfl⟩
  rcases pointRight with ⟨rightWeight, rightWeightMem, pointsEqual⟩
  rcases leftEdge with ⟨leftX, leftY, leftDirection⟩
  rcases rightEdge with ⟨rightX, rightY, rightDirection⟩
  fin_cases leftDirection <;> fin_cases rightDirection <;>
    simp only [scaledVertexEmbedding, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, Bool.false_eq_true, ↓reduceIte, step,
      Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at pointsEqual <;>
    rcases leftWeightMem with ⟨leftWeight_pos, leftWeight_lt⟩ <;>
    rcases rightWeightMem with ⟨rightWeight_pos, rightWeight_lt⟩
  · have xEqual := congrArg Prod.fst pointsEqual
    have yEqual := congrArg Prod.snd pointsEqual
    norm_num at xEqual yEqual
    ring_nf at xEqual yEqual
    have leftX_eq : leftX = rightX := by
      have lower : (-1 : ℝ) < (leftX - rightX : ℤ) := by push_cast; nlinarith
      have upper : ((leftX - rightX : ℤ) : ℝ) < 1 := by push_cast; nlinarith
      have difference_eq := int_eq_zero_of_cast_between_neg_one_one lower upper
      omega
    have leftY_eq : leftY = rightY := by
      have lower : (-1 : ℝ) < (leftY - rightY : ℤ) := by push_cast; nlinarith
      have upper : ((leftY - rightY : ℤ) : ℝ) < 1 := by push_cast; nlinarith
      have difference_eq := int_eq_zero_of_cast_between_neg_one_one lower upper
      omega
    exact edges_ne (by simp [leftX_eq, leftY_eq])
  · have xEqual := congrArg Prod.fst pointsEqual
    norm_num at xEqual
    ring_nf at xEqual
    have lower : (-1 : ℝ) < (leftX - rightX : ℤ) := by push_cast; nlinarith
    have upper : ((leftX - rightX : ℤ) : ℝ) < 0 := by push_cast; nlinarith
    exact not_int_cast_between_neg_one_zero lower upper
  · have yEqual := congrArg Prod.snd pointsEqual
    norm_num at yEqual
    ring_nf at yEqual
    have lower : (-1 : ℝ) < (leftY - rightY : ℤ) := by push_cast; nlinarith
    have upper : ((leftY - rightY : ℤ) : ℝ) < 0 := by push_cast; nlinarith
    exact not_int_cast_between_neg_one_zero lower upper
  · have xEqual := congrArg Prod.fst pointsEqual
    norm_num at xEqual
    ring_nf at xEqual
    have lower : (0 : ℝ) < (leftX - rightX : ℤ) := by push_cast; nlinarith
    have upper : ((leftX - rightX : ℤ) : ℝ) < 1 := by push_cast; nlinarith
    exact not_int_cast_between_zero_one lower upper
  · have xEqual := congrArg Prod.fst pointsEqual
    have yEqual := congrArg Prod.snd pointsEqual
    norm_num at xEqual yEqual
    ring_nf at xEqual yEqual
    have leftX_eq : leftX = rightX := by
      have lower : (-1 : ℝ) < (leftX - rightX : ℤ) := by push_cast; nlinarith
      have upper : ((leftX - rightX : ℤ) : ℝ) < 1 := by push_cast; nlinarith
      have difference_eq := int_eq_zero_of_cast_between_neg_one_one lower upper
      omega
    have leftY_eq : leftY = rightY := by
      have lower : (-1 : ℝ) < (leftY - rightY : ℤ) := by push_cast; nlinarith
      have upper : ((leftY - rightY : ℤ) : ℝ) < 1 := by push_cast; nlinarith
      have difference_eq := int_eq_zero_of_cast_between_neg_one_one lower upper
      omega
    exact edges_ne (by simp [leftX_eq, leftY_eq])

  · have xEqual := congrArg Prod.fst pointsEqual
    norm_num at xEqual
    ring_nf at xEqual
    have lower : (0 : ℝ) < (leftX - rightX : ℤ) := by push_cast; nlinarith
    have upper : ((leftX - rightX : ℤ) : ℝ) < 1 := by push_cast; nlinarith
    exact not_int_cast_between_zero_one lower upper
  · have yEqual := congrArg Prod.snd pointsEqual
    norm_num at yEqual
    ring_nf at yEqual
    have lower : (0 : ℝ) < (leftY - rightY : ℤ) := by push_cast; nlinarith
    have upper : ((leftY - rightY : ℤ) : ℝ) < 1 := by push_cast; nlinarith
    exact not_int_cast_between_zero_one lower upper
  · have xEqual := congrArg Prod.fst pointsEqual
    norm_num at xEqual
    ring_nf at xEqual
    have lower : (-1 : ℝ) < (leftX - rightX : ℤ) := by push_cast; nlinarith
    have upper : ((leftX - rightX : ℤ) : ℝ) < 0 := by push_cast; nlinarith
    exact not_int_cast_between_neg_one_zero lower upper
  · have xEqual := congrArg Prod.fst pointsEqual
    have yEqual := congrArg Prod.snd pointsEqual
    norm_num at xEqual yEqual
    ring_nf at xEqual yEqual
    have leftX_eq : leftX = rightX := by
      have lower : (-1 : ℝ) < (leftX - rightX : ℤ) := by push_cast; nlinarith
      have upper : ((leftX - rightX : ℤ) : ℝ) < 1 := by push_cast; nlinarith
      have difference_eq := int_eq_zero_of_cast_between_neg_one_one lower upper
      omega
    have leftY_eq : leftY = rightY := by
      have lower : (-1 : ℝ) < (leftY - rightY : ℤ) := by push_cast; nlinarith
      have upper : ((leftY - rightY : ℤ) : ℝ) < 1 := by push_cast; nlinarith
      have difference_eq := int_eq_zero_of_cast_between_neg_one_one lower upper
      omega
    exact edges_ne (by simp [leftX_eq, leftY_eq])


theorem scaledEdgeMidpoint_mem_openSegment (edge : HoneycombEdge) :
    scaledEdgeMidpoint edge ∈
      openSegment ℝ (scaledVertexEmbedding edge.falseEndpoint)
        (scaledVertexEmbedding edge.trueEndpoint) := by
  rw [openSegment_eq_image]
  refine ⟨(2 : ℝ)⁻¹, by norm_num, ?_⟩
  rw [scaledEdgeMidpoint]
  norm_num


theorem scaledEdgeMidpoint_injective : Function.Injective scaledEdgeMidpoint := by
  intro leftEdge rightEdge midpointsEqual
  by_contra edges_ne
  have disjointSegments := openSegments_disjoint_of_edges_ne edges_ne
  rw [Set.disjoint_left] at disjointSegments
  exact disjointSegments (scaledEdgeMidpoint_mem_openSegment leftEdge)
    (midpointsEqual ▸ scaledEdgeMidpoint_mem_openSegment rightEdge)


theorem scaledVertexEmbedding_not_mem_openSegment (edge : HoneycombEdge)
    (vertex : HoneycombVertex) :
    scaledVertexEmbedding vertex ∉
      openSegment ℝ (scaledVertexEmbedding edge.falseEndpoint)
        (scaledVertexEmbedding edge.trueEndpoint) := by
  rw [openSegment_eq_image]
  rintro ⟨weight, weightMem, pointsEqual⟩
  rcases weightMem with ⟨weight_pos, weight_lt⟩
  rcases edge with ⟨edgeX, edgeY, direction⟩
  rcases vertex with ⟨vertexX, vertexY, side⟩
  fin_cases direction <;> cases side
  · have coordinateEqual := congrArg Prod.fst pointsEqual
    norm_num [scaledVertexEmbedding, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, step] at coordinateEqual
    ring_nf at coordinateEqual
    apply not_weight_eq_int_cast weight_pos weight_lt
      (value := 3 * (vertexX - edgeX))
    push_cast
    linarith

  · have coordinateEqual := congrArg Prod.fst pointsEqual
    norm_num [scaledVertexEmbedding, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, step] at coordinateEqual
    ring_nf at coordinateEqual
    apply not_weight_eq_int_cast weight_pos weight_lt
      (value := 3 * (vertexX - edgeX) + 1)
    push_cast
    linarith

  · have coordinateEqual := congrArg Prod.snd pointsEqual
    norm_num [scaledVertexEmbedding, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, step] at coordinateEqual
    ring_nf at coordinateEqual
    apply not_weight_eq_int_cast weight_pos weight_lt
      (value := 3 * (vertexY - edgeY))
    push_cast
    linarith
  · have coordinateEqual := congrArg Prod.snd pointsEqual
    norm_num [scaledVertexEmbedding, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, step] at coordinateEqual
    ring_nf at coordinateEqual
    apply not_weight_eq_int_cast weight_pos weight_lt
      (value := 3 * (vertexY - edgeY) + 1)
    push_cast
    linarith
  · have coordinateEqual := congrArg Prod.fst pointsEqual
    norm_num [scaledVertexEmbedding, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, step] at coordinateEqual
    ring_nf at coordinateEqual
    apply not_weight_eq_int_cast weight_pos weight_lt
      (value := 3 * (vertexX - edgeX))
    push_cast
    linarith
  · have coordinateEqual := congrArg Prod.fst pointsEqual
    norm_num [scaledVertexEmbedding, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, boolInt, step] at coordinateEqual
    ring_nf at coordinateEqual
    apply not_weight_eq_int_cast weight_pos weight_lt
      (value := 3 * (vertexX - edgeX) + 1)
    push_cast
    linarith


theorem segment_intersection_of_edges_ne {leftEdge rightEdge : HoneycombEdge}
    (edges_ne : leftEdge ≠ rightEdge) {point : ℝ × ℝ}
    (pointLeft : point ∈
      segment ℝ (scaledVertexEmbedding leftEdge.falseEndpoint)
        (scaledVertexEmbedding leftEdge.trueEndpoint))
    (pointRight : point ∈
      segment ℝ (scaledVertexEmbedding rightEdge.falseEndpoint)
        (scaledVertexEmbedding rightEdge.trueEndpoint)) :
    ∃ leftAtTrue rightAtTrue : Bool,
      leftEdge.endpoint leftAtTrue = rightEdge.endpoint rightAtTrue ∧
        point = scaledVertexEmbedding (leftEdge.endpoint leftAtTrue) := by
  rw [← insert_endpoints_openSegment] at pointLeft pointRight
  simp only [Set.mem_insert_iff] at pointLeft pointRight
  rcases pointLeft with pointLeftFalse | pointLeftTrue | pointLeftOpen
  · rcases pointRight with pointRightFalse | pointRightTrue | pointRightOpen
    · refine ⟨false, false, ?_, ?_⟩
      · apply scaledVertexEmbedding_injective
        exact pointLeftFalse.symm.trans pointRightFalse
      · simpa [HoneycombEdge.endpoint] using pointLeftFalse
    · refine ⟨false, true, ?_, ?_⟩
      · apply scaledVertexEmbedding_injective
        exact pointLeftFalse.symm.trans pointRightTrue
      · simpa [HoneycombEdge.endpoint] using pointLeftFalse
    · exfalso
      rw [pointLeftFalse] at pointRightOpen
      exact scaledVertexEmbedding_not_mem_openSegment rightEdge leftEdge.falseEndpoint
        pointRightOpen
  · rcases pointRight with pointRightFalse | pointRightTrue | pointRightOpen
    · refine ⟨true, false, ?_, ?_⟩
      · apply scaledVertexEmbedding_injective
        exact pointLeftTrue.symm.trans pointRightFalse
      · simpa [HoneycombEdge.endpoint] using pointLeftTrue
    · refine ⟨true, true, ?_, ?_⟩
      · apply scaledVertexEmbedding_injective
        exact pointLeftTrue.symm.trans pointRightTrue
      · simpa [HoneycombEdge.endpoint] using pointLeftTrue
    · exfalso
      rw [pointLeftTrue] at pointRightOpen
      exact scaledVertexEmbedding_not_mem_openSegment rightEdge leftEdge.trueEndpoint
        pointRightOpen
  · rcases pointRight with pointRightFalse | pointRightTrue | pointRightOpen
    · exfalso
      rw [pointRightFalse] at pointLeftOpen
      exact scaledVertexEmbedding_not_mem_openSegment leftEdge rightEdge.falseEndpoint
        pointLeftOpen
    · exfalso
      rw [pointRightTrue] at pointLeftOpen
      exact scaledVertexEmbedding_not_mem_openSegment leftEdge rightEdge.trueEndpoint
        pointLeftOpen
    · exfalso
      have disjointSegments := openSegments_disjoint_of_edges_ne edges_ne
      rw [Set.disjoint_left] at disjointSegments
      exact disjointSegments pointLeftOpen pointRightOpen


@[simp]
theorem incidentEdge_endpoint_not_side (vertex : HoneycombVertex) (direction : Fin 3) :
    (incidentEdge vertex direction).endpoint (!vertex.side) = step vertex direction := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [HoneycombEdge.endpoint, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, incidentEdge, step]


@[simp]
theorem edge_endpoint_at_endpoint_side (edge : HoneycombEdge) (atTrueEndpoint : Bool) :
    edge.endpoint (edge.endpoint atTrueEndpoint).side = edge.endpoint atTrueEndpoint := by
  rcases edge with ⟨x, y, direction⟩
  fin_cases direction <;> cases atTrueEndpoint <;>
    simp [HoneycombEdge.endpoint, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, step]


def walkInternalEdge {n : ℕ} (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n)
    (index : Fin n) : HoneycombEdge :=
  incidentEdge
    (vertexAtFrom (walk.startVertex startEdge) walk.directions index.castSucc)
    (walk.directions index)


@[simp]
theorem walkInternalEdge_direction {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (index : Fin n) :
    (walkInternalEdge startEdge walk index).direction = walk.directions index := by
  simp [walkInternalEdge]


theorem walkInternalEdge_start_endpoint {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (index : Fin n) :
    (walkInternalEdge startEdge walk index).endpoint
        (vertexAtFrom (walk.startVertex startEdge) walk.directions index.castSucc).side =
      vertexAtFrom (walk.startVertex startEdge) walk.directions index.castSucc := by
  exact incidentEdge_endpoint_at_vertex_side _ _


theorem walkInternalEdge_end_endpoint {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (index : Fin n) :
    (walkInternalEdge startEdge walk index).endpoint
        (!(vertexAtFrom (walk.startVertex startEdge) walk.directions index.castSucc).side) =
      vertexAtFrom (walk.startVertex startEdge) walk.directions index.succ := by
  rw [walkInternalEdge, incidentEdge_endpoint_not_side, vertexAtFrom_succ]


inductive WalkSupportingEdgeIndex (n : ℕ) where
  | start
  | internal (index : Fin n)
  | finish
deriving DecidableEq, Fintype


def walkArcSupportingEdge {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (index : Fin (n + 2)) : HoneycombEdge :=
  if index_zero : index.1 = 0 then
    startEdge
  else if index_last : index.1 = n + 1 then
    walk.endEdge startEdge
  else
    walkInternalEdge startEdge walk ⟨index.1 - 1, by omega⟩


def walkArcSupportingIndex {n : ℕ} (index : Fin (n + 2)) :
    WalkSupportingEdgeIndex n :=
  if index_zero : index.1 = 0 then
    .start
  else if index_last : index.1 = n + 1 then
    .finish
  else
    .internal ⟨index.1 - 1, by omega⟩


def walkSupportingEdgeIndexValue {n : ℕ} : WalkSupportingEdgeIndex n → ℕ
  | .start => 0
  | .internal index => index.1 + 1
  | .finish => n + 1


@[simp]
theorem walkArcSupportingIndex_value {n : ℕ} (index : Fin (n + 2)) :
    walkSupportingEdgeIndexValue (walkArcSupportingIndex index) = index.1 := by
  unfold walkArcSupportingIndex
  split <;> rename_i index_zero
  · simpa [walkSupportingEdgeIndexValue] using index_zero.symm
  split <;> rename_i index_last
  · simpa [walkSupportingEdgeIndexValue] using index_last.symm
  · simp [walkSupportingEdgeIndexValue]
    omega


theorem walkArcSupportingIndex_injective {n : ℕ} :
    Function.Injective (walkArcSupportingIndex : Fin (n + 2) → WalkSupportingEdgeIndex n) := by
  intro left right indicesEqual
  apply Fin.ext
  rw [← walkArcSupportingIndex_value left, indicesEqual, walkArcSupportingIndex_value]


noncomputable def walkArcSegment {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (index : Fin (n + 2)) : Set (ℝ × ℝ) :=
  segment ℝ (walkArcPoint startEdge walk index.castSucc)
    (walkArcPoint startEdge walk index.succ)


noncomputable def supportingEdgeSegment (edge : HoneycombEdge) : Set (ℝ × ℝ) :=
  segment ℝ (scaledVertexEmbedding edge.falseEndpoint)
    (scaledVertexEmbedding edge.trueEndpoint)


theorem scaledEndpoint_mem_supportingEdgeSegment (edge : HoneycombEdge) (atTrue : Bool) :
    scaledVertexEmbedding (edge.endpoint atTrue) ∈ supportingEdgeSegment edge := by
  cases atTrue
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _


theorem scaledEdgeMidpoint_mem_supportingEdgeSegment (edge : HoneycombEdge) :
    scaledEdgeMidpoint edge ∈ supportingEdgeSegment edge :=
  openSegment_subset_segment ℝ _ _ (scaledEdgeMidpoint_mem_openSegment edge)


theorem scaledEdgeEndpoints_ne (edge : HoneycombEdge) :
    scaledVertexEmbedding edge.falseEndpoint ≠
      scaledVertexEmbedding edge.trueEndpoint := by
  intro endpointsEqual
  have verticesEqual := scaledVertexEmbedding_injective endpointsEqual
  rcases edge with ⟨x, y, direction⟩
  fin_cases direction <;>
    simp [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step] at verticesEqual


theorem scaledEdgeMidpoint_eq_midpoint (edge : HoneycombEdge) :
    scaledEdgeMidpoint edge = midpoint ℝ
      (scaledVertexEmbedding edge.falseEndpoint)
      (scaledVertexEmbedding edge.trueEndpoint) := by
  simp [scaledEdgeMidpoint, midpoint_eq_smul_add, invOf_eq_inv]


theorem scaledFalseEndpoint_not_mem_midpoint_trueSegment (edge : HoneycombEdge) :
    scaledVertexEmbedding edge.falseEndpoint ∉
      segment ℝ (scaledEdgeMidpoint edge)
        (scaledVertexEmbedding edge.trueEndpoint) := by
  intro endpointMem
  have strictlyBetween := sbtw_midpoint_of_ne ℝ (scaledEdgeEndpoints_ne edge)
  apply strictlyBetween.not_swap_left
  rw [scaledEdgeMidpoint_eq_midpoint] at endpointMem
  exact mem_segment_iff_wbtw.mp endpointMem


theorem scaledTrueEndpoint_not_mem_falseMidpointSegment (edge : HoneycombEdge) :
    scaledVertexEmbedding edge.trueEndpoint ∉
      segment ℝ (scaledVertexEmbedding edge.falseEndpoint)
        (scaledEdgeMidpoint edge) := by
  intro endpointMem
  have strictlyBetween := sbtw_midpoint_of_ne ℝ (scaledEdgeEndpoints_ne edge)
  apply strictlyBetween.not_swap_right
  rw [scaledEdgeMidpoint_eq_midpoint] at endpointMem
  exact mem_segment_iff_wbtw.mp endpointMem


theorem scaledUnusedEndpoint_not_mem_halfSegment (edge : HoneycombEdge)
    (atTrueEndpoint : Bool) :
    scaledVertexEmbedding (edge.endpoint (!atTrueEndpoint)) ∉
      segment ℝ (scaledEdgeMidpoint edge)
        (scaledVertexEmbedding (edge.endpoint atTrueEndpoint)) := by
  cases atTrueEndpoint
  · rw [segment_symm]
    exact scaledTrueEndpoint_not_mem_falseMidpointSegment edge
  · exact scaledFalseEndpoint_not_mem_midpoint_trueSegment edge


theorem scaledEdgeMidpoint_ne_scaledVertexEmbedding (edge : HoneycombEdge)
    (vertex : HoneycombVertex) :
    scaledEdgeMidpoint edge ≠ scaledVertexEmbedding vertex := by
  intro pointsEqual
  have midpointMem := scaledEdgeMidpoint_mem_openSegment edge
  rw [pointsEqual] at midpointMem
  exact scaledVertexEmbedding_not_mem_openSegment edge vertex midpointMem


theorem walkArcPoint_injective {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk) :
    Function.Injective (walkArcPoint startEdge walk) := by
  let vertexAt := vertexAtFrom (walk.startVertex startEdge) walk.directions
  have vertexInjective : Function.Injective vertexAt :=
    (injective_vertexAtFrom_iff (walk.startVertex startEdge) walk.directions).mpr
      ((isSelfAvoiding_iff_injective walk.directions).mp walkValid.1)
  intro left right pointsEqual
  by_cases left_zero : left.1 = 0
  · have left_eq : left = 0 := Fin.ext left_zero
    subst left
    rw [walkArcPoint_zero] at pointsEqual
    by_cases right_zero : right.1 = 0
    · exact Fin.ext right_zero.symm
    by_cases right_last : right.1 = n + 2
    · have right_eq : right = Fin.last (n + 2) := Fin.ext right_last
      subst right
      rw [walkArcPoint_last] at pointsEqual
      exact (walkValid.2.2.2 (scaledEdgeMidpoint_injective pointsEqual).symm).elim
    · let rightVisited : Fin (n + 1) := ⟨right.1 - 1, by omega⟩
      have right_eq : right = rightVisited.castSucc.succ := by
        apply Fin.ext
        simp [rightVisited]
        omega
      rw [right_eq, walkArcPoint_visitedVertex] at pointsEqual
      exact (scaledEdgeMidpoint_ne_scaledVertexEmbedding startEdge _ pointsEqual).elim
  by_cases left_last : left.1 = n + 2
  · have left_eq : left = Fin.last (n + 2) := Fin.ext left_last
    subst left
    rw [walkArcPoint_last] at pointsEqual
    by_cases right_zero : right.1 = 0
    · have right_eq : right = 0 := Fin.ext right_zero
      subst right
      rw [walkArcPoint_zero] at pointsEqual
      exact (walkValid.2.2.2 (scaledEdgeMidpoint_injective pointsEqual)).elim
    by_cases right_last : right.1 = n + 2
    · exact Fin.ext right_last.symm
    · let rightVisited : Fin (n + 1) := ⟨right.1 - 1, by omega⟩
      have right_eq : right = rightVisited.castSucc.succ := by
        apply Fin.ext
        simp [rightVisited]
        omega
      rw [right_eq, walkArcPoint_visitedVertex] at pointsEqual
      exact (scaledEdgeMidpoint_ne_scaledVertexEmbedding (walk.endEdge startEdge) _
        pointsEqual).elim
  · let leftVisited : Fin (n + 1) := ⟨left.1 - 1, by omega⟩
    have left_eq : left = leftVisited.castSucc.succ := by
      apply Fin.ext
      simp [leftVisited]
      omega
    rw [left_eq, walkArcPoint_visitedVertex] at pointsEqual
    by_cases right_zero : right.1 = 0
    · have right_eq : right = 0 := Fin.ext right_zero
      subst right
      rw [walkArcPoint_zero] at pointsEqual
      exact (scaledEdgeMidpoint_ne_scaledVertexEmbedding startEdge _ pointsEqual.symm).elim
    by_cases right_last : right.1 = n + 2
    · have right_eq : right = Fin.last (n + 2) := Fin.ext right_last
      subst right
      rw [walkArcPoint_last] at pointsEqual
      exact (scaledEdgeMidpoint_ne_scaledVertexEmbedding (walk.endEdge startEdge) _
        pointsEqual.symm).elim
    · let rightVisited : Fin (n + 1) := ⟨right.1 - 1, by omega⟩
      have right_eq : right = rightVisited.castSucc.succ := by
        apply Fin.ext
        simp [rightVisited]
        omega
      rw [right_eq, walkArcPoint_visitedVertex] at pointsEqual
      have visitedEqual := vertexInjective
        (scaledVertexEmbedding_injective pointsEqual)
      apply Fin.ext
      have valuesEqual := congrArg Fin.val visitedEqual
      dsimp [leftVisited, rightVisited] at valuesEqual
      omega


theorem walkArcSegment_endpoints_mem_supportingEdge {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (index : Fin (n + 2)) :
    walkArcPoint startEdge walk index.castSucc ∈
        supportingEdgeSegment (walkArcSupportingEdge startEdge walk index) ∧
      walkArcPoint startEdge walk index.succ ∈
        supportingEdgeSegment (walkArcSupportingEdge startEdge walk index) := by
  by_cases index_zero : index.1 = 0
  · have index_eq : index = 0 := Fin.ext index_zero
    subst index
    simp only [walkArcSupportingEdge, Fin.val_zero, ↓reduceDIte]
    constructor
    · exact scaledEdgeMidpoint_mem_supportingEdgeSegment startEdge
    · let firstVertex : Fin (n + 1) := ⟨0, by omega⟩
      have point_eq : walkArcPoint startEdge walk (0 : Fin (n + 2)).succ =
          scaledVertexEmbedding (walk.startVertex startEdge) := by
        simpa [firstVertex, vertexAtFrom] using
          walkArcPoint_visitedVertex startEdge walk firstVertex
      rw [point_eq]
      rw [MidEdgeWalkData.startVertex]
      exact scaledEndpoint_mem_supportingEdgeSegment startEdge walk.startAtTrueEndpoint
  · by_cases index_last : index.1 = n + 1
    · have supporting_eq : walkArcSupportingEdge startEdge walk index =
          walk.endEdge startEdge := by
        simp [walkArcSupportingEdge, index_last]
      rw [supporting_eq]
      have index_eq : index = Fin.last (n + 1) := Fin.ext (by simp [index_last])
      subst index
      constructor
      · have point_eq : walkArcPoint startEdge walk (Fin.last (n + 1)).castSucc =
            scaledVertexEmbedding (walk.endVertex startEdge) := by
          rw [endVertex_eq_vertexAtFrom_last]
          have arcIndex_eq : (Fin.last (n + 1)).castSucc =
              (Fin.last n).castSucc.succ := Fin.ext rfl
          rw [arcIndex_eq, walkArcPoint_visitedVertex]
        rw [point_eq, walk_endVertex_eq_endEdge_endpoint]
        exact scaledEndpoint_mem_supportingEdgeSegment (walk.endEdge startEdge)
          (walk.endVertex startEdge).side
      · have point_eq : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
        rw [point_eq, walkArcPoint_last]
        exact scaledEdgeMidpoint_mem_supportingEdgeSegment (walk.endEdge startEdge)
    · let internalIndex : Fin n := ⟨index.1 - 1, by omega⟩
      have supporting_eq : walkArcSupportingEdge startEdge walk index =
          walkInternalEdge startEdge walk internalIndex := by
        simp [walkArcSupportingEdge, index_zero, index_last, internalIndex]
      rw [supporting_eq]
      constructor
      · have point_eq : walkArcPoint startEdge walk index.castSucc =
            scaledVertexEmbedding
              (vertexAtFrom (walk.startVertex startEdge) walk.directions
                internalIndex.castSucc) := by
          have arcIndex_eq : index.castSucc =
              internalIndex.castSucc.castSucc.succ := by
            apply Fin.ext
            simp only [Fin.val_castSucc, Fin.val_succ]
            dsimp [internalIndex]
            omega
          rw [arcIndex_eq, walkArcPoint_visitedVertex]
        rw [point_eq, ← walkInternalEdge_start_endpoint startEdge walk internalIndex]
        exact scaledEndpoint_mem_supportingEdgeSegment
          (walkInternalEdge startEdge walk internalIndex)
          (vertexAtFrom (walk.startVertex startEdge) walk.directions
            internalIndex.castSucc).side
      · have point_eq : walkArcPoint startEdge walk index.succ =
            scaledVertexEmbedding
              (vertexAtFrom (walk.startVertex startEdge) walk.directions
                internalIndex.succ) := by
          have arcIndex_eq : index.succ = internalIndex.succ.castSucc.succ := by
            apply Fin.ext
            simp only [Fin.val_succ, Fin.val_castSucc]
            dsimp [internalIndex]
            omega
          rw [arcIndex_eq, walkArcPoint_visitedVertex]
        rw [point_eq, ← walkInternalEdge_end_endpoint startEdge walk internalIndex]
        exact scaledEndpoint_mem_supportingEdgeSegment
          (walkInternalEdge startEdge walk internalIndex)
          (!(vertexAtFrom (walk.startVertex startEdge) walk.directions
            internalIndex.castSucc).side)


theorem walkArcSegment_subset_supportingEdge {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (index : Fin (n + 2)) :
    walkArcSegment startEdge walk index ⊆
      supportingEdgeSegment (walkArcSupportingEdge startEdge walk index) := by
  exact (convex_segment _ _).segment_subset
    (walkArcSegment_endpoints_mem_supportingEdge startEdge walk index).1
    (walkArcSegment_endpoints_mem_supportingEdge startEdge walk index).2


theorem vertex_eq_endpoint_of_scaled_mem_supportingEdgeSegment (edge : HoneycombEdge)
    (vertex : HoneycombVertex)
    (vertexMem : scaledVertexEmbedding vertex ∈ supportingEdgeSegment edge) :
    ∃ atTrueEndpoint : Bool, vertex = edge.endpoint atTrueEndpoint := by
  rw [supportingEdgeSegment, ← insert_endpoints_openSegment] at vertexMem
  simp only [Set.mem_insert_iff] at vertexMem
  rcases vertexMem with vertexFalse | vertexTrue | vertexOpen
  · exact ⟨false, scaledVertexEmbedding_injective vertexFalse⟩
  · exact ⟨true, scaledVertexEmbedding_injective vertexTrue⟩
  · exact (scaledVertexEmbedding_not_mem_openSegment edge vertex vertexOpen).elim


theorem vertex_eq_endpoint_of_scaled_mem_halfSegment (edge : HoneycombEdge)
    (atTrueEndpoint : Bool) (vertex : HoneycombVertex)
    (vertexMem : scaledVertexEmbedding vertex ∈
      segment ℝ (scaledEdgeMidpoint edge)
        (scaledVertexEmbedding (edge.endpoint atTrueEndpoint))) :
    vertex = edge.endpoint atTrueEndpoint := by
  have halfSubset :
      segment ℝ (scaledEdgeMidpoint edge)
          (scaledVertexEmbedding (edge.endpoint atTrueEndpoint)) ⊆
        supportingEdgeSegment edge :=
    (convex_segment _ _).segment_subset
      (scaledEdgeMidpoint_mem_supportingEdgeSegment edge)
      (scaledEndpoint_mem_supportingEdgeSegment edge atTrueEndpoint)
  obtain ⟨endpoint, vertex_eq⟩ :=
    vertex_eq_endpoint_of_scaled_mem_supportingEdgeSegment edge vertex
      (halfSubset vertexMem)
  by_cases endpoint_eq : endpoint = atTrueEndpoint
  · simpa [endpoint_eq] using vertex_eq
  · have endpoint_eq_not : endpoint = !atTrueEndpoint := by
      cases endpoint <;> cases atTrueEndpoint <;> simp_all
    exfalso
    apply scaledUnusedEndpoint_not_mem_halfSegment edge atTrueEndpoint
    rwa [vertex_eq, endpoint_eq_not] at vertexMem


theorem scaledVertex_mem_walkArcSegment_eq_endpoint {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (index : Fin (n + 2))
    (vertex : HoneycombVertex)
    (vertexMem : scaledVertexEmbedding vertex ∈ walkArcSegment startEdge walk index) :
    scaledVertexEmbedding vertex = walkArcPoint startEdge walk index.castSucc ∨
      scaledVertexEmbedding vertex = walkArcPoint startEdge walk index.succ := by
  by_cases index_zero : index.1 = 0
  · have index_eq : index = 0 := Fin.ext index_zero
    subst index
    let firstVisited : Fin (n + 1) := ⟨0, by omega⟩
    have firstPoint : walkArcPoint startEdge walk (0 : Fin (n + 2)).succ =
        scaledVertexEmbedding (walk.startVertex startEdge) := by
      simpa [firstVisited, vertexAtFrom] using
        walkArcPoint_visitedVertex startEdge walk firstVisited
    have zeroPoint : walkArcPoint startEdge walk (0 : Fin (n + 2)).castSucc =
        scaledEdgeMidpoint startEdge := by
      have arcIndex_eq : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := by
        apply Fin.ext
        simp
      rw [arcIndex_eq, walkArcPoint_zero]
    have halfMem : scaledVertexEmbedding vertex ∈
        segment ℝ (scaledEdgeMidpoint startEdge)
          (scaledVertexEmbedding (startEdge.endpoint walk.startAtTrueEndpoint)) := by
      rw [walkArcSegment, zeroPoint, firstPoint] at vertexMem
      simpa [MidEdgeWalkData.startVertex] using vertexMem
    have vertex_eq := vertex_eq_endpoint_of_scaled_mem_halfSegment
      startEdge walk.startAtTrueEndpoint vertex halfMem
    right
    rw [firstPoint, vertex_eq, MidEdgeWalkData.startVertex]
  · by_cases index_last : index.1 = n + 1
    · have index_eq : index = Fin.last (n + 1) := Fin.ext index_last
      subst index
      let lastVisited : Fin (n + 1) := Fin.last n
      have leftPoint : walkArcPoint startEdge walk (Fin.last (n + 1)).castSucc =
          scaledVertexEmbedding (walk.endVertex startEdge) := by
        have arcIndex_eq : (Fin.last (n + 1)).castSucc = lastVisited.castSucc.succ := by
          apply Fin.ext
          simp [lastVisited]
        rw [arcIndex_eq, walkArcPoint_visitedVertex]
        exact congrArg scaledVertexEmbedding
          (endVertex_eq_vertexAtFrom_last startEdge walk).symm
      have rightPoint : walkArcPoint startEdge walk (Fin.last (n + 1)).succ =
          scaledEdgeMidpoint (walk.endEdge startEdge) := by
        have arcIndex_eq : (Fin.last (n + 1)).succ = Fin.last (n + 2) := by
          apply Fin.ext
          simp
        rw [arcIndex_eq, walkArcPoint_last]
      have halfMem : scaledVertexEmbedding vertex ∈
          segment ℝ (scaledEdgeMidpoint (walk.endEdge startEdge))
            (scaledVertexEmbedding
              ((walk.endEdge startEdge).endpoint (walk.endVertex startEdge).side)) := by
        rw [← walk_endVertex_eq_endEdge_endpoint startEdge walk, segment_symm]
        simpa [walkArcSegment, leftPoint, rightPoint] using vertexMem
      have vertex_eq := vertex_eq_endpoint_of_scaled_mem_halfSegment
        (walk.endEdge startEdge) (walk.endVertex startEdge).side vertex halfMem
      left
      rw [leftPoint, vertex_eq, ← walk_endVertex_eq_endEdge_endpoint startEdge walk]
    · let internalIndex : Fin n := ⟨index.1 - 1, by omega⟩
      have leftIndex_eq : index.castSucc = internalIndex.castSucc.castSucc.succ := by
        apply Fin.ext
        simp [internalIndex]
        omega
      have rightIndex_eq : index.succ = internalIndex.succ.castSucc.succ := by
        apply Fin.ext
        simp [internalIndex]
        omega
      have leftPoint : walkArcPoint startEdge walk index.castSucc =
          scaledVertexEmbedding
            (vertexAtFrom (walk.startVertex startEdge) walk.directions
              internalIndex.castSucc) := by
        rw [leftIndex_eq, walkArcPoint_visitedVertex]
      have rightPoint : walkArcPoint startEdge walk index.succ =
          scaledVertexEmbedding
            (vertexAtFrom (walk.startVertex startEdge) walk.directions
              internalIndex.succ) := by
        rw [rightIndex_eq, walkArcPoint_visitedVertex]
      have supportMem : scaledVertexEmbedding vertex ∈
          supportingEdgeSegment (walkInternalEdge startEdge walk internalIndex) := by
        have := walkArcSegment_subset_supportingEdge startEdge walk index vertexMem
        simpa [walkArcSupportingEdge, index_zero, index_last, internalIndex] using this
      obtain ⟨atTrueEndpoint, vertex_eq⟩ :=
        vertex_eq_endpoint_of_scaled_mem_supportingEdgeSegment
          (walkInternalEdge startEdge walk internalIndex) vertex supportMem
      by_cases endpoint_eq : atTrueEndpoint =
          (vertexAtFrom (walk.startVertex startEdge) walk.directions
            internalIndex.castSucc).side
      · left
        rw [leftPoint, vertex_eq, endpoint_eq,
          walkInternalEdge_start_endpoint startEdge walk internalIndex]
      · have endpoint_eq_not : atTrueEndpoint =
            !(vertexAtFrom (walk.startVertex startEdge) walk.directions
              internalIndex.castSucc).side := Bool.eq_not_of_ne endpoint_eq
        right
        rw [rightPoint, vertex_eq, endpoint_eq_not,
          walkInternalEdge_end_endpoint startEdge walk internalIndex]


theorem walkInternalEdge_injective {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (selfAvoiding : IsSelfAvoiding walk.directions) :
    Function.Injective (walkInternalEdge startEdge walk) := by
  let vertexAt := vertexAtFrom (walk.startVertex startEdge) walk.directions
  have vertexInjective : Function.Injective vertexAt :=
    (injective_vertexAtFrom_iff (walk.startVertex startEdge) walk.directions).mpr
      ((isSelfAvoiding_iff_injective walk.directions).mp selfAvoiding)
  intro left right edgesEqual
  by_cases sidesEqual : (vertexAt left.castSucc).side = (vertexAt right.castSucc).side
  · apply Fin.castSucc_injective
    apply vertexInjective
    calc
      vertexAt left.castSucc =
          (walkInternalEdge startEdge walk left).endpoint (vertexAt left.castSucc).side :=
        (walkInternalEdge_start_endpoint startEdge walk left).symm
      _ = (walkInternalEdge startEdge walk right).endpoint (vertexAt left.castSucc).side := by
        rw [edgesEqual]
      _ = (walkInternalEdge startEdge walk right).endpoint (vertexAt right.castSucc).side := by
        rw [sidesEqual]
      _ = vertexAt right.castSucc := walkInternalEdge_start_endpoint startEdge walk right
  · have leftSide_eq_not_right : (vertexAt left.castSucc).side = !(vertexAt right.castSucc).side := by
      cases leftSide : (vertexAt left.castSucc).side <;>
        cases rightSide : (vertexAt right.castSucc).side <;> simp_all
    have rightSide_eq_not_left : (vertexAt right.castSucc).side = !(vertexAt left.castSucc).side := by
      cases leftSide : (vertexAt left.castSucc).side <;>
        cases rightSide : (vertexAt right.castSucc).side <;> simp_all
    have left_eq_rightSucc : left.castSucc = right.succ := by
      apply vertexInjective
      calc
        vertexAt left.castSucc =
            (walkInternalEdge startEdge walk left).endpoint (vertexAt left.castSucc).side :=
          (walkInternalEdge_start_endpoint startEdge walk left).symm
        _ = (walkInternalEdge startEdge walk right).endpoint (vertexAt left.castSucc).side := by
          rw [edgesEqual]
        _ = (walkInternalEdge startEdge walk right).endpoint (!(vertexAt right.castSucc).side) := by
          rw [leftSide_eq_not_right]
        _ = vertexAt right.succ := walkInternalEdge_end_endpoint startEdge walk right
    have right_eq_leftSucc : right.castSucc = left.succ := by
      apply vertexInjective
      calc
        vertexAt right.castSucc =
            (walkInternalEdge startEdge walk right).endpoint (vertexAt right.castSucc).side :=
          (walkInternalEdge_start_endpoint startEdge walk right).symm
        _ = (walkInternalEdge startEdge walk left).endpoint (vertexAt right.castSucc).side := by
          rw [edgesEqual]
        _ = (walkInternalEdge startEdge walk left).endpoint (!(vertexAt left.castSucc).side) := by
          rw [rightSide_eq_not_left]
        _ = vertexAt left.succ := walkInternalEdge_end_endpoint startEdge walk left
    have leftValue := congrArg Fin.val left_eq_rightSucc
    have rightValue := congrArg Fin.val right_eq_leftSucc
    simp only [Fin.val_castSucc, Fin.val_succ] at leftValue rightValue
    omega


theorem walkInternalEdge_ne_startEdge {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk)
    (index : Fin n) : walkInternalEdge startEdge walk index ≠ startEdge := by
  intro edgeEqual
  let vertexAt := vertexAtFrom (walk.startVertex startEdge) walk.directions
  have vertexInjective : Function.Injective vertexAt :=
    (injective_vertexAtFrom_iff (walk.startVertex startEdge) walk.directions).mpr
      ((isSelfAvoiding_iff_injective walk.directions).mp walkValid.1)
  have startEndpoint :
      startEdge.endpoint (walk.startVertex startEdge).side = walk.startVertex startEdge := by
    unfold MidEdgeWalkData.startVertex
    exact edge_endpoint_at_endpoint_side _ _
  by_cases sidesEqual : (vertexAt index.castSucc).side = (walk.startVertex startEdge).side
  · have vertexEqual : vertexAt index.castSucc = vertexAt (0 : Fin (n + 1)) := by
      calc
        vertexAt index.castSucc =
            (walkInternalEdge startEdge walk index).endpoint (vertexAt index.castSucc).side :=
          (walkInternalEdge_start_endpoint startEdge walk index).symm
        _ = startEdge.endpoint (vertexAt index.castSucc).side := by rw [edgeEqual]
        _ = startEdge.endpoint (walk.startVertex startEdge).side := by rw [sidesEqual]
        _ = walk.startVertex startEdge := startEndpoint
        _ = vertexAt (0 : Fin (n + 1)) := by simp [vertexAt, vertexAtFrom]
    have index_zero := congrArg Fin.val (vertexInjective vertexEqual)
    simp only [Fin.val_castSucc, Fin.val_zero] at index_zero
    have directionsEqual := congrArg HoneycombEdge.direction edgeEqual
    simp only [walkInternalEdge_direction] at directionsEqual
    exact walkValid.2.1 index index_zero directionsEqual
  · have notSideEqual : (!(vertexAt index.castSucc).side) =
        (walk.startVertex startEdge).side := by
      cases vertexSide : (vertexAt index.castSucc).side <;>
        cases startSide : (walk.startVertex startEdge).side <;> simp_all
    have vertexEqual : vertexAt index.succ = vertexAt (0 : Fin (n + 1)) := by
      calc
        vertexAt index.succ =
            (walkInternalEdge startEdge walk index).endpoint (!(vertexAt index.castSucc).side) :=
          (walkInternalEdge_end_endpoint startEdge walk index).symm
        _ = startEdge.endpoint (!(vertexAt index.castSucc).side) := by rw [edgeEqual]
        _ = startEdge.endpoint (walk.startVertex startEdge).side := by rw [notSideEqual]
        _ = walk.startVertex startEdge := startEndpoint
        _ = vertexAt (0 : Fin (n + 1)) := by simp [vertexAt, vertexAtFrom]
    have impossible := congrArg Fin.val (vertexInjective vertexEqual)
    simp only [Fin.val_succ, Fin.val_zero] at impossible
    omega


theorem walkInternalEdge_ne_endEdge {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk)
    (index : Fin n) : walkInternalEdge startEdge walk index ≠ walk.endEdge startEdge := by
  intro edgeEqual
  let vertexAt := vertexAtFrom (walk.startVertex startEdge) walk.directions
  have vertexInjective : Function.Injective vertexAt :=
    (injective_vertexAtFrom_iff (walk.startVertex startEdge) walk.directions).mpr
      ((isSelfAvoiding_iff_injective walk.directions).mp walkValid.1)
  have endVertex_eq : walk.endVertex startEdge = vertexAt (Fin.last n) :=
    endVertex_eq_vertexAtFrom_last startEdge walk
  by_cases sidesEqual : (vertexAt index.castSucc).side = (walk.endVertex startEdge).side
  · have vertexEqual : vertexAt index.castSucc = vertexAt (Fin.last n) := by
      calc
        vertexAt index.castSucc =
            (walkInternalEdge startEdge walk index).endpoint (vertexAt index.castSucc).side :=
          (walkInternalEdge_start_endpoint startEdge walk index).symm
        _ = (walk.endEdge startEdge).endpoint (vertexAt index.castSucc).side := by rw [edgeEqual]
        _ = (walk.endEdge startEdge).endpoint (walk.endVertex startEdge).side := by rw [sidesEqual]
        _ = walk.endVertex startEdge := (walk_endVertex_eq_endEdge_endpoint startEdge walk).symm
        _ = vertexAt (Fin.last n) := endVertex_eq
    have impossible := congrArg Fin.val (vertexInjective vertexEqual)
    simp only [Fin.val_castSucc, Fin.val_last] at impossible
    omega
  · have notSideEqual : (!(vertexAt index.castSucc).side) =
        (walk.endVertex startEdge).side := by
      cases vertexSide : (vertexAt index.castSucc).side <;>
        cases endSide : (walk.endVertex startEdge).side <;> simp_all
    have vertexEqual : vertexAt index.succ = vertexAt (Fin.last n) := by
      calc
        vertexAt index.succ =
            (walkInternalEdge startEdge walk index).endpoint (!(vertexAt index.castSucc).side) :=
          (walkInternalEdge_end_endpoint startEdge walk index).symm
        _ = (walk.endEdge startEdge).endpoint (!(vertexAt index.castSucc).side) := by rw [edgeEqual]
        _ = (walk.endEdge startEdge).endpoint (walk.endVertex startEdge).side := by rw [notSideEqual]
        _ = walk.endVertex startEdge := (walk_endVertex_eq_endEdge_endpoint startEdge walk).symm
        _ = vertexAt (Fin.last n) := endVertex_eq
    have index_last := congrArg Fin.val (vertexInjective vertexEqual)
    simp only [Fin.val_succ, Fin.val_last] at index_last
    have directionsEqual := congrArg HoneycombEdge.direction edgeEqual
    simp only [walkInternalEdge_direction, MidEdgeWalkData.endEdge,
      incidentEdge_direction] at directionsEqual
    exact walkValid.2.2.1 index index_last directionsEqual.symm


def walkSupportingEdge {n : ℕ} (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) :
    WalkSupportingEdgeIndex n → HoneycombEdge
  | .start => startEdge
  | .internal index => walkInternalEdge startEdge walk index
  | .finish => walk.endEdge startEdge


theorem walkArcSupportingEdge_eq_walkSupportingEdge {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (index : Fin (n + 2)) :
    walkArcSupportingEdge startEdge walk index =
      walkSupportingEdge startEdge walk (walkArcSupportingIndex index) := by
  unfold walkArcSupportingEdge walkArcSupportingIndex
  split
  · rfl
  · split <;> rfl


theorem walkSupportingEdge_injective {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk) :
    Function.Injective (walkSupportingEdge startEdge walk) := by
  intro left right edgesEqual
  cases left with
  | start =>
      cases right with
      | start => rfl
      | internal index =>
          exact (walkInternalEdge_ne_startEdge walkValid index edgesEqual.symm).elim
      | finish =>
          exact (walkValid.2.2.2 edgesEqual.symm).elim
  | internal leftIndex =>
      cases right with
      | start =>
          exact (walkInternalEdge_ne_startEdge walkValid leftIndex edgesEqual).elim
      | internal rightIndex =>
          rw [walkSupportingEdge] at edgesEqual
          exact congrArg WalkSupportingEdgeIndex.internal
            (walkInternalEdge_injective walkValid.1 edgesEqual)
      | finish =>
          exact (walkInternalEdge_ne_endEdge walkValid leftIndex edgesEqual).elim
  | finish =>
      cases right with
      | start =>
          exact (walkValid.2.2.2 edgesEqual).elim
      | internal index =>
          exact (walkInternalEdge_ne_endEdge walkValid index edgesEqual.symm).elim
      | finish => rfl


theorem walkArcSupportingEdge_injective {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk) :
    Function.Injective (walkArcSupportingEdge startEdge walk) := by
  intro left right edgesEqual
  apply walkArcSupportingIndex_injective
  apply walkSupportingEdge_injective walkValid
  rw [← walkArcSupportingEdge_eq_walkSupportingEdge,
    ← walkArcSupportingEdge_eq_walkSupportingEdge]
  exact edgesEqual


theorem walkSupportingOpenSegments_disjoint {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk)
    {left right : WalkSupportingEdgeIndex n} (indices_ne : left ≠ right) :
    Disjoint
      (openSegment ℝ
        (scaledVertexEmbedding (walkSupportingEdge startEdge walk left).falseEndpoint)
        (scaledVertexEmbedding (walkSupportingEdge startEdge walk left).trueEndpoint))
      (openSegment ℝ
        (scaledVertexEmbedding (walkSupportingEdge startEdge walk right).falseEndpoint)
        (scaledVertexEmbedding (walkSupportingEdge startEdge walk right).trueEndpoint)) := by
  apply openSegments_disjoint_of_edges_ne
  exact fun edgesEqual ↦ indices_ne (walkSupportingEdge_injective walkValid edgesEqual)


theorem walkSupportingSegments_intersection {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk)
    {left right : WalkSupportingEdgeIndex n} (indices_ne : left ≠ right)
    {point : ℝ × ℝ}
    (pointLeft : point ∈
      segment ℝ
        (scaledVertexEmbedding (walkSupportingEdge startEdge walk left).falseEndpoint)
        (scaledVertexEmbedding (walkSupportingEdge startEdge walk left).trueEndpoint))
    (pointRight : point ∈
      segment ℝ
        (scaledVertexEmbedding (walkSupportingEdge startEdge walk right).falseEndpoint)
        (scaledVertexEmbedding (walkSupportingEdge startEdge walk right).trueEndpoint)) :
    ∃ leftAtTrue rightAtTrue : Bool,
      (walkSupportingEdge startEdge walk left).endpoint leftAtTrue =
          (walkSupportingEdge startEdge walk right).endpoint rightAtTrue ∧
        point = scaledVertexEmbedding
          ((walkSupportingEdge startEdge walk left).endpoint leftAtTrue) := by
  apply segment_intersection_of_edges_ne
    (fun edgesEqual ↦ indices_ne (walkSupportingEdge_injective walkValid edgesEqual))
    pointLeft pointRight


theorem walkArcSegment_intersection_endpoints {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk)
    {left right : Fin (n + 2)} (indices_ne : left ≠ right) {point : ℝ × ℝ}
    (pointLeft : point ∈ walkArcSegment startEdge walk left)
    (pointRight : point ∈ walkArcSegment startEdge walk right) :
    (point = walkArcPoint startEdge walk left.castSucc ∨
        point = walkArcPoint startEdge walk left.succ) ∧
      (point = walkArcPoint startEdge walk right.castSucc ∨
        point = walkArcPoint startEdge walk right.succ) := by
  have supportingEdges_ne :
      walkArcSupportingEdge startEdge walk left ≠
        walkArcSupportingEdge startEdge walk right :=
    fun edgesEqual ↦ indices_ne (walkArcSupportingEdge_injective walkValid edgesEqual)
  obtain ⟨leftAtTrue, _, _, point_eq⟩ := segment_intersection_of_edges_ne
    supportingEdges_ne
    (walkArcSegment_subset_supportingEdge startEdge walk left pointLeft)
    (walkArcSegment_subset_supportingEdge startEdge walk right pointRight)
  let vertex := (walkArcSupportingEdge startEdge walk left).endpoint leftAtTrue
  have vertexLeft : scaledVertexEmbedding vertex ∈ walkArcSegment startEdge walk left := by
    rw [← point_eq]
    exact pointLeft
  have vertexRight : scaledVertexEmbedding vertex ∈ walkArcSegment startEdge walk right := by
    rw [← point_eq]
    exact pointRight
  constructor
  · simpa [point_eq] using
      scaledVertex_mem_walkArcSegment_eq_endpoint startEdge walk left vertex vertexLeft
  · simpa [point_eq] using
      scaledVertex_mem_walkArcSegment_eq_endpoint startEdge walk right vertex vertexRight


theorem walkArcSegments_disjoint_of_separated {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk)
    {left right : Fin (n + 2)}
    (separated : left.1 + 1 < right.1 ∨ right.1 + 1 < left.1) :
    Disjoint (walkArcSegment startEdge walk left) (walkArcSegment startEdge walk right) := by
  rw [Set.disjoint_left]
  intro point pointLeft pointRight
  have indices_ne : left ≠ right := by
    intro indicesEqual
    subst right
    omega
  obtain ⟨leftEndpoint, rightEndpoint⟩ :=
    walkArcSegment_intersection_endpoints walkValid indices_ne pointLeft pointRight
  have arcInjective := walkArcPoint_injective walkValid
  rcases leftEndpoint with leftStart | leftFinish <;>
    rcases rightEndpoint with rightStart | rightFinish
  · have indicesEqual := arcInjective (leftStart.symm.trans rightStart)
    have valuesEqual := congrArg Fin.val indicesEqual
    simp only [Fin.val_castSucc] at valuesEqual
    omega
  · have indicesEqual := arcInjective (leftStart.symm.trans rightFinish)
    have valuesEqual := congrArg Fin.val indicesEqual
    simp only [Fin.val_castSucc, Fin.val_succ] at valuesEqual
    omega
  · have indicesEqual := arcInjective (leftFinish.symm.trans rightStart)
    have valuesEqual := congrArg Fin.val indicesEqual
    simp only [Fin.val_castSucc, Fin.val_succ] at valuesEqual
    omega
  · have indicesEqual := arcInjective (leftFinish.symm.trans rightFinish)
    have valuesEqual := congrArg Fin.val indicesEqual
    simp only [Fin.val_succ] at valuesEqual
    omega


theorem walkArcAdjacentSegments_intersection {n : ℕ} {startEdge : HoneycombEdge}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk startEdge walk)
    (index : Fin (n + 1)) :
    walkArcSegment startEdge walk index.castSucc ∩
        walkArcSegment startEdge walk index.succ =
      {walkArcPoint startEdge walk index.castSucc.succ} := by
  ext point
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨pointLeft, pointRight⟩
    have indices_ne : index.castSucc ≠ index.succ := by
      intro indicesEqual
      have valuesEqual := congrArg Fin.val indicesEqual
      simp only [Fin.val_castSucc, Fin.val_succ] at valuesEqual
      omega
    obtain ⟨leftEndpoint, rightEndpoint⟩ :=
      walkArcSegment_intersection_endpoints walkValid indices_ne pointLeft pointRight
    have arcInjective := walkArcPoint_injective walkValid
    rcases leftEndpoint with leftStart | leftFinish
    · rcases rightEndpoint with rightStart | rightFinish
      · have indicesEqual := arcInjective (leftStart.symm.trans rightStart)
        have valuesEqual := congrArg Fin.val indicesEqual
        simp only [Fin.val_castSucc, Fin.val_succ] at valuesEqual
        omega
      · have indicesEqual := arcInjective (leftStart.symm.trans rightFinish)
        have valuesEqual := congrArg Fin.val indicesEqual
        simp only [Fin.val_castSucc, Fin.val_succ] at valuesEqual
        omega
    · exact leftFinish
  · rintro rfl
    constructor
    · exact right_mem_segment ℝ _ _
    · have sharedIndex_eq : index.castSucc.succ = index.succ.castSucc := by
        apply Fin.ext
        simp
      rw [sharedIndex_eq]
      exact left_mem_segment ℝ _ _


theorem distinguishedWalkArcPoint_mem_midEdgeStripCarrier {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endMidpointMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
      midEdgeStripCarrier width height)
    (index : Fin (n + 3)) :
    walkArcPoint distinguishedStartEdge walk index ∈
      midEdgeStripCarrier width height := by
  by_cases index_zero : index.1 = 0
  · have index_eq : index = 0 := Fin.ext index_zero
    subst index
    rw [walkArcPoint_zero]
    exact distinguishedStartMidpoint_mem_midEdgeStripCarrier width height
  by_cases index_last : index.1 = n + 2
  · have index_eq : index = Fin.last (n + 2) := Fin.ext index_last
    subst index
    rw [walkArcPoint_last]
    exact endMidpointMem
  · let visitedIndex : Fin (n + 1) := ⟨index.1 - 1, by omega⟩
    have arcIndex_eq : index = visitedIndex.castSucc.succ := by
      apply Fin.ext
      simp [visitedIndex]
      omega
    rw [arcIndex_eq, walkArcPoint_visitedVertex]
    exact finiteStrip_vertex_mem_midEdgeStripCarrier (walkContained visitedIndex)


theorem distinguishedWalkArcPoint_mem_midEdgeStripInterior_of_internal
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    {index : Fin (n + 3)} (index_ne_zero : index.1 ≠ 0)
    (index_ne_last : index.1 ≠ n + 2) :
    walkArcPoint distinguishedStartEdge walk index ∈
      midEdgeStripInterior width height := by
  let visitedIndex : Fin (n + 1) := ⟨index.1 - 1, by omega⟩
  have arcIndex_eq : index = visitedIndex.castSucc.succ := by
    apply Fin.ext
    simp [visitedIndex]
    omega
  rw [arcIndex_eq, walkArcPoint_visitedVertex]
  exact finiteStrip_vertex_mem_midEdgeStripInterior (walkContained visitedIndex)


theorem distinguishedWalkArcSegment_subset_midEdgeStripCarrier
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endMidpointMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
      midEdgeStripCarrier width height)
    (index : Fin (n + 2)) :
    walkArcSegment distinguishedStartEdge walk index ⊆
      midEdgeStripCarrier width height := by
  exact (midEdgeStripCarrier_convex width height).segment_subset
    (distinguishedWalkArcPoint_mem_midEdgeStripCarrier walkContained endMidpointMem
      index.castSucc)
    (distinguishedWalkArcPoint_mem_midEdgeStripCarrier walkContained endMidpointMem
      index.succ)


theorem leftBoundaryWalkArcSegment_subset_midEdgeStripCarrier
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) (index : Fin (n + 2)) :
    walkArcSegment distinguishedStartEdge walk index ⊆
      midEdgeStripCarrier width height :=
  distinguishedWalkArcSegment_subset_midEdgeStripCarrier walkContained
    (leftBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeLeft) index


theorem rightBoundaryWalkArcSegment_subset_midEdgeStripCarrier
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) (index : Fin (n + 2)) :
    walkArcSegment distinguishedStartEdge walk index ⊆
      midEdgeStripCarrier width height :=
  distinguishedWalkArcSegment_subset_midEdgeStripCarrier walkContained
    (rightBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeRight) index


theorem topBoundaryWalkArcSegment_subset_midEdgeStripCarrier
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) (index : Fin (n + 2)) :
    walkArcSegment distinguishedStartEdge walk index ⊆
      midEdgeStripCarrier width height :=
  distinguishedWalkArcSegment_subset_midEdgeStripCarrier walkContained
    (topBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeTop) index


theorem bottomBoundaryWalkArcSegment_subset_midEdgeStripCarrier
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) (index : Fin (n + 2)) :
    walkArcSegment distinguishedStartEdge walk index ⊆
      midEdgeStripCarrier width height :=
  distinguishedWalkArcSegment_subset_midEdgeStripCarrier walkContained
    (bottomBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeBottom) index


theorem distinguishedWalkArcSegment_boundary_point_is_endpoint
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endMidpointMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
      midEdgeStripCarrier width height)
    (index : Fin (n + 2)) {point : ℝ × ℝ}
    (pointArc : point ∈ walkArcSegment distinguishedStartEdge walk index)
    (pointBoundary : point ∈ midEdgeStripBoundary width height) :
    (index.1 = 0 ∧ point = scaledEdgeMidpoint distinguishedStartEdge) ∨
      (index.1 = n + 1 ∧
        point = scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)) := by
  by_cases index_zero : index.1 = 0
  · have index_eq : index = 0 := Fin.ext index_zero
    subst index
    have leftIndex_eq : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := by
      apply Fin.ext
      simp
    have leftPoint : walkArcPoint distinguishedStartEdge walk
        (0 : Fin (n + 2)).castSucc = scaledEdgeMidpoint distinguishedStartEdge := by
      rw [leftIndex_eq, walkArcPoint_zero]
    have rightInterior : walkArcPoint distinguishedStartEdge walk
        (0 : Fin (n + 2)).succ ∈ midEdgeStripInterior width height := by
      apply distinguishedWalkArcPoint_mem_midEdgeStripInterior_of_internal walkContained
      · simp
      · simp
    have leftCarrier := distinguishedStartMidpoint_mem_midEdgeStripCarrier width height
    rw [walkArcSegment, leftPoint, ← insert_endpoints_openSegment] at pointArc
    simp only [Set.mem_insert_iff] at pointArc
    rcases pointArc with pointStart | pointInteriorEndpoint | pointOpen
    · exact Or.inl ⟨rfl, pointStart⟩
    · exfalso
      apply pointBoundary.2
      rwa [pointInteriorEndpoint]
    · exfalso
      apply pointBoundary.2
      exact openSegment_carrier_interior_subset_midEdgeStripInterior
        leftCarrier rightInterior pointOpen
  · by_cases index_last : index.1 = n + 1
    · have index_eq : index = Fin.last (n + 1) := Fin.ext index_last
      subst index
      have rightIndex_eq : (Fin.last (n + 1)).succ = Fin.last (n + 2) := by
        apply Fin.ext
        simp
      have rightPoint : walkArcPoint distinguishedStartEdge walk
          (Fin.last (n + 1)).succ =
            scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) := by
        rw [rightIndex_eq, walkArcPoint_last]
      have leftInterior : walkArcPoint distinguishedStartEdge walk
          (Fin.last (n + 1)).castSucc ∈ midEdgeStripInterior width height := by
        apply distinguishedWalkArcPoint_mem_midEdgeStripInterior_of_internal walkContained
        · simp
        · simp
      rw [walkArcSegment, rightPoint, ← insert_endpoints_openSegment] at pointArc
      simp only [Set.mem_insert_iff] at pointArc
      rcases pointArc with pointInteriorEndpoint | pointEnd | pointOpen
      · exfalso
        apply pointBoundary.2
        rwa [pointInteriorEndpoint]
      · exact Or.inr ⟨by simp, pointEnd⟩
      · exfalso
        apply pointBoundary.2
        exact openSegment_interior_carrier_subset_midEdgeStripInterior
          leftInterior endMidpointMem pointOpen
    · have leftInterior : walkArcPoint distinguishedStartEdge walk index.castSucc ∈
          midEdgeStripInterior width height := by
        apply distinguishedWalkArcPoint_mem_midEdgeStripInterior_of_internal walkContained
        · simpa using index_zero
        · simp
          omega
      have rightInterior : walkArcPoint distinguishedStartEdge walk index.succ ∈
          midEdgeStripInterior width height := by
        apply distinguishedWalkArcPoint_mem_midEdgeStripInterior_of_internal walkContained
        · simp
        · simp
          omega
      exfalso
      apply pointBoundary.2
      exact (midEdgeStripInterior_convex width height).segment_subset
        leftInterior rightInterior pointArc


noncomputable def walkArcSet {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) : Set (ℝ × ℝ) :=
  ⋃ index : Fin (n + 2), walkArcSegment startEdge walk index


theorem distinguishedStartMidpoint_mem_walkArcSet {n : ℕ}
    (walk : MidEdgeWalkData n) :
    scaledEdgeMidpoint distinguishedStartEdge ∈
      walkArcSet distinguishedStartEdge walk := by
  simp only [walkArcSet, Set.mem_iUnion]
  refine ⟨0, ?_⟩
  have leftIndex_eq : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := by
    apply Fin.ext
    simp
  rw [walkArcSegment, leftIndex_eq, walkArcPoint_zero]
  exact left_mem_segment ℝ _ _


theorem distinguishedEndMidpoint_mem_walkArcSet {n : ℕ}
    (walk : MidEdgeWalkData n) :
    scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
      walkArcSet distinguishedStartEdge walk := by
  simp only [walkArcSet, Set.mem_iUnion]
  refine ⟨Fin.last (n + 1), ?_⟩
  have rightIndex_eq : (Fin.last (n + 1)).succ = Fin.last (n + 2) := by
    apply Fin.ext
    simp
  rw [walkArcSegment, rightIndex_eq, walkArcPoint_last]
  exact right_mem_segment ℝ _ _


theorem distinguishedWalkArcSet_inter_boundary_subset_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endMidpointMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
      midEdgeStripCarrier width height) :
    walkArcSet distinguishedStartEdge walk ∩ midEdgeStripBoundary width height ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} := by
  intro point pointMem
  rcases pointMem with ⟨pointArc, pointBoundary⟩
  simp only [walkArcSet, Set.mem_iUnion] at pointArc
  obtain ⟨index, pointSegment⟩ := pointArc
  have endpointCases := distinguishedWalkArcSegment_boundary_point_is_endpoint
    walkContained endMidpointMem index pointSegment pointBoundary
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases endpointCases with ⟨_, pointStart⟩ | ⟨_, pointEnd⟩
  · exact Or.inl pointStart
  · exact Or.inr pointEnd


theorem distinguishedWalkArcSet_inter_cap_subset_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n} {cap : Set (ℝ × ℝ)}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endMidpointMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
      midEdgeStripCarrier width height)
    (capBoundary : cap ⊆ midEdgeStripBoundary width height) :
    walkArcSet distinguishedStartEdge walk ∩ cap ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} := by
  intro point pointMem
  apply distinguishedWalkArcSet_inter_boundary_subset_endpoints
    walkContained endMidpointMem
  exact ⟨pointMem.1, capBoundary pointMem.2⟩


theorem distinguishedWalkArcSet_inter_cap_eq_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n} {cap : Set (ℝ × ℝ)}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endMidpointMem : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈
      midEdgeStripCarrier width height)
    (capBoundary : cap ⊆ midEdgeStripBoundary width height)
    (startMemCap : scaledEdgeMidpoint distinguishedStartEdge ∈ cap)
    (endMemCap : scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge) ∈ cap) :
    walkArcSet distinguishedStartEdge walk ∩ cap =
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} := by
  apply Set.Subset.antisymm
  · exact distinguishedWalkArcSet_inter_cap_subset_endpoints
      walkContained endMidpointMem capBoundary
  · intro point pointEndpoint
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at pointEndpoint
    rcases pointEndpoint with rfl | rfl
    · exact ⟨distinguishedStartMidpoint_mem_walkArcSet walk, startMemCap⟩
    · exact ⟨distinguishedEndMidpoint_mem_walkArcSet walk, endMemCap⟩


theorem leftBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    walkArcSet distinguishedStartEdge walk ∩
        leftExteriorCap (walk.endEdge distinguishedStartEdge) ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} :=
  distinguishedWalkArcSet_inter_cap_subset_endpoints walkContained
    (leftBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeLeft)
    (leftExteriorCap_subset_midEdgeStripBoundary endEdgeLeft)


theorem rightBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    walkArcSet distinguishedStartEdge walk ∩
        rightExteriorCap width height (walk.endEdge distinguishedStartEdge) ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} :=
  distinguishedWalkArcSet_inter_cap_subset_endpoints walkContained
    (rightBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeRight)
    (rightExteriorCap_subset_midEdgeStripBoundary endEdgeRight)


theorem topBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    walkArcSet distinguishedStartEdge walk ∩
        topExteriorCap height (walk.endEdge distinguishedStartEdge) ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} :=
  distinguishedWalkArcSet_inter_cap_subset_endpoints walkContained
    (topBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeTop)
    (topExteriorCap_subset_midEdgeStripBoundary endEdgeTop)


theorem bottomBoundaryWalkArcSet_inter_exteriorCap_subset_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    walkArcSet distinguishedStartEdge walk ∩
        bottomExteriorCap height (walk.endEdge distinguishedStartEdge) ⊆
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} :=
  distinguishedWalkArcSet_inter_cap_subset_endpoints walkContained
    (bottomBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeBottom)
    (bottomExteriorCap_subset_midEdgeStripBoundary endEdgeBottom)


theorem leftBoundaryWalkArcSet_inter_exteriorCap_eq_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    walkArcSet distinguishedStartEdge walk ∩
        leftExteriorCap (walk.endEdge distinguishedStartEdge) =
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} := by
  apply distinguishedWalkArcSet_inter_cap_eq_endpoints walkContained
    (leftBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeLeft)
    (leftExteriorCap_subset_midEdgeStripBoundary endEdgeLeft)
  · exact right_mem_segment ℝ _ _
  · exact left_mem_segment ℝ _ _


theorem rightBoundaryWalkArcSet_inter_exteriorCap_eq_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    walkArcSet distinguishedStartEdge walk ∩
        rightExteriorCap width height (walk.endEdge distinguishedStartEdge) =
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} := by
  apply distinguishedWalkArcSet_inter_cap_eq_endpoints walkContained
    (rightBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeRight)
    (rightExteriorCap_subset_midEdgeStripBoundary endEdgeRight)
  · exact Or.inr (Or.inr (right_mem_segment ℝ _ _))
  · exact Or.inl (left_mem_segment ℝ _ _)


theorem topBoundaryWalkArcSet_inter_exteriorCap_eq_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    walkArcSet distinguishedStartEdge walk ∩
        topExteriorCap height (walk.endEdge distinguishedStartEdge) =
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} := by
  apply distinguishedWalkArcSet_inter_cap_eq_endpoints walkContained
    (topBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeTop)
    (topExteriorCap_subset_midEdgeStripBoundary endEdgeTop)
  · exact Or.inr (right_mem_segment ℝ _ _)
  · exact Or.inl (left_mem_segment ℝ _ _)


theorem bottomBoundaryWalkArcSet_inter_exteriorCap_eq_endpoints
    {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    walkArcSet distinguishedStartEdge walk ∩
        bottomExteriorCap height (walk.endEdge distinguishedStartEdge) =
      {scaledEdgeMidpoint distinguishedStartEdge,
        scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge)} := by
  apply distinguishedWalkArcSet_inter_cap_eq_endpoints walkContained
    (bottomBoundaryMidpoint_mem_midEdgeStripCarrier endEdgeBottom)
    (bottomExteriorCap_subset_midEdgeStripBoundary endEdgeBottom)
  · exact Or.inr (right_mem_segment ℝ _ _)
  · exact Or.inl (left_mem_segment ℝ _ _)

end Submission.EmbeddedArc
