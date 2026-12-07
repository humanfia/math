import Submission.Strip

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.StripTopology

open Submission.Strip


def scaledVertexEmbedding (vertex : HoneycombVertex) : ℝ × ℝ :=
  (3 * vertex.x + boolInt vertex.side, 3 * vertex.y + boolInt vertex.side)


def continuousStrip (width height : ℕ) : Set (ℝ × ℝ) :=
  {point | -(3 * (height : ℝ)) ≤ point.1 ∧
    -(3 * (height : ℝ)) ≤ point.2 ∧
    1 ≤ point.1 + point.2 ∧
    point.1 + point.2 ≤ 3 * (width : ℝ) + 3}


theorem scaledVertexEmbedding_mem_continuousStrip_iff {width height : ℕ}
    {vertex : HoneycombVertex} :
    scaledVertexEmbedding vertex ∈ continuousStrip width height ↔
      InFiniteStrip width height vertex := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;>
    simp only [scaledVertexEmbedding, continuousStrip, Set.mem_setOf_eq, InFiniteStrip,
      InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate, lowerSlantCoordinate,
      boolInt, Bool.false_eq_true, ↓reduceIte] <;>
    norm_cast <;> omega


theorem finiteStrip_vertices_embed_in_continuousStrip (width height : ℕ) :
    ∀ vertex ∈ (finiteStrip width height).vertices,
      scaledVertexEmbedding vertex ∈ continuousStrip width height := by
  intro vertex vertexMem
  rw [scaledVertexEmbedding_mem_continuousStrip_iff, ← mem_finiteStrip_iff]
  exact vertexMem


theorem continuousStrip_convex (width height : ℕ) :
    Convex ℝ (continuousStrip width height) := by
  intro left leftMem right rightMem leftWeight rightWeight
    leftWeight_nonneg rightWeight_nonneg weights_sum
  rcases left with ⟨leftX, leftY⟩
  rcases right with ⟨rightX, rightY⟩
  simp only [continuousStrip, Set.mem_setOf_eq] at leftMem rightMem ⊢
  rcases leftMem with ⟨leftXLower, leftYLower, leftSumLower, leftSumUpper⟩
  rcases rightMem with ⟨rightXLower, rightYLower, rightSumLower, rightSumUpper⟩
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith


theorem segment_between_finiteStrip_vertices_subset {width height : ℕ}
    {left right : HoneycombVertex}
    (leftMem : left ∈ (finiteStrip width height).vertices)
    (rightMem : right ∈ (finiteStrip width height).vertices) :
    segment ℝ (scaledVertexEmbedding left) (scaledVertexEmbedding right) ⊆
      continuousStrip width height := by
  apply (convex_iff_segment_subset.mp (continuousStrip_convex width height))
  · exact finiteStrip_vertices_embed_in_continuousStrip width height left leftMem
  · exact finiteStrip_vertices_embed_in_continuousStrip width height right rightMem


theorem continuousStrip_nonempty (width height : ℕ) :
    (continuousStrip width height).Nonempty := by
  refine ⟨(0, 1), ?_⟩
  simp only [continuousStrip, Set.mem_setOf_eq]
  constructor
  · have height_nonneg : (0 : ℝ) ≤ height := by positivity
    nlinarith
  constructor
  · have height_nonneg : (0 : ℝ) ≤ height := by positivity
    nlinarith
  constructor
  · norm_num
  · have width_nonneg : (0 : ℝ) ≤ width := by positivity
    nlinarith


theorem continuousStrip_isPathConnected (width height : ℕ) :
    IsPathConnected (continuousStrip width height) :=
  (continuousStrip_convex width height).isPathConnected
    (continuousStrip_nonempty width height)


theorem continuousStrip_isSimplyConnected (width height : ℕ) :
    IsSimplyConnected (continuousStrip width height) := by
  letI := (continuousStrip_convex width height).contractibleSpace
    (continuousStrip_nonempty width height)
  change SimplyConnectedSpace (continuousStrip width height)
  infer_instance

end Submission.StripTopology
