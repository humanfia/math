import Submission.JordanCurve
import Submission.JordanCurveExt.Thm
import Submission.SimplyConnectedUnion

noncomputable section

namespace Submission

open Filter
open scoped Topology

def openRadialExterior (radius : ℝ) : Set Plane := {point | radius < ‖point‖}

theorem openSegment_left_subset_of_mem_openSegment {first middle last : Plane}
    (middle_mem : middle ∈ openSegment ℝ first last) :
    openSegment ℝ first middle ⊆ openSegment ℝ first last := by
  rintro point ⟨firstWeight, middleWeight, firstWeight_pos, middleWeight_pos,
    weights_sum, rfl⟩
  obtain ⟨outerFirstWeight, outerLastWeight, outerFirstWeight_pos,
    outerLastWeight_pos, outerWeights_sum, rfl⟩ := middle_mem
  refine ⟨firstWeight + middleWeight * outerFirstWeight,
    middleWeight * outerLastWeight,
    add_pos firstWeight_pos (mul_pos middleWeight_pos outerFirstWeight_pos),
    mul_pos middleWeight_pos outerLastWeight_pos, ?_, ?_⟩
  · nlinarith
  · module

theorem openSegment_right_subset_of_mem_openSegment {first middle last : Plane}
    (middle_mem : middle ∈ openSegment ℝ first last) :
    openSegment ℝ last middle ⊆ openSegment ℝ first last := by
  rw [openSegment_symm ℝ first last]
  apply openSegment_left_subset_of_mem_openSegment
  rwa [openSegment_symm ℝ last first]

theorem openRadialExterior_eq_compl_closedBall (radius : ℝ) :
    openRadialExterior radius = (Metric.closedBall (0 : Plane) radius)ᶜ := by
  ext point
  simp [openRadialExterior, Metric.mem_closedBall, dist_eq_norm]

theorem openRadialExterior_isConnected {radius : ℝ} (radius_nonneg : 0 ≤ radius) :
    IsConnected (openRadialExterior radius) := by
  let radialMap : ℝ × Plane → Plane := fun point ↦ point.1 • point.2
  have radialMap_continuous : Continuous radialMap := continuous_fst.smul continuous_snd
  have domain_isConnected : IsConnected (Set.Ioi radius ×ˢ (UnitSphere : Set Plane)) :=
    isConnected_Ioi.prod unitSphere_isConnected
  have image_isConnected := domain_isConnected.image radialMap radialMap_continuous.continuousOn
  rw [← show radialMap '' (Set.Ioi radius ×ˢ (UnitSphere : Set Plane)) =
      openRadialExterior radius by
    ext point
    constructor
    · rintro ⟨⟨scale, direction⟩, ⟨scale_mem, direction_mem⟩, rfl⟩
      have scale_pos : 0 < scale := radius_nonneg.trans_lt scale_mem
      have direction_norm : ‖direction‖ = 1 := by
        simpa [Metric.mem_sphere, dist_eq_norm] using direction_mem
      simpa [radialMap, openRadialExterior, norm_smul, direction_norm, Real.norm_eq_abs,
        abs_of_pos scale_pos] using scale_mem
    · intro point_mem
      have point_norm_pos : 0 < ‖point‖ := radius_nonneg.trans_lt point_mem
      let direction : Plane := ‖point‖⁻¹ • point
      have direction_norm : ‖direction‖ = 1 := by
        simp [direction, norm_smul, point_norm_pos.ne']
      refine ⟨⟨‖point‖, direction⟩, ⟨point_mem, ?_⟩, ?_⟩
      · simpa [Metric.mem_sphere, dist_eq_norm] using direction_norm
      · simp [radialMap, direction, smul_smul, point_norm_pos.ne']]
  exact image_isConnected

theorem convex_isSimplyConnected {region : Set Plane} (region_isConvex : Convex ℝ region)
    (region_nonempty : region.Nonempty) : IsSimplyConnected region := by
  letI : ContractibleSpace region := region_isConvex.contractibleSpace region_nonempty
  change SimplyConnectedSpace region
  infer_instance

theorem frontier_interior_eq_frontier_of_convex {region : Set Plane}
    (region_isConvex : Convex ℝ region) (interior_nonempty : (interior region).Nonempty) :
    frontier (interior region) = frontier region := by
  simp only [frontier, isOpen_interior.interior_eq]
  rw [region_isConvex.closure_interior_eq_closure_of_nonempty_interior interior_nonempty]

theorem convex_frontier_complement_eq {region : Set Plane} (region_isClosed : IsClosed region) :
    (frontier region)ᶜ = interior region ∪ regionᶜ := by
  rw [compl_frontier_eq_union_interior, region_isClosed.isOpen_compl.interior_eq]

theorem convex_frontier_outside_isConnected {region : Set Plane}
    (region_isConvex : Convex ℝ region) (region_isClosed : IsClosed region)
    (interior_nonempty : (interior region).Nonempty)
    (region_isBounded : Bornology.IsBounded region) : IsConnected regionᶜ := by
  obtain ⟨homeomorph, _, closure_image, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      region_isConvex interior_nonempty region_isBounded
  have region_image : homeomorph '' region = Metric.closedBall (0 : Plane) 1 := by
    simpa [region_isClosed.closure_eq] using closure_image
  rw [← homeomorph.isConnected_image, homeomorph.image_compl, region_image,
    ← openRadialExterior_eq_compl_closedBall]
  exact openRadialExterior_isConnected zero_le_one

structure ConvexFrontierData (region : Set Plane) where
  inside_isOpen : IsOpen (interior region)
  outside_isOpen : IsOpen regionᶜ
  inside_isConnected : IsConnected (interior region)
  outside_isConnected : IsConnected regionᶜ
  inside_isBounded : Bornology.IsBounded (interior region)
  complement_eq : (frontier region)ᶜ = interior region ∪ regionᶜ
  inside_outside_disjoint : Disjoint (interior region) regionᶜ
  frontier_inside : frontier (interior region) = frontier region
  frontier_outside : frontier regionᶜ = frontier region
  inside_isSimplyConnected : IsSimplyConnected (interior region)

theorem convexFrontierData {region : Set Plane} (region_isConvex : Convex ℝ region)
    (region_isClosed : IsClosed region) (interior_nonempty : (interior region).Nonempty)
    (region_isBounded : Bornology.IsBounded region) : ConvexFrontierData region where
  inside_isOpen := isOpen_interior
  outside_isOpen := region_isClosed.isOpen_compl
  inside_isConnected := region_isConvex.interior.isConnected interior_nonempty
  outside_isConnected := convex_frontier_outside_isConnected region_isConvex region_isClosed
    interior_nonempty region_isBounded
  inside_isBounded := region_isBounded.subset interior_subset
  complement_eq := convex_frontier_complement_eq region_isClosed
  inside_outside_disjoint := Set.disjoint_left.mpr fun _ point_mem_interior point_mem_compl ↦
    point_mem_compl (interior_subset point_mem_interior)
  frontier_inside := frontier_interior_eq_frontier_of_convex region_isConvex interior_nonempty
  frontier_outside := frontier_compl region
  inside_isSimplyConnected := convex_isSimplyConnected region_isConvex.interior interior_nonempty

abbrev PlanarTriangle := Affine.Simplex ℝ Plane 2

theorem planarTriangle_closedInterior_isConvex (triangle : PlanarTriangle) :
    Convex ℝ triangle.closedInterior := by
  rw [← triangle.convexHull_eq_closedInterior]
  exact convex_convexHull ℝ _

theorem planarTriangle_closedInterior_interior_nonempty (triangle : PlanarTriangle) :
    (interior triangle.closedInterior).Nonempty := by
  rw [(planarTriangle_closedInterior_isConvex triangle).interior_nonempty_iff_affineSpan_eq_top]
  rw [← triangle.convexHull_eq_closedInterior, affineSpan_convexHull]
  exact triangle.span_eq_top finrank_euclideanSpace_fin

theorem planarTriangle_interior_eq_topologicalInterior (triangle : PlanarTriangle) :
    triangle.interior = interior triangle.closedInterior := by
  let basis : AffineBasis (Fin 3) ℝ Plane :=
    ⟨triangle.points, triangle.independent, triangle.span_eq_top finrank_euclideanSpace_fin⟩
  rw [← triangle.convexHull_eq_closedInterior]
  change triangle.interior = interior (convexHull ℝ (Set.range (basis : Fin 3 → Plane)))
  rw [basis.interior_convexHull]
  ext point
  constructor
  · rintro ⟨weights, weights_sum, weights_mem, rfl⟩
    intro index
    change 0 < basis.coord index
      (Finset.univ.affineCombination ℝ (basis : Fin 3 → Plane) weights)
    rw [basis.coord_apply_combination_of_mem (Finset.mem_univ index) weights_sum]
    exact (weights_mem index).1
  · intro coordinates_pos
    refine ⟨fun index ↦ basis.coord index point, basis.sum_coord_apply_eq_one point, ?_, ?_⟩
    · intro index
      have coordinates_sum := basis.sum_coord_apply_eq_one point
      rw [Fin.sum_univ_three] at coordinates_sum
      fin_cases index
      · change 0 < basis.coord 0 point ∧ basis.coord 0 point < 1
        exact ⟨coordinates_pos 0, by nlinarith [coordinates_pos 1, coordinates_pos 2]⟩
      · change 0 < basis.coord 1 point ∧ basis.coord 1 point < 1
        exact ⟨coordinates_pos 1, by nlinarith [coordinates_pos 0, coordinates_pos 2]⟩
      · change 0 < basis.coord 2 point ∧ basis.coord 2 point < 1
        exact ⟨coordinates_pos 2, by nlinarith [coordinates_pos 0, coordinates_pos 1]⟩
    · change Finset.univ.affineCombination ℝ (basis : Fin 3 → Plane)
        (fun index ↦ basis.coord index point) = point
      exact basis.affineCombination_coord_eq_self point

theorem planarTriangle_faceOpposite_zero (triangle : PlanarTriangle) :
    (triangle.faceOpposite 0).closedInterior =
      (Affine.Triangle.toPolygon triangle).edgeSet ℝ 1 := by
  rw [Affine.Simplex.closedInterior_eq_affineSegment]
  change affineSegment ℝ _ _ = affineSegment ℝ (triangle.points 1) (triangle.points 2)
  rw [triangle.faceOpposite_point_eq_point_succAbove,
    triangle.faceOpposite_point_eq_point_succAbove]
  rfl

theorem planarTriangle_faceOpposite_one (triangle : PlanarTriangle) :
    (triangle.faceOpposite 1).closedInterior =
      (Affine.Triangle.toPolygon triangle).edgeSet ℝ 2 := by
  rw [Affine.Simplex.closedInterior_eq_affineSegment]
  change affineSegment ℝ _ _ = affineSegment ℝ (triangle.points 2) (triangle.points 0)
  rw [triangle.faceOpposite_point_eq_point_succAbove,
    triangle.faceOpposite_point_eq_point_succAbove, affineSegment_comm]
  rfl

theorem planarTriangle_faceOpposite_two (triangle : PlanarTriangle) :
    (triangle.faceOpposite 2).closedInterior =
      (Affine.Triangle.toPolygon triangle).edgeSet ℝ 0 := by
  rw [Affine.Simplex.closedInterior_eq_affineSegment]
  change affineSegment ℝ _ _ = affineSegment ℝ (triangle.points 0) (triangle.points 1)
  rw [triangle.faceOpposite_point_eq_point_succAbove,
    triangle.faceOpposite_point_eq_point_succAbove]
  rfl

theorem planarTriangle_polygonBoundary_eq_frontier (triangle : PlanarTriangle) :
    (Affine.Triangle.toPolygon triangle).boundary ℝ = frontier triangle.closedInterior := by
  calc
    (Affine.Triangle.toPolygon triangle).boundary ℝ =
        ⋃ index : Fin 3, (triangle.faceOpposite index).closedInterior := by
      ext point
      simp only [Polygon.boundary, Set.mem_iUnion]
      constructor
      · rintro ⟨edge, point_mem⟩
        fin_cases edge
        · exact ⟨2, by rwa [planarTriangle_faceOpposite_two]⟩
        · exact ⟨0, by rwa [planarTriangle_faceOpposite_zero]⟩
        · exact ⟨1, by rwa [planarTriangle_faceOpposite_one]⟩
      · rintro ⟨face, point_mem⟩
        fin_cases face
        · exact ⟨1, by rwa [← planarTriangle_faceOpposite_zero]⟩
        · exact ⟨2, by rwa [← planarTriangle_faceOpposite_one]⟩
        · exact ⟨0, by rwa [← planarTriangle_faceOpposite_two]⟩
    _ = triangle.closedInterior \ triangle.interior :=
      triangle.closedInterior_sdiff_interior.symm
    _ = triangle.closedInterior \ interior triangle.closedInterior := by
      rw [planarTriangle_interior_eq_topologicalInterior]
    _ = frontier triangle.closedInterior := triangle.isClosed_closedInterior.frontier_eq.symm

theorem planarTriangleFrontierData (triangle : PlanarTriangle) :
    ConvexFrontierData triangle.closedInterior :=
  convexFrontierData (planarTriangle_closedInterior_isConvex triangle)
    triangle.isClosed_closedInterior
    (planarTriangle_closedInterior_interior_nonempty triangle)
    triangle.isCompact_closedInterior.isBounded

structure SimplePolygonData {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) : Prop where
  three_le : 3 ≤ vertexCount
  vertices_injective : Function.Injective polygon
  edges_nondegenerate : polygon.HasNondegenerateEdges
  edge_intersection : ∀ first second,
    polygon.edgeSet ℝ first ∩ polygon.edgeSet ℝ second =
      if first = second then polygon.edgeSet ℝ first
      else if finRotate vertexCount first = second then {polygon second}
      else if finRotate vertexCount second = first then {polygon first}
      else ∅

theorem SimplePolygonData.vertex_mem_edgeSet_iff {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon)
    (vertex edge : Fin vertexCount) :
    polygon vertex ∈ polygon.edgeSet ℝ edge ↔
      vertex = edge ∨ finRotate vertexCount edge = vertex := by
  constructor
  · intro vertex_mem_edge
    have vertex_mem_own : polygon vertex ∈ polygon.edgeSet ℝ vertex := by
      rw [Polygon.edgeSet]
      exact left_mem_affineSegment ℝ _ _
    have vertex_mem_intersection :
        polygon vertex ∈ polygon.edgeSet ℝ vertex ∩ polygon.edgeSet ℝ edge :=
      ⟨vertex_mem_own, vertex_mem_edge⟩
    rw [simple.edge_intersection] at vertex_mem_intersection
    by_cases vertex_eq_edge : vertex = edge
    · exact Or.inl vertex_eq_edge
    rw [if_neg vertex_eq_edge] at vertex_mem_intersection
    by_cases vertex_next_eq_edge : finRotate vertexCount vertex = edge
    · rw [if_pos vertex_next_eq_edge] at vertex_mem_intersection
      have vertices_eq : polygon vertex = polygon edge := by
        simpa only [Set.mem_singleton_iff] using vertex_mem_intersection
      exact (vertex_eq_edge (simple.vertices_injective vertices_eq)).elim
    rw [if_neg vertex_next_eq_edge] at vertex_mem_intersection
    by_cases edge_next_eq_vertex : finRotate vertexCount edge = vertex
    · exact Or.inr edge_next_eq_vertex
    rw [if_neg edge_next_eq_vertex] at vertex_mem_intersection
    exact vertex_mem_intersection.elim
  · rintro (rfl | edge_next_eq_vertex)
    · rw [Polygon.edgeSet]
      exact left_mem_affineSegment ℝ _ _
    · rw [← edge_next_eq_vertex, Polygon.edgeSet]
      exact right_mem_affineSegment ℝ _ _

theorem SimplePolygonData.exists_extremeVertex {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon) :
    ∃ index : Fin vertexCount,
      polygon index ∈ (convexHull ℝ (Set.range polygon)).extremePoints ℝ := by
  have vertices_nonempty : (Set.range polygon).Nonempty := by
    have vertexCount_pos : 0 < vertexCount :=
      lt_of_lt_of_le (by norm_num : 0 < 3) simple.three_le
    exact ⟨polygon ⟨0, vertexCount_pos⟩, ⟨⟨0, vertexCount_pos⟩, rfl⟩⟩
  have hull_nonempty : (convexHull ℝ (Set.range polygon)).Nonempty :=
    convexHull_nonempty_iff.mpr vertices_nonempty
  obtain ⟨point, point_extreme⟩ :=
    (Set.finite_range polygon).isCompact_convexHull ℝ |>.extremePoints_nonempty hull_nonempty
  obtain ⟨index, rfl⟩ := extremePoints_convexHull_subset point_extreme
  exact ⟨index, point_extreme⟩

theorem SimplePolygonData.affineIndependent_neighbors_of_extremeVertex
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) {index : Fin vertexCount}
    (index_extreme :
      polygon index ∈ (convexHull ℝ (Set.range polygon)).extremePoints ℝ) :
    AffineIndependent ℝ
      ![polygon ((finRotate vertexCount).symm index), polygon index,
        polygon (finRotate vertexCount index)] := by
  let previous := (finRotate vertexCount).symm index
  let next := finRotate vertexCount index
  have rotate_previous : finRotate vertexCount previous = index := by
    exact (finRotate vertexCount).apply_symm_apply index
  have previous_vertex_ne : polygon previous ≠ polygon index := by
    simpa only [rotate_previous] using simple.edges_nondegenerate previous
  have next_vertex_ne : polygon index ≠ polygon next := by
    exact simple.edges_nondegenerate index
  have previous_ne : previous ≠ index := fun indices_eq =>
    previous_vertex_ne (congrArg polygon indices_eq)
  have adjacent_edges_intersection :
      polygon.edgeSet ℝ previous ∩ polygon.edgeSet ℝ index = {polygon index} := by
    rw [simple.edge_intersection previous index]
    simp only [previous_ne, ↓reduceIte, rotate_previous]
  have previous_mem_hull : polygon previous ∈ convexHull ℝ (Set.range polygon) :=
    subset_convexHull ℝ (Set.range polygon) ⟨previous, rfl⟩
  have next_mem_hull : polygon next ∈ convexHull ℝ (Set.range polygon) :=
    subset_convexHull ℝ (Set.range polygon) ⟨next, rfl⟩
  have not_current_between :
      ¬Wbtw ℝ (polygon previous) (polygon index) (polygon next) := by
    intro current_between
    rcases (mem_extremePoints_iff_forall_segment.mp index_extreme).2
        (polygon previous) previous_mem_hull (polygon next) next_mem_hull
        current_between.mem_segment with previous_eq | next_eq
    · exact previous_vertex_ne previous_eq
    · exact next_vertex_ne next_eq.symm
  have not_next_between :
      ¬Wbtw ℝ (polygon index) (polygon next) (polygon previous) := by
    intro next_between
    have next_mem_intersection :
        polygon next ∈ polygon.edgeSet ℝ previous ∩ polygon.edgeSet ℝ index := by
      constructor
      · rw [Polygon.edgeSet, rotate_previous, affineSegment_comm]
        exact next_between
      · exact right_mem_affineSegment ℝ _ _
    rw [adjacent_edges_intersection] at next_mem_intersection
    exact next_vertex_ne next_mem_intersection.symm
  have not_previous_between :
      ¬Wbtw ℝ (polygon next) (polygon previous) (polygon index) := by
    intro previous_between
    have previous_mem_intersection :
        polygon previous ∈ polygon.edgeSet ℝ previous ∩ polygon.edgeSet ℝ index := by
      constructor
      · exact left_mem_affineSegment ℝ _ _
      · rw [Polygon.edgeSet, affineSegment_comm]
        exact previous_between
    rw [adjacent_edges_intersection] at previous_mem_intersection
    exact previous_vertex_ne previous_mem_intersection
  rw [affineIndependent_iff_not_collinear_set]
  intro neighbors_collinear
  rcases neighbors_collinear.wbtw_or_wbtw_or_wbtw with
    current_between | next_between | previous_between
  · exact not_current_between current_between
  · exact not_next_between next_between
  · exact not_previous_between previous_between

theorem SimplePolygonData.exists_extremeVertex_affineIndependent_neighbors
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    ∃ index : Fin vertexCount,
      polygon index ∈ (convexHull ℝ (Set.range polygon)).extremePoints ℝ ∧
        AffineIndependent ℝ
          ![polygon ((finRotate vertexCount).symm index), polygon index,
            polygon (finRotate vertexCount index)] := by
  obtain ⟨index, index_extreme⟩ := simple.exists_extremeVertex
  exact ⟨index, index_extreme,
    simple.affineIndependent_neighbors_of_extremeVertex index_extreme⟩

theorem linearIndependent_vsub_pair_of_affineIndependent
    {first common last : Plane} (independent : AffineIndependent ℝ ![common, first, last]) :
    LinearIndependent ℝ ![first - common, last - common] := by
  have vectors_independent :=
    (affineIndependent_iff_linearIndependent_vsub ℝ ![common, first, last] 0).mp independent
  let embedding : Fin 2 → {index : Fin 3 // index ≠ 0} :=
    fun index => ⟨index.succ, Fin.succ_ne_zero index⟩
  have restricted := vectors_independent.comp embedding (by
    intro firstIndex secondIndex indices_equal
    exact Fin.succ_injective _ (congrArg Subtype.val indices_equal))
  have function_eq :
      ((fun index : {index : Fin 3 // index ≠ 0} =>
        ![common, first, last] (index : Fin 3) -ᵥ ![common, first, last] 0) ∘ embedding) =
        ![first - common, last - common] := by
    funext index
    fin_cases index <;> rfl
  rwa [function_eq] at restricted

theorem affineSegment_inter_affineSegment_eq_common_of_affineIndependent
    {first common last : Plane} (independent : AffineIndependent ℝ ![common, first, last]) :
    affineSegment ℝ common first ∩ affineSegment ℝ common last = {common} := by
  rw [affineSegment_eq_segment, affineSegment_eq_segment]
  exact segment_inter_eq_endpoint_of_linearIndependent_sub ℝ
    (linearIndependent_vsub_pair_of_affineIndependent independent)

theorem affineSegment_inter_affineSegment_eq_middle_of_affineIndependent
    {first common last : Plane} (independent : AffineIndependent ℝ ![first, common, last]) :
    affineSegment ℝ first common ∩ affineSegment ℝ common last = {common} := by
  rw [affineSegment_comm ℝ first common]
  exact affineSegment_inter_affineSegment_eq_common_of_affineIndependent independent.comm_left

theorem planarTriangleSimplePolygonData (triangle : PlanarTriangle) :
    SimplePolygonData (Affine.Triangle.toPolygon triangle) := by
  have points_eq : triangle.points =
      ![triangle.points 0, triangle.points 1, triangle.points 2] := List.ofFn_inj.mp rfl
  have triangle_independent :
      AffineIndependent ℝ ![triangle.points 0, triangle.points 1, triangle.points 2] := by
    simpa [← points_eq] using triangle.independent
  refine {
    three_le := by omega
    vertices_injective := triangle.independent.injective
    edges_nondegenerate := Affine.Triangle.toPolygon_hasNondegenerateVertices
      triangle |>.hasNondegenerateEdges
    edge_intersection := ?_ }
  intro first second
  have rotate_zero : finRotate 3 (0 : Fin 3) = 1 := by
    exact finRotate_of_lt (n := 2) (k := 0) (by omega)
  have rotate_one : finRotate 3 (1 : Fin 3) = 2 := by
    exact finRotate_of_lt (n := 2) (k := 1) (by omega)
  have rotate_two : finRotate 3 (2 : Fin 3) = 0 := by
    exact finRotate_last' (n := 2)
  fin_cases first <;> fin_cases second <;>
    simp [Polygon.edgeSet, rotate_zero, rotate_one, rotate_two]
  · exact affineSegment_inter_affineSegment_eq_middle_of_affineIndependent
      triangle_independent
  · rw [affineSegment_comm ℝ (triangle.points 2) (triangle.points 0)]
    exact affineSegment_inter_affineSegment_eq_common_of_affineIndependent
      triangle_independent
  · rw [Set.inter_comm]
    exact affineSegment_inter_affineSegment_eq_middle_of_affineIndependent
      triangle_independent
  · exact affineSegment_inter_affineSegment_eq_middle_of_affineIndependent
      triangle_independent.comm_left.comm_right
  · exact affineSegment_inter_affineSegment_eq_middle_of_affineIndependent
      triangle_independent.comm_right.comm_left
  · rw [Set.inter_comm]
    exact affineSegment_inter_affineSegment_eq_middle_of_affineIndependent
      triangle_independent.comm_left.comm_right

structure PolygonJordanData {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) where
  inside : Set Plane
  outside : Set Plane
  inside_isOpen : IsOpen inside
  outside_isOpen : IsOpen outside
  inside_isConnected : IsConnected inside
  outside_isConnected : IsConnected outside
  inside_isBounded : Bornology.IsBounded inside
  complement_eq : (polygon.boundary ℝ)ᶜ = inside ∪ outside
  inside_outside_disjoint : Disjoint inside outside
  frontier_inside : frontier inside = polygon.boundary ℝ
  frontier_outside : frontier outside = polygon.boundary ℝ
  inside_isSimplyConnected : IsSimplyConnected inside

def planeX (point : Plane) : ℝ := point 0

def planeY (point : Plane) : ℝ := point 1

def polygonHatWeight (index : ℕ) (parameter : ℝ) : ℝ :=
  max 0 (1 - |parameter - index|)

theorem continuous_polygonHatWeight (index : ℕ) : Continuous (polygonHatWeight index) := by
  unfold polygonHatWeight
  fun_prop

@[simp] theorem polygonHatWeight_nat (index parameter : ℕ) :
    polygonHatWeight index parameter = if index = parameter then 1 else 0 := by
  by_cases indices_eq : index = parameter
  · subst parameter
    simp [polygonHatWeight]
  · rw [if_neg indices_eq]
    rcases lt_or_gt_of_ne indices_eq with index_lt | parameter_lt
    · have gap : (index : ℝ) + 1 ≤ parameter := by exact_mod_cast index_lt
      rw [polygonHatWeight, abs_of_nonneg (by linarith)]
      exact max_eq_left (by linarith)
    · have gap : (parameter : ℝ) + 1 ≤ index := by exact_mod_cast parameter_lt
      rw [polygonHatWeight, abs_of_nonpos (by linarith)]
      exact max_eq_left (by linarith)

noncomputable def cyclicPolygonVertex {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount)
    (index : ℕ) : Plane :=
  polygon ⟨index % vertexCount, Nat.mod_lt index vertexCount_pos⟩

noncomputable def polygonSpline {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (vertexCount_pos : 0 < vertexCount) (parameter : ℝ) : Plane :=
  ∑ index ∈ Finset.range (vertexCount + 1),
    polygonHatWeight index parameter • cyclicPolygonVertex polygon vertexCount_pos index

theorem continuous_polygonSpline {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (vertexCount_pos : 0 < vertexCount) :
    Continuous (polygonSpline polygon vertexCount_pos) := by
  unfold polygonSpline
  apply continuous_finsetSum
  intro index _
  exact (continuous_polygonHatWeight index).smul continuous_const

@[simp] theorem polygonSpline_zero {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (vertexCount_pos : 0 < vertexCount) :
    polygonSpline polygon vertexCount_pos 0 = polygon ⟨0, vertexCount_pos⟩ := by
  unfold polygonSpline
  rw [Finset.sum_eq_single 0]
  · simp [polygonHatWeight, cyclicPolygonVertex]
  · intro index index_mem index_ne
    have weight_zero : polygonHatWeight index 0 = 0 := by
      simpa [index_ne] using polygonHatWeight_nat index 0
    rw [weight_zero, zero_smul]
  · simp

@[simp] theorem polygonSpline_vertexCount {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    polygonSpline polygon vertexCount_pos vertexCount = polygon ⟨0, vertexCount_pos⟩ := by
  unfold polygonSpline
  rw [Finset.sum_eq_single vertexCount]
  · simp [polygonHatWeight, cyclicPolygonVertex]
  · intro index index_mem index_ne
    have weight_zero : polygonHatWeight index vertexCount = 0 := by
      simp [polygonHatWeight_nat, index_ne]
    rw [weight_zero, zero_smul]
  · simp

theorem polygonHatWeight_eq_zero_of_mem_unitInterval_of_ne
    {edgeIndex index : ℕ} {parameter : ℝ}
    (parameter_mem : parameter ∈ Set.Icc (edgeIndex : ℝ) (edgeIndex + 1 : ℕ))
    (index_ne_left : index ≠ edgeIndex) (index_ne_right : index ≠ edgeIndex + 1) :
    polygonHatWeight index parameter = 0 := by
  unfold polygonHatWeight
  rcases parameter_mem with ⟨parameter_lower, parameter_upper⟩
  norm_num [Nat.cast_add, Nat.cast_one] at parameter_upper
  have index_lt_left_or_right_lt : index < edgeIndex ∨ edgeIndex + 1 < index := by omega
  rcases index_lt_left_or_right_lt with index_lt | right_lt
  · have gap : (index : ℝ) + 1 ≤ edgeIndex := by exact_mod_cast index_lt
    rw [abs_of_nonneg (by linarith [parameter_lower])]
    exact max_eq_left (by linarith [parameter_lower])
  · have gap : ((edgeIndex + 1 : ℕ) : ℝ) + 1 ≤ index := by exact_mod_cast right_lt
    norm_num [Nat.cast_add, Nat.cast_one] at gap
    rw [abs_of_nonpos (by linarith [parameter_upper])]
    exact max_eq_left (by linarith [parameter_upper])

theorem polygonHatWeight_left_of_mem_unitInterval
    {edgeIndex : ℕ} {parameter : ℝ}
    (parameter_mem : parameter ∈ Set.Icc (edgeIndex : ℝ) (edgeIndex + 1 : ℕ)) :
    polygonHatWeight edgeIndex parameter = 1 - (parameter - edgeIndex) := by
  unfold polygonHatWeight
  rcases parameter_mem with ⟨parameter_lower, parameter_upper⟩
  norm_num [Nat.cast_add, Nat.cast_one] at parameter_upper
  rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]

theorem polygonHatWeight_right_of_mem_unitInterval
    {edgeIndex : ℕ} {parameter : ℝ}
    (parameter_mem : parameter ∈ Set.Icc (edgeIndex : ℝ) (edgeIndex + 1 : ℕ)) :
    polygonHatWeight (edgeIndex + 1) parameter = parameter - edgeIndex := by
  unfold polygonHatWeight
  rcases parameter_mem with ⟨parameter_lower, parameter_upper⟩
  norm_num [Nat.cast_add, Nat.cast_one] at parameter_upper ⊢
  rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

@[simp] theorem cyclicPolygonVertex_finVal {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount)
    (vertex : Fin vertexCount) :
    cyclicPolygonVertex polygon vertexCount_pos vertex = polygon vertex := by
  simp [cyclicPolygonVertex, Nat.mod_eq_of_lt vertex.isLt]

@[simp] theorem cyclicPolygonVertex_succ_finVal {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount)
    (vertex : Fin vertexCount) :
    cyclicPolygonVertex polygon vertexCount_pos (vertex + 1) =
      polygon (finRotate vertexCount vertex) := by
  apply congrArg polygon
  apply Fin.ext
  simp [finRotate_apply, Fin.add_def]

theorem polygonSpline_eq_lineMap_of_mem_edgeInterval {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount)
    (edge : Fin vertexCount) {parameter : ℝ}
    (parameter_mem : parameter ∈ Set.Icc (edge : ℝ) (edge + 1 : ℕ)) :
    polygonSpline polygon vertexCount_pos parameter =
      AffineMap.lineMap (polygon edge) (polygon (finRotate vertexCount edge))
        (parameter - edge) := by
  unfold polygonSpline
  let terms : ℕ → Plane := fun index ↦
    polygonHatWeight index parameter • cyclicPolygonVertex polygon vertexCount_pos index
  have edge_mem : (edge : ℕ) ∈ Finset.range (vertexCount + 1) :=
    Finset.mem_range.mpr (edge.isLt.trans (Nat.lt_succ_self vertexCount))
  rw [← Finset.sum_erase_add (Finset.range (vertexCount + 1)) terms edge_mem]
  have next_mem : (edge : ℕ) + 1 ∈
      (Finset.range (vertexCount + 1)).erase (edge : ℕ) := by
    simp only [Finset.mem_erase, Finset.mem_range]
    have edge_lt := edge.isLt
    omega
  rw [Finset.sum_eq_single_of_mem ((edge : ℕ) + 1) next_mem]
  · dsimp [terms]
    rw [polygonHatWeight_right_of_mem_unitInterval parameter_mem,
      polygonHatWeight_left_of_mem_unitInterval parameter_mem,
      cyclicPolygonVertex_succ_finVal, cyclicPolygonVertex_finVal,
      AffineMap.lineMap_apply_module]
    module
  · intro index index_mem index_ne_next
    have index_ne_edge : index ≠ (edge : ℕ) := Finset.ne_of_mem_erase index_mem
    dsimp [terms]
    rw [polygonHatWeight_eq_zero_of_mem_unitInterval_of_ne parameter_mem
      index_ne_edge index_ne_next, zero_smul]

noncomputable def polygonAddCircleMap {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    AddCircle (vertexCount : ℝ) → Plane := by
  letI : Fact (0 < (vertexCount : ℝ)) := ⟨Nat.cast_pos.mpr vertexCount_pos⟩
  exact AddCircle.liftIco (vertexCount : ℝ) 0 (polygonSpline polygon vertexCount_pos)

theorem continuous_polygonAddCircleMap {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    Continuous (polygonAddCircleMap polygon vertexCount_pos) := by
  unfold polygonAddCircleMap
  letI : Fact (0 < (vertexCount : ℝ)) := ⟨Nat.cast_pos.mpr vertexCount_pos⟩
  apply AddCircle.liftIco_zero_continuous
  · rw [polygonSpline_zero, polygonSpline_vertexCount]
  · exact (continuous_polygonSpline polygon vertexCount_pos).continuousOn

theorem polygonAddCircleMap_coe_apply {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount)
    {parameter : ℝ} (parameter_mem : parameter ∈ Set.Ico 0 (vertexCount : ℝ)) :
    polygonAddCircleMap polygon vertexCount_pos
      (parameter : AddCircle (vertexCount : ℝ)) =
        polygonSpline polygon vertexCount_pos parameter := by
  unfold polygonAddCircleMap
  letI : Fact (0 < (vertexCount : ℝ)) := ⟨Nat.cast_pos.mpr vertexCount_pos⟩
  exact AddCircle.liftIco_zero_coe_apply parameter_mem

noncomputable def polygonCircleMap {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    Circle → Plane := fun point ↦
  polygonAddCircleMap polygon vertexCount_pos
    ((AddCircle.homeomorphCircle (Nat.cast_ne_zero.mpr vertexCount_pos.ne')).symm point)

theorem continuous_polygonCircleMap {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    Continuous (polygonCircleMap polygon vertexCount_pos) :=
  (continuous_polygonAddCircleMap polygon vertexCount_pos).comp
    (AddCircle.homeomorphCircle
      (Nat.cast_ne_zero.mpr vertexCount_pos.ne')).symm.continuous

noncomputable def polygonParameterEdge {vertexCount : ℕ} (parameter : ℝ)
    (parameter_mem : parameter ∈ Set.Ico 0 (vertexCount : ℝ)) : Fin vertexCount :=
  ⟨⌊parameter⌋₊, (Nat.floor_lt parameter_mem.1).mpr parameter_mem.2⟩

theorem polygonParameter_mem_edgeInterval {vertexCount : ℕ} {parameter : ℝ}
    (parameter_mem : parameter ∈ Set.Ico 0 (vertexCount : ℝ)) :
    parameter ∈ Set.Icc (polygonParameterEdge parameter parameter_mem : ℝ)
      (polygonParameterEdge parameter parameter_mem + 1 : ℕ) := by
  change (⌊parameter⌋₊ : ℝ) ≤ parameter ∧
    parameter ≤ ((⌊parameter⌋₊ + 1 : ℕ) : ℝ)
  norm_num [Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.floor_le parameter_mem.1, (Nat.lt_floor_add_one parameter).le⟩

theorem polygonParameter_sub_edge_mem_Ico {vertexCount : ℕ} {parameter : ℝ}
    (parameter_mem : parameter ∈ Set.Ico 0 (vertexCount : ℝ)) :
    parameter - (polygonParameterEdge parameter parameter_mem : ℕ) ∈ Set.Ico 0 1 := by
  change 0 ≤ parameter - (⌊parameter⌋₊ : ℝ) ∧
    parameter - (⌊parameter⌋₊ : ℝ) < 1
  exact ⟨sub_nonneg.mpr (Nat.floor_le parameter_mem.1), by
    linarith [Nat.lt_floor_add_one parameter]⟩

theorem polygonAddCircleMap_range_subset_boundary {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    Set.range (polygonAddCircleMap polygon vertexCount_pos) ⊆ polygon.boundary ℝ := by
  letI : Fact (0 < (vertexCount : ℝ)) := ⟨Nat.cast_pos.mpr vertexCount_pos⟩
  rintro point ⟨circlePoint, rfl⟩
  obtain ⟨parameter, parameter_mem, parameter_coe⟩ := AddCircle.eq_coe_Ico circlePoint
  let edge := polygonParameterEdge parameter parameter_mem
  have parameter_edge_mem := polygonParameter_mem_edgeInterval parameter_mem
  rw [← parameter_coe, polygonAddCircleMap_coe_apply polygon vertexCount_pos parameter_mem,
    polygonSpline_eq_lineMap_of_mem_edgeInterval polygon vertexCount_pos edge
      parameter_edge_mem]
  rw [Polygon.boundary]
  apply Set.mem_iUnion_of_mem edge
  exact ⟨parameter - (edge : ℕ),
    Set.Ico_subset_Icc_self (polygonParameter_sub_edge_mem_Ico parameter_mem), rfl⟩

theorem polygonBoundary_subset_polygonAddCircleMap_range {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    polygon.boundary ℝ ⊆ Set.range (polygonAddCircleMap polygon vertexCount_pos) := by
  letI : Fact (0 < (vertexCount : ℝ)) := ⟨Nat.cast_pos.mpr vertexCount_pos⟩
  intro point point_mem
  rw [Polygon.boundary, Set.mem_iUnion] at point_mem
  obtain ⟨edge, scale, scale_mem, rfl⟩ := point_mem
  by_cases scale_eq_one : scale = 1
  · subst scale
    rw [AffineMap.lineMap_apply_one]
    let nextEdge := finRotate vertexCount edge
    have parameter_mem : (nextEdge : ℝ) ∈ Set.Ico 0 (vertexCount : ℝ) := by
      exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr nextEdge.isLt⟩
    refine ⟨((nextEdge : ℝ) : AddCircle (vertexCount : ℝ)), ?_⟩
    rw [polygonAddCircleMap_coe_apply polygon vertexCount_pos parameter_mem]
    have nextEdge_interval : (nextEdge : ℝ) ∈
        Set.Icc (nextEdge : ℝ) (nextEdge + 1 : ℕ) := by
      constructor
      · rfl
      · norm_num [Nat.cast_add, Nat.cast_one]
    rw [polygonSpline_eq_lineMap_of_mem_edgeInterval polygon vertexCount_pos nextEdge
      nextEdge_interval]
    simp [nextEdge, finRotate_apply]
  · have scale_lt_one : scale < 1 := lt_of_le_of_ne scale_mem.2 scale_eq_one
    let parameter : ℝ := edge + scale
    have parameter_mem : parameter ∈ Set.Ico 0 (vertexCount : ℝ) := by
      constructor
      · dsimp [parameter]
        exact add_nonneg (Nat.cast_nonneg _) scale_mem.1
      · have edge_succ_le : (edge : ℕ) + 1 ≤ vertexCount := edge.isLt
        have edge_succ_le_real : (edge : ℝ) + 1 ≤ (vertexCount : ℝ) := by
          exact_mod_cast edge_succ_le
        dsimp [parameter]
        linarith
    refine ⟨(parameter : AddCircle (vertexCount : ℝ)), ?_⟩
    rw [polygonAddCircleMap_coe_apply polygon vertexCount_pos parameter_mem]
    have parameter_interval : parameter ∈ Set.Icc (edge : ℝ) (edge + 1 : ℕ) := by
      dsimp [parameter]
      norm_num [Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith [scale_mem.1], by linarith [scale_mem.2]⟩
    rw [polygonSpline_eq_lineMap_of_mem_edgeInterval polygon vertexCount_pos edge
      parameter_interval]
    congr 1
    dsimp [parameter]
    ring

theorem polygonAddCircleMap_range {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    Set.range (polygonAddCircleMap polygon vertexCount_pos) = polygon.boundary ℝ :=
  Set.Subset.antisymm (polygonAddCircleMap_range_subset_boundary polygon vertexCount_pos)
    (polygonBoundary_subset_polygonAddCircleMap_range polygon vertexCount_pos)

theorem SimplePolygonData.polygonAddCircleMap_injective {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon) :
    Function.Injective (polygonAddCircleMap polygon (by
      have := simple.three_le
      omega : 0 < vertexCount)) := by
  let vertexCount_pos : 0 < vertexCount := by
    have := simple.three_le
    omega
  letI : Fact (0 < (vertexCount : ℝ)) := ⟨Nat.cast_pos.mpr vertexCount_pos⟩
  intro firstPoint secondPoint image_eq
  obtain ⟨firstParameter, firstParameter_mem, firstParameter_coe⟩ :=
    AddCircle.eq_coe_Ico firstPoint
  obtain ⟨secondParameter, secondParameter_mem, secondParameter_coe⟩ :=
    AddCircle.eq_coe_Ico secondPoint
  let firstEdge := polygonParameterEdge firstParameter firstParameter_mem
  let secondEdge := polygonParameterEdge secondParameter secondParameter_mem
  let firstScale : ℝ := firstParameter - (firstEdge : ℕ)
  let secondScale : ℝ := secondParameter - (secondEdge : ℕ)
  have firstScale_mem : firstScale ∈ Set.Ico (0 : ℝ) 1 :=
    polygonParameter_sub_edge_mem_Ico firstParameter_mem
  have secondScale_mem : secondScale ∈ Set.Ico (0 : ℝ) 1 :=
    polygonParameter_sub_edge_mem_Ico secondParameter_mem
  have lineMap_eq :
      AffineMap.lineMap (polygon firstEdge) (polygon (finRotate vertexCount firstEdge))
          firstScale =
        AffineMap.lineMap (polygon secondEdge) (polygon (finRotate vertexCount secondEdge))
          secondScale := by
    rw [← firstParameter_coe, ← secondParameter_coe,
      polygonAddCircleMap_coe_apply polygon vertexCount_pos firstParameter_mem,
      polygonAddCircleMap_coe_apply polygon vertexCount_pos secondParameter_mem,
      polygonSpline_eq_lineMap_of_mem_edgeInterval polygon vertexCount_pos firstEdge
        (polygonParameter_mem_edgeInterval firstParameter_mem),
      polygonSpline_eq_lineMap_of_mem_edgeInterval polygon vertexCount_pos secondEdge
        (polygonParameter_mem_edgeInterval secondParameter_mem)] at image_eq
    exact image_eq
  have point_mem_both :
      AffineMap.lineMap (polygon firstEdge) (polygon (finRotate vertexCount firstEdge))
          firstScale ∈
        polygon.edgeSet ℝ firstEdge ∩ polygon.edgeSet ℝ secondEdge := by
    constructor
    · exact ⟨firstScale, Set.Ico_subset_Icc_self firstScale_mem, rfl⟩
    · exact ⟨secondScale, Set.Ico_subset_Icc_self secondScale_mem, lineMap_eq.symm⟩
  rw [simple.edge_intersection firstEdge secondEdge] at point_mem_both
  have parameters_eq : firstParameter = secondParameter := by
    split at point_mem_both
    next edges_eq =>
      have lineMap_eq_same :
          AffineMap.lineMap (polygon firstEdge) (polygon (finRotate vertexCount firstEdge))
              firstScale =
            AffineMap.lineMap (polygon firstEdge) (polygon (finRotate vertexCount firstEdge))
              secondScale := by
        simpa [← edges_eq] using lineMap_eq
      have scales_eq : firstScale = secondScale :=
        AffineMap.lineMap_injective ℝ (simple.edges_nondegenerate firstEdge) lineMap_eq_same
      have edge_cast_eq : (firstEdge : ℝ) = (secondEdge : ℝ) :=
        congrArg (fun edge : Fin vertexCount ↦ (edge : ℝ)) edges_eq
      dsimp [firstScale, secondScale] at scales_eq
      linarith
    next edges_ne =>
      split at point_mem_both
      next first_next =>
        simp only [Set.mem_singleton_iff] at point_mem_both
        have firstScale_eq_one : firstScale = 1 := by
          apply AffineMap.lineMap_injective ℝ (simple.edges_nondegenerate firstEdge)
          simpa [AffineMap.lineMap_apply_one, first_next] using point_mem_both
        exact (ne_of_lt firstScale_mem.2 firstScale_eq_one).elim
      next not_first_next =>
        split at point_mem_both
        next second_next =>
          simp only [Set.mem_singleton_iff] at point_mem_both
          have secondScale_eq_one : secondScale = 1 := by
            apply AffineMap.lineMap_injective ℝ (simple.edges_nondegenerate secondEdge)
            simpa [AffineMap.lineMap_apply_one, second_next] using
              lineMap_eq.symm.trans point_mem_both
          exact (ne_of_lt secondScale_mem.2 secondScale_eq_one).elim
        next not_second_next => exact point_mem_both.elim
  calc
    firstPoint = (firstParameter : AddCircle (vertexCount : ℝ)) := firstParameter_coe.symm
    _ = (secondParameter : AddCircle (vertexCount : ℝ)) := congrArg _ parameters_eq
    _ = secondPoint := secondParameter_coe

theorem SimplePolygonData.polygonCircleMap_injective {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon) :
    Function.Injective (polygonCircleMap polygon (by
      have := simple.three_le
      omega : 0 < vertexCount)) := by
  let vertexCount_pos : 0 < vertexCount := by
    have := simple.three_le
    omega
  exact simple.polygonAddCircleMap_injective.comp
    (AddCircle.homeomorphCircle
      (Nat.cast_ne_zero.mpr vertexCount_pos.ne')).symm.injective

theorem polygonCircleMap_range {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    Set.range (polygonCircleMap polygon vertexCount_pos) = polygon.boundary ℝ := by
  let circleEquiv :=
    AddCircle.homeomorphCircle (Nat.cast_ne_zero.mpr vertexCount_pos.ne')
  apply Set.Subset.antisymm
  · rintro point ⟨circlePoint, rfl⟩
    apply polygonAddCircleMap_range_subset_boundary polygon vertexCount_pos
    exact ⟨circleEquiv.symm circlePoint, rfl⟩
  · intro point point_mem
    obtain ⟨addCirclePoint, point_eq⟩ :=
      polygonBoundary_subset_polygonAddCircleMap_range polygon vertexCount_pos point_mem
    refine ⟨circleEquiv addCirclePoint, ?_⟩
    simpa [polygonCircleMap, circleEquiv] using point_eq

noncomputable def polygonSphereMap {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    Metric.sphere (0 : Plane) 1 → Plane := fun point ↦
  polygonCircleMap polygon vertexCount_pos
    (Submission.JordanCurveExt.Transport.sphereEquiv point)

theorem continuous_polygonSphereMap {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    Continuous (polygonSphereMap polygon vertexCount_pos) :=
  (continuous_polygonCircleMap polygon vertexCount_pos).comp
    Submission.JordanCurveExt.Transport.sphereEquiv.continuous

theorem SimplePolygonData.polygonSphereMap_injective {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon) :
    Function.Injective (polygonSphereMap polygon (by
      have := simple.three_le
      omega : 0 < vertexCount)) :=
  simple.polygonCircleMap_injective.comp
    Submission.JordanCurveExt.Transport.sphereEquiv.injective

theorem polygonSphereMap_range {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    Set.range (polygonSphereMap polygon vertexCount_pos) = polygon.boundary ℝ := by
  apply Set.Subset.antisymm
  · rintro point ⟨spherePoint, rfl⟩
    rw [← polygonCircleMap_range polygon vertexCount_pos]
    exact ⟨Submission.JordanCurveExt.Transport.sphereEquiv spherePoint, rfl⟩
  · intro point point_mem
    rw [← polygonCircleMap_range polygon vertexCount_pos] at point_mem
    obtain ⟨circlePoint, rfl⟩ := point_mem
    refine ⟨Submission.JordanCurveExt.Transport.sphereEquiv.symm circlePoint, ?_⟩
    simp [polygonSphereMap]

theorem SimplePolygonData.polygonBoundary_component_card_eq_two {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon) :
    Nat.card (ConnectedComponents ((polygon.boundary ℝ)ᶜ : Set Plane)) = 2 := by
  let vertexCount_pos : 0 < vertexCount := by
    have := simple.three_le
    omega
  have component_card := Submission.JordanCurveExt.jordan_curve
    (polygonSphereMap polygon vertexCount_pos)
    (continuous_polygonSphereMap polygon vertexCount_pos)
    simple.polygonSphereMap_injective
  rwa [polygonSphereMap_range polygon vertexCount_pos] at component_card

noncomputable def verticalUnit : Plane := EuclideanSpace.single (1 : Fin 2) 1

noncomputable def planeShear (slope : ℝ) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.transvection
    (f := EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2))
    (v := slope • verticalUnit) (by simp [verticalUnit])).toContinuousLinearEquiv

@[simp] theorem planeShear_planeX (slope : ℝ) (point : Plane) :
    planeX (planeShear slope point) = planeX point := by
  change planeX (LinearEquiv.transvection (by simp [verticalUnit] :
    EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2) (slope • verticalUnit) = 0) point) = _
  rw [LinearEquiv.transvection.apply]
  simp [planeX, verticalUnit]

@[simp] theorem planeShear_planeY (slope : ℝ) (point : Plane) :
    planeY (planeShear slope point) = planeY point + slope * planeX point := by
  change planeY (LinearEquiv.transvection (by simp [verticalUnit] :
    EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2) (slope • verticalUnit) = 0) point) = _
  rw [LinearEquiv.transvection.apply]
  simp [planeX, planeY, verticalUnit]
  ring

noncomputable def shearPolygon {vertexCount : ℕ} (slope : ℝ)
    (polygon : Polygon Plane vertexCount) : Polygon Plane vertexCount :=
  ⟨fun vertex ↦ planeShear slope (polygon vertex)⟩

@[simp] theorem shearPolygon_apply {vertexCount : ℕ} (slope : ℝ)
    (polygon : Polygon Plane vertexCount) (vertex : Fin vertexCount) :
    shearPolygon slope polygon vertex = planeShear slope (polygon vertex) := rfl

theorem shearPolygon_edgeSet {vertexCount : ℕ} (slope : ℝ)
    (polygon : Polygon Plane vertexCount) (edge : Fin vertexCount) :
    (shearPolygon slope polygon).edgeSet ℝ edge =
      planeShear slope '' polygon.edgeSet ℝ edge := by
  change affineSegment ℝ (planeShear slope (polygon edge))
      (planeShear slope (polygon (finRotate vertexCount edge))) =
    planeShear slope '' affineSegment ℝ (polygon edge)
      (polygon (finRotate vertexCount edge))
  simpa using (affineSegment_image
    (planeShear slope).toContinuousLinearMap.toLinearMap.toAffineMap
    (polygon edge) (polygon (finRotate vertexCount edge))).symm

theorem shearPolygon_boundary {vertexCount : ℕ} (slope : ℝ)
    (polygon : Polygon Plane vertexCount) :
    (shearPolygon slope polygon).boundary ℝ = planeShear slope '' polygon.boundary ℝ := by
  simp only [Polygon.boundary, shearPolygon_edgeSet, Set.image_iUnion]

theorem SimplePolygonData.shear {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) (slope : ℝ) :
    SimplePolygonData (shearPolygon slope polygon) := by
  refine {
    three_le := simple.three_le
    vertices_injective := (planeShear slope).injective.comp simple.vertices_injective
    edges_nondegenerate := ?_
    edge_intersection := ?_ }
  · intro edge vertices_eq
    exact simple.edges_nondegenerate edge ((planeShear slope).injective vertices_eq)
  · intro first second
    rw [shearPolygon_edgeSet, shearPolygon_edgeSet,
      ← Set.image_inter (planeShear slope).injective, simple.edge_intersection]
    split
    next same => simp [same]
    next different =>
      split
      next adjacent => simp
      next not_adjacent =>
        split <;> simp

noncomputable def polygonEdgeBadSlope {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (edge : Fin vertexCount) : ℝ :=
  if planeX (polygon (finRotate vertexCount edge)) = planeX (polygon edge) then 0
  else (planeY (polygon edge) - planeY (polygon (finRotate vertexCount edge))) /
    (planeX (polygon (finRotate vertexCount edge)) - planeX (polygon edge))

noncomputable def polygonShearSlope {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : ℝ :=
  Classical.choose
    ((Set.finite_range (polygonEdgeBadSlope polygon)).countable.dense_compl ℝ).nonempty

theorem polygonShearSlope_not_bad {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (edge : Fin vertexCount) :
    polygonShearSlope polygon ≠ polygonEdgeBadSlope polygon edge := by
  intro equal
  have allowed := Classical.choose_spec
    ((Set.finite_range (polygonEdgeBadSlope polygon)).countable.dense_compl ℝ).nonempty
  exact allowed ⟨edge, equal.symm⟩

theorem SimplePolygonData.shear_nonhorizontal {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon)
    (edge : Fin vertexCount) :
    planeY (shearPolygon (polygonShearSlope polygon) polygon edge) ≠
      planeY (shearPolygon (polygonShearSlope polygon) polygon
        (finRotate vertexCount edge)) := by
  intro transformed_heights_eq
  let start := polygon edge
  let finish := polygon (finRotate vertexCount edge)
  let slope := polygonShearSlope polygon
  have shear_eq : planeY start + slope * planeX start =
      planeY finish + slope * planeX finish := by
    simpa [start, finish, slope] using transformed_heights_eq
  by_cases vertical : planeX finish = planeX start
  · have heights_eq : planeY start = planeY finish := by
      rw [vertical] at shear_eq
      linarith
    have vertices_eq : start = finish := by
      ext coordinate
      fin_cases coordinate
      · exact vertical.symm
      · exact heights_eq
    exact simple.edges_nondegenerate edge vertices_eq
  · have slope_bad : slope = polygonEdgeBadSlope polygon edge := by
      rw [polygonEdgeBadSlope, if_neg vertical]
      change slope = (planeY start - planeY finish) / (planeX finish - planeX start)
      apply (eq_div_iff (sub_ne_zero.mpr vertical)).2
      linarith
    exact polygonShearSlope_not_bad polygon edge slope_bad

theorem continuous_planeX : Continuous planeX := by
  unfold planeX
  fun_prop

theorem continuous_planeY : Continuous planeY := by
  unfold planeY
  fun_prop

def orientation (start finish point : Plane) : ℝ :=
  (planeX finish - planeX start) * (planeY point - planeY start) -
    (planeY finish - planeY start) * (planeX point - planeX start)

theorem orientation_ne_zero_of_affineIndependent {first common last : Plane}
    (independent : AffineIndependent ℝ ![common, first, last]) :
    orientation common first last ≠ 0 := by
  have vectors_independent := linearIndependent_vsub_pair_of_affineIndependent independent
  have first_vector_ne : first - common ≠ 0 := by
    simpa using vectors_independent.ne_zero (0 : Fin 2)
  intro orientation_zero
  by_cases x_ne : planeX first - planeX common ≠ 0
  · have combination_zero :
        (-(planeX last - planeX common)) • (first - common) +
            (planeX first - planeX common) • (last - common) = 0 := by
      apply PiLp.ext
      intro coordinate
      fin_cases coordinate <;> simp [planeX, planeY, orientation] at orientation_zero ⊢
      · ring
      · nlinarith
    have coefficients_zero :=
      (LinearIndependent.pair_iff.mp vectors_independent) _ _ combination_zero
    exact x_ne coefficients_zero.2
  · have x_zero : planeX first - planeX common = 0 := not_ne_iff.mp x_ne
    have y_ne : planeY first - planeY common ≠ 0 := by
      intro y_zero
      apply first_vector_ne
      apply PiLp.ext
      intro coordinate
      fin_cases coordinate <;> simp [planeX, planeY] at x_zero y_zero ⊢
      · exact x_zero
      · exact y_zero
    have last_x_zero : planeX last - planeX common = 0 := by
      simp [orientation, x_zero] at orientation_zero
      exact orientation_zero.resolve_left y_ne
    have combination_zero :
        (-(planeY last - planeY common)) • (first - common) +
            (planeY first - planeY common) • (last - common) = 0 := by
      apply PiLp.ext
      intro coordinate
      fin_cases coordinate <;> simp [planeX, planeY] at x_zero last_x_zero ⊢
      · rw [x_zero, last_x_zero]
        ring
      · ring
    have coefficients_zero :=
      (LinearIndependent.pair_iff.mp vectors_independent) _ _ combination_zero
    exact y_ne coefficients_zero.2

theorem planarTriangle_centroid_mem_interior (triangle : PlanarTriangle) :
    triangle.centroid ∈ triangle.interior := by
  rw [triangle.centroid_eq_affineCombination]
  apply (Affine.Simplex.affineCombination_mem_interior_iff (by simp)).2
  intro index
  simp [Finset.centroidWeights]
  norm_num

theorem planarTriangle_centroid_eq_average (triangle : PlanarTriangle) :
    triangle.centroid = (3 : ℝ)⁻¹ •
      (triangle.points 0 + triangle.points 1 + triangle.points 2) := by
  rw [triangle.centroid_eq_smul_sum_vsub_vadd 0, Fin.sum_univ_three]
  simp only [Fin.isValue, Nat.cast_ofNat, vsub_eq_sub, vadd_eq_add]
  module

theorem planarTriangle_centroid_planeY (triangle : PlanarTriangle) :
    3 * planeY triangle.centroid =
      planeY (triangle.points 0) + planeY (triangle.points 1) +
        planeY (triangle.points 2) := by
  rw [planarTriangle_centroid_eq_average]
  simp [planeY]
  ring

theorem planarTriangle_orientation_centroid_zero (triangle : PlanarTriangle) :
    3 * orientation (triangle.points 0) (triangle.points 1) triangle.centroid =
      orientation (triangle.points 0) (triangle.points 1) (triangle.points 2) := by
  rw [planarTriangle_centroid_eq_average]
  simp [orientation, planeX, planeY]
  ring

theorem planarTriangle_orientation_centroid_one (triangle : PlanarTriangle) :
    3 * orientation (triangle.points 1) (triangle.points 2) triangle.centroid =
      orientation (triangle.points 0) (triangle.points 1) (triangle.points 2) := by
  rw [planarTriangle_centroid_eq_average]
  simp [orientation, planeX, planeY]
  ring

theorem planarTriangle_orientation_centroid_two (triangle : PlanarTriangle) :
    3 * orientation (triangle.points 2) (triangle.points 0) triangle.centroid =
      orientation (triangle.points 0) (triangle.points 1) (triangle.points 2) := by
  rw [planarTriangle_centroid_eq_average]
  simp [orientation, planeX, planeY]
  ring

theorem odd_cyclic_upward_crossings_of_average {first second third average : ℝ}
    (average_eq : 3 * average = first + second + third)
    (not_all_average : ¬(first = average ∧ second = average ∧ third = average)) :
    Odd ((Finset.univ.filter fun index : Fin 3 =>
      (![first, second, third] index ≤ average ∧
        average < ![second, third, first] index)).card) := by
  by_cases first_low : first ≤ average
  · by_cases second_low : second ≤ average
    · by_cases third_low : third ≤ average
      · have first_eq : first = average := by nlinarith
        have second_eq : second = average := by nlinarith
        have third_eq : third = average := by nlinarith
        exact (not_all_average ⟨first_eq, second_eq, third_eq⟩).elim
      · have average_lt_third : average < third := lt_of_not_ge third_low
        rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![first, second, third] index ≤ average ∧
              average < ![second, third, first] index)) = {1} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low, average_lt_third]]
        simp
    · have average_lt_second : average < second := lt_of_not_ge second_low
      by_cases third_low : third ≤ average
      · rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![first, second, third] index ≤ average ∧
              average < ![second, third, first] index)) = {0} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low, average_lt_second]]
        simp
      · have average_lt_third : average < third := lt_of_not_ge third_low
        rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![first, second, third] index ≤ average ∧
              average < ![second, third, first] index)) = {0} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low,
            average_lt_second, average_lt_third]]
        simp
  · have average_lt_first : average < first := lt_of_not_ge first_low
    by_cases second_low : second ≤ average
    · by_cases third_low : third ≤ average
      · rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![first, second, third] index ≤ average ∧
              average < ![second, third, first] index)) = {2} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low, average_lt_first]]
        simp
      · have average_lt_third : average < third := lt_of_not_ge third_low
        rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![first, second, third] index ≤ average ∧
              average < ![second, third, first] index)) = {1} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low,
            average_lt_first, average_lt_third]]
        simp
    · have average_lt_second : average < second := lt_of_not_ge second_low
      by_cases third_low : third ≤ average
      · rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![first, second, third] index ≤ average ∧
              average < ![second, third, first] index)) = {2} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low,
            average_lt_first, average_lt_second]]
        simp
      · have average_lt_third : average < third := lt_of_not_ge third_low
        nlinarith

theorem odd_cyclic_downward_crossings_of_average {first second third average : ℝ}
    (average_eq : 3 * average = first + second + third)
    (not_all_average : ¬(first = average ∧ second = average ∧ third = average)) :
    Odd ((Finset.univ.filter fun index : Fin 3 =>
      (![second, third, first] index ≤ average ∧
        average < ![first, second, third] index)).card) := by
  by_cases first_low : first ≤ average
  · by_cases second_low : second ≤ average
    · by_cases third_low : third ≤ average
      · have first_eq : first = average := by nlinarith
        have second_eq : second = average := by nlinarith
        have third_eq : third = average := by nlinarith
        exact (not_all_average ⟨first_eq, second_eq, third_eq⟩).elim
      · have average_lt_third : average < third := lt_of_not_ge third_low
        rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![second, third, first] index ≤ average ∧
              average < ![first, second, third] index)) = {2} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low, average_lt_third]]
        simp
    · have average_lt_second : average < second := lt_of_not_ge second_low
      by_cases third_low : third ≤ average
      · rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![second, third, first] index ≤ average ∧
              average < ![first, second, third] index)) = {1} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low, average_lt_second]]
        simp
      · have average_lt_third : average < third := lt_of_not_ge third_low
        rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![second, third, first] index ≤ average ∧
              average < ![first, second, third] index)) = {2} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low,
            average_lt_second, average_lt_third]]
        simp
  · have average_lt_first : average < first := lt_of_not_ge first_low
    by_cases second_low : second ≤ average
    · by_cases third_low : third ≤ average
      · rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![second, third, first] index ≤ average ∧
              average < ![first, second, third] index)) = {0} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low, average_lt_first]]
        simp
      · have average_lt_third : average < third := lt_of_not_ge third_low
        rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![second, third, first] index ≤ average ∧
              average < ![first, second, third] index)) = {0} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low,
            average_lt_first, average_lt_third]]
        simp
    · have average_lt_second : average < second := lt_of_not_ge second_low
      by_cases third_low : third ≤ average
      · rw [show Finset.univ.filter (fun index : Fin 3 =>
            (![second, third, first] index ≤ average ∧
              average < ![first, second, third] index)) = {1} by
          ext index
          fin_cases index <;> simp [first_low, second_low, third_low,
            average_lt_first, average_lt_second]]
        simp
      · have average_lt_third : average < third := lt_of_not_ge third_low
        nlinarith

theorem continuous_orientation (start finish : Plane) :
    Continuous (orientation start finish) := by
  unfold orientation planeX planeY
  fun_prop

theorem orientation_swap (start finish point : Plane) :
    orientation finish start point = -orientation start finish point := by
  unfold orientation
  ring

def edgeStraddles {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (point : Plane) (edge : Fin vertexCount) : Prop :=
  let start := polygon edge
  let finish := polygon (finRotate vertexCount edge)
  (planeY start < planeY point ∧ planeY point < planeY finish) ∨
    (planeY finish < planeY point ∧ planeY point < planeY start)

theorem mem_affineSegment_of_straddles_orientation_eq_zero {start finish point : Plane}
    (straddles :
      (planeY start < planeY point ∧ planeY point < planeY finish) ∨
        (planeY finish < planeY point ∧ planeY point < planeY start))
    (orientation_eq : orientation start finish point = 0) :
    point ∈ affineSegment ℝ start finish := by
  rcases straddles with straddles | straddles
  · let scale := (planeY point - planeY start) / (planeY finish - planeY start)
    have denominator_pos : 0 < planeY finish - planeY start :=
      sub_pos.mpr (straddles.1.trans straddles.2)
    have denominator_ne : planeY finish - planeY start ≠ 0 := denominator_pos.ne'
    have scale_pos : 0 < scale := div_pos (sub_pos.mpr straddles.1) denominator_pos
    have scale_lt_one : scale < 1 := (div_lt_one denominator_pos).mpr (sub_lt_sub_right straddles.2 _)
    refine ⟨scale, ⟨scale_pos.le, scale_lt_one.le⟩, ?_⟩
    apply PiLp.ext
    intro coordinate
    fin_cases coordinate
    · dsimp [scale, planeX, planeY, orientation] at orientation_eq denominator_ne ⊢
      rw [AffineMap.lineMap_apply_module]
      dsimp
      field_simp [denominator_ne]
      linear_combination orientation_eq
    · dsimp [scale, planeY] at denominator_ne ⊢
      rw [AffineMap.lineMap_apply_module]
      dsimp
      field_simp [denominator_ne]
      ring
  · let scale := (planeY start - planeY point) / (planeY start - planeY finish)
    have denominator_pos : 0 < planeY start - planeY finish :=
      sub_pos.mpr (straddles.1.trans straddles.2)
    have denominator_ne : planeY start - planeY finish ≠ 0 := denominator_pos.ne'
    have scale_pos : 0 < scale := div_pos (sub_pos.mpr straddles.2) denominator_pos
    have scale_lt_one : scale < 1 := (div_lt_one denominator_pos).mpr (sub_lt_sub_left straddles.1 _)
    refine ⟨scale, ⟨scale_pos.le, scale_lt_one.le⟩, ?_⟩
    apply PiLp.ext
    intro coordinate
    fin_cases coordinate
    · dsimp [scale, planeX, planeY, orientation] at orientation_eq denominator_ne ⊢
      rw [AffineMap.lineMap_apply_module]
      dsimp
      field_simp [denominator_ne]
      linear_combination -1 * orientation_eq
    · dsimp [scale, planeY] at denominator_ne ⊢
      rw [AffineMap.lineMap_apply_module]
      dsimp
      field_simp [denominator_ne]
      ring

theorem orientation_eq_of_planeY_eq_start {start finish point : Plane}
    (height : planeY start = planeY point) :
    orientation start finish point =
      (planeY finish - planeY start) * (planeX start - planeX point) := by
  unfold orientation
  rw [← height]
  ring

theorem orientation_eq_of_planeY_eq_finish {start finish point : Plane}
    (height : planeY finish = planeY point) :
    orientation start finish point =
      (planeY finish - planeY start) * (planeX finish - planeX point) := by
  unfold orientation
  rw [← height]
  ring

theorem mem_affineSegment_of_orientation_eq_zero_of_planeY_mem_uIcc
    {start finish point : Plane} (nonhorizontal : planeY start ≠ planeY finish)
    (height_mem : planeY point ∈ Set.uIcc (planeY start) (planeY finish))
    (orientation_eq : orientation start finish point = 0) :
    point ∈ affineSegment ℝ start finish := by
  rw [Set.mem_uIcc] at height_mem
  rcases lt_or_gt_of_ne nonhorizontal with start_lt_finish | finish_lt_start
  · have height_bounds :
        planeY start ≤ planeY point ∧ planeY point ≤ planeY finish := by
      rcases height_mem with height_bounds | reverse_bounds
      · exact height_bounds
      · exact False.elim ((not_le_of_gt start_lt_finish) (reverse_bounds.1.trans reverse_bounds.2))
    let scale := (planeY point - planeY start) / (planeY finish - planeY start)
    have denominator_pos : 0 < planeY finish - planeY start := sub_pos.mpr start_lt_finish
    have denominator_ne : planeY finish - planeY start ≠ 0 := denominator_pos.ne'
    have scale_nonneg : 0 ≤ scale := div_nonneg (sub_nonneg.mpr height_bounds.1) denominator_pos.le
    have scale_le_one : scale ≤ 1 :=
      (div_le_one denominator_pos).mpr (sub_le_sub_right height_bounds.2 _)
    refine ⟨scale, ⟨scale_nonneg, scale_le_one⟩, ?_⟩
    apply PiLp.ext
    intro coordinate
    fin_cases coordinate
    · dsimp [scale, planeX, planeY, orientation] at orientation_eq denominator_ne ⊢
      rw [AffineMap.lineMap_apply_module]
      dsimp
      field_simp [denominator_ne]
      linear_combination orientation_eq
    · dsimp [scale, planeY] at denominator_ne ⊢
      rw [AffineMap.lineMap_apply_module]
      dsimp
      field_simp [denominator_ne]
      ring
  · have height_bounds :
        planeY finish ≤ planeY point ∧ planeY point ≤ planeY start := by
      rcases height_mem with reverse_bounds | height_bounds
      · exact False.elim ((not_le_of_gt finish_lt_start) (reverse_bounds.1.trans reverse_bounds.2))
      · exact height_bounds
    let scale := (planeY start - planeY point) / (planeY start - planeY finish)
    have denominator_pos : 0 < planeY start - planeY finish := sub_pos.mpr finish_lt_start
    have denominator_ne : planeY start - planeY finish ≠ 0 := denominator_pos.ne'
    have scale_nonneg : 0 ≤ scale := div_nonneg (sub_nonneg.mpr height_bounds.2) denominator_pos.le
    have scale_le_one : scale ≤ 1 :=
      (div_le_one denominator_pos).mpr (sub_le_sub_left height_bounds.1 _)
    refine ⟨scale, ⟨scale_nonneg, scale_le_one⟩, ?_⟩
    apply PiLp.ext
    intro coordinate
    fin_cases coordinate
    · dsimp [scale, planeX, planeY, orientation] at orientation_eq denominator_ne ⊢
      rw [AffineMap.lineMap_apply_module]
      dsimp
      field_simp [denominator_ne]
      linear_combination -1 * orientation_eq
    · dsimp [scale, planeY] at denominator_ne ⊢
      rw [AffineMap.lineMap_apply_module]
      dsimp
      field_simp [denominator_ne]
      ring

theorem orientation_ne_zero_of_not_mem_affineSegment {start finish point : Plane}
    (point_not_segment : point ∉ affineSegment ℝ start finish)
    (nonhorizontal : planeY start ≠ planeY finish)
    (height_mem : planeY point ∈ Set.uIcc (planeY start) (planeY finish)) :
    orientation start finish point ≠ 0 :=
  fun orientation_eq ↦ point_not_segment <|
    mem_affineSegment_of_orientation_eq_zero_of_planeY_mem_uIcc nonhorizontal
      height_mem orientation_eq

theorem mem_affineSegment_of_same_y_of_x_mem_uIcc {start finish point : Plane}
    (start_height : planeY start = planeY point)
    (finish_height : planeY finish = planeY point)
    (x_mem : planeX point ∈ Set.uIcc (planeX start) (planeX finish)) :
    point ∈ affineSegment ℝ start finish := by
  rw [Set.mem_uIcc] at x_mem
  by_cases same_x : planeX start = planeX finish
  · have point_x : planeX point = planeX start := by
      rcases x_mem with bounds | bounds
      · exact le_antisymm (by simpa [same_x] using bounds.2) bounds.1
      · exact le_antisymm bounds.2 (by simpa [same_x] using bounds.1)
    have point_eq_start : point = start := by
      apply PiLp.ext
      intro coordinate
      fin_cases coordinate
      · exact point_x
      · exact start_height.symm
    rw [point_eq_start]
    exact left_mem_affineSegment ℝ start finish
  · rcases lt_or_gt_of_ne same_x with start_lt_finish | finish_lt_start
    · have x_bounds : planeX start ≤ planeX point ∧ planeX point ≤ planeX finish := by
        rcases x_mem with bounds | reverse_bounds
        · exact bounds
        · exact False.elim ((not_le_of_gt start_lt_finish) (reverse_bounds.1.trans reverse_bounds.2))
      let scale := (planeX point - planeX start) / (planeX finish - planeX start)
      have denominator_pos : 0 < planeX finish - planeX start := sub_pos.mpr start_lt_finish
      have denominator_ne : planeX finish - planeX start ≠ 0 := denominator_pos.ne'
      have scale_nonneg : 0 ≤ scale := div_nonneg (sub_nonneg.mpr x_bounds.1) denominator_pos.le
      have scale_le_one : scale ≤ 1 :=
        (div_le_one denominator_pos).mpr (sub_le_sub_right x_bounds.2 _)
      refine ⟨scale, ⟨scale_nonneg, scale_le_one⟩, ?_⟩
      apply PiLp.ext
      intro coordinate
      fin_cases coordinate
      · dsimp [scale, planeX] at denominator_ne ⊢
        rw [AffineMap.lineMap_apply_module]
        dsimp
        field_simp [denominator_ne]
        ring
      · dsimp [planeY] at start_height finish_height ⊢
        rw [AffineMap.lineMap_apply_module]
        dsimp
        rw [start_height, finish_height]
        ring
    · have x_bounds : planeX finish ≤ planeX point ∧ planeX point ≤ planeX start := by
        rcases x_mem with reverse_bounds | bounds
        · exact False.elim ((not_le_of_gt finish_lt_start) (reverse_bounds.1.trans reverse_bounds.2))
        · exact bounds
      let scale := (planeX start - planeX point) / (planeX start - planeX finish)
      have denominator_pos : 0 < planeX start - planeX finish := sub_pos.mpr finish_lt_start
      have denominator_ne : planeX start - planeX finish ≠ 0 := denominator_pos.ne'
      have scale_nonneg : 0 ≤ scale := div_nonneg (sub_nonneg.mpr x_bounds.2) denominator_pos.le
      have scale_le_one : scale ≤ 1 :=
        (div_le_one denominator_pos).mpr (sub_le_sub_left x_bounds.1 _)
      refine ⟨scale, ⟨scale_nonneg, scale_le_one⟩, ?_⟩
      apply PiLp.ext
      intro coordinate
      fin_cases coordinate
      · dsimp [scale, planeX] at denominator_ne ⊢
        rw [AffineMap.lineMap_apply_module]
        dsimp
        field_simp [denominator_ne]
        ring
      · dsimp [planeY] at start_height finish_height ⊢
        rw [AffineMap.lineMap_apply_module]
        dsimp
        rw [start_height, finish_height]
        ring

def edgeCrosses {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (point : Plane) (edge : Fin vertexCount) : Prop :=
  let start := polygon edge
  let finish := polygon (finRotate vertexCount edge)
  (planeY start < planeY point ∧ planeY point < planeY finish ∧
      0 < orientation start finish point) ∨
    (planeY finish < planeY point ∧ planeY point < planeY start ∧
      orientation start finish point < 0)

def halfOpenSegmentCrosses (start finish point : Plane) : Prop :=
  (planeY start ≤ planeY point ∧ planeY point < planeY finish ∧
      0 < orientation start finish point) ∨
    (planeY finish ≤ planeY point ∧ planeY point < planeY start ∧
      orientation start finish point < 0)

theorem halfOpenSegmentCrosses_comm (start finish point : Plane) :
    halfOpenSegmentCrosses start finish point ↔
      halfOpenSegmentCrosses finish start point := by
  constructor
  · rintro (crosses_up | crosses_down)
    · exact Or.inr ⟨crosses_up.1, crosses_up.2.1, by
        rw [orientation_swap]
        linarith⟩
    · exact Or.inl ⟨crosses_down.1, crosses_down.2.1, by
        rw [orientation_swap]
        linarith⟩
  · rintro (crosses_down | crosses_up)
    · exact Or.inr ⟨crosses_down.1, crosses_down.2.1, by
        rw [orientation_swap] at crosses_down
        linarith⟩
    · exact Or.inl ⟨crosses_up.1, crosses_up.2.1, by
        rw [orientation_swap] at crosses_up
        linarith⟩

theorem halfOpenSegmentCrosses_iff_of_orientation_pos {start finish point : Plane}
    (orientation_pos : 0 < orientation start finish point) :
    halfOpenSegmentCrosses start finish point ↔
      planeY start ≤ planeY point ∧ planeY point < planeY finish := by
  constructor
  · rintro (⟨start_le, point_lt, _⟩ | ⟨_, _, orientation_neg⟩)
    · exact ⟨start_le, point_lt⟩
    · exact (not_lt_of_ge orientation_pos.le orientation_neg).elim
  · rintro ⟨start_le, point_lt⟩
    exact Or.inl ⟨start_le, point_lt, orientation_pos⟩

theorem halfOpenSegmentCrosses_iff_of_orientation_neg {start finish point : Plane}
    (orientation_neg : orientation start finish point < 0) :
    halfOpenSegmentCrosses start finish point ↔
      planeY finish ≤ planeY point ∧ planeY point < planeY start := by
  constructor
  · rintro (⟨_, _, orientation_pos⟩ | ⟨finish_le, point_lt, _⟩)
    · exact (not_lt_of_ge orientation_pos.le orientation_neg).elim
    · exact ⟨finish_le, point_lt⟩
  · rintro ⟨finish_le, point_lt⟩
    exact Or.inr ⟨finish_le, point_lt, orientation_neg⟩

def edgeCrossesHalfOpen {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (point : Plane) (edge : Fin vertexCount) : Prop :=
  halfOpenSegmentCrosses (polygon edge) (polygon (finRotate vertexCount edge)) point

noncomputable def crossingEdges {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (point : Plane) : Finset (Fin vertexCount) := by
  classical
  exact Finset.univ.filter (edgeCrosses polygon point)

def crossingParity {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (point : Plane) : Prop :=
  Odd (crossingEdges polygon point).card

noncomputable def halfOpenCrossingEdges {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (point : Plane) : Finset (Fin vertexCount) := by
  classical
  exact Finset.univ.filter (edgeCrossesHalfOpen polygon point)

def polygonParity {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (point : Plane) : Prop :=
  Odd (halfOpenCrossingEdges polygon point).card

theorem planarTriangle_centroid_polygonParity (triangle : PlanarTriangle) :
    polygonParity (Affine.Triangle.toPolygon triangle) triangle.centroid := by
  have points_eq : triangle.points =
      ![triangle.points 0, triangle.points 1, triangle.points 2] := List.ofFn_inj.mp rfl
  have triangle_independent :
      AffineIndependent ℝ ![triangle.points 0, triangle.points 1, triangle.points 2] := by
    simpa [← points_eq] using triangle.independent
  let determinant := orientation (triangle.points 0) (triangle.points 1) (triangle.points 2)
  have determinant_ne : determinant ≠ 0 :=
    orientation_ne_zero_of_affineIndependent triangle_independent
  have not_all_at_centroid :
      ¬(planeY (triangle.points 0) = planeY triangle.centroid ∧
        planeY (triangle.points 1) = planeY triangle.centroid ∧
        planeY (triangle.points 2) = planeY triangle.centroid) := by
    rintro ⟨first_height, second_height, third_height⟩
    apply determinant_ne
    simp [determinant, orientation, first_height, second_height, third_height]
  rcases (lt_or_gt_of_ne determinant_ne).symm with determinant_pos | determinant_neg
  · have orientation_zero_pos :
        0 < orientation (triangle.points 0) (triangle.points 1) triangle.centroid := by
      nlinarith [planarTriangle_orientation_centroid_zero triangle]
    have orientation_one_pos :
        0 < orientation (triangle.points 1) (triangle.points 2) triangle.centroid := by
      nlinarith [planarTriangle_orientation_centroid_one triangle]
    have orientation_two_pos :
        0 < orientation (triangle.points 2) (triangle.points 0) triangle.centroid := by
      nlinarith [planarTriangle_orientation_centroid_two triangle]
    have crossings_eq :
        halfOpenCrossingEdges (Affine.Triangle.toPolygon triangle) triangle.centroid =
          Finset.univ.filter fun index : Fin 3 =>
            (![planeY (triangle.points 0), planeY (triangle.points 1),
                planeY (triangle.points 2)] index ≤ planeY triangle.centroid ∧
              planeY triangle.centroid <
                ![planeY (triangle.points 1), planeY (triangle.points 2),
                  planeY (triangle.points 0)] index) := by
      ext edge
      simp only [halfOpenCrossingEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        edgeCrossesHalfOpen]
      fin_cases edge
      · change halfOpenSegmentCrosses (triangle.points 0) (triangle.points 1)
          triangle.centroid ↔ planeY (triangle.points 0) ≤ planeY triangle.centroid ∧
            planeY triangle.centroid < planeY (triangle.points 1)
        exact halfOpenSegmentCrosses_iff_of_orientation_pos orientation_zero_pos
      · change halfOpenSegmentCrosses (triangle.points 1) (triangle.points 2)
          triangle.centroid ↔ planeY (triangle.points 1) ≤ planeY triangle.centroid ∧
            planeY triangle.centroid < planeY (triangle.points 2)
        exact halfOpenSegmentCrosses_iff_of_orientation_pos orientation_one_pos
      · change halfOpenSegmentCrosses (triangle.points 2) (triangle.points 0)
          triangle.centroid ↔ planeY (triangle.points 2) ≤ planeY triangle.centroid ∧
            planeY triangle.centroid < planeY (triangle.points 0)
        exact halfOpenSegmentCrosses_iff_of_orientation_pos orientation_two_pos
    rw [polygonParity, crossings_eq]
    exact odd_cyclic_upward_crossings_of_average
      (planarTriangle_centroid_planeY triangle) not_all_at_centroid
  · have orientation_zero_neg :
        orientation (triangle.points 0) (triangle.points 1) triangle.centroid < 0 := by
      nlinarith [planarTriangle_orientation_centroid_zero triangle]
    have orientation_one_neg :
        orientation (triangle.points 1) (triangle.points 2) triangle.centroid < 0 := by
      nlinarith [planarTriangle_orientation_centroid_one triangle]
    have orientation_two_neg :
        orientation (triangle.points 2) (triangle.points 0) triangle.centroid < 0 := by
      nlinarith [planarTriangle_orientation_centroid_two triangle]
    have crossings_eq :
        halfOpenCrossingEdges (Affine.Triangle.toPolygon triangle) triangle.centroid =
          Finset.univ.filter fun index : Fin 3 =>
            (![planeY (triangle.points 1), planeY (triangle.points 2),
                planeY (triangle.points 0)] index ≤ planeY triangle.centroid ∧
              planeY triangle.centroid <
                ![planeY (triangle.points 0), planeY (triangle.points 1),
                  planeY (triangle.points 2)] index) := by
      ext edge
      simp only [halfOpenCrossingEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        edgeCrossesHalfOpen]
      fin_cases edge
      · change halfOpenSegmentCrosses (triangle.points 0) (triangle.points 1)
          triangle.centroid ↔ planeY (triangle.points 1) ≤ planeY triangle.centroid ∧
            planeY triangle.centroid < planeY (triangle.points 0)
        exact halfOpenSegmentCrosses_iff_of_orientation_neg orientation_zero_neg
      · change halfOpenSegmentCrosses (triangle.points 1) (triangle.points 2)
          triangle.centroid ↔ planeY (triangle.points 2) ≤ planeY triangle.centroid ∧
            planeY triangle.centroid < planeY (triangle.points 1)
        exact halfOpenSegmentCrosses_iff_of_orientation_neg orientation_one_neg
      · change halfOpenSegmentCrosses (triangle.points 2) (triangle.points 0)
          triangle.centroid ↔ planeY (triangle.points 0) ≤ planeY triangle.centroid ∧
            planeY triangle.centroid < planeY (triangle.points 2)
        exact halfOpenSegmentCrosses_iff_of_orientation_neg orientation_two_neg
    rw [polygonParity, crossings_eq]
    exact odd_cyclic_downward_crossings_of_average
      (planarTriangle_centroid_planeY triangle) not_all_at_centroid

noncomputable def parityBit (predicate : Prop) : ZMod 2 := by
  classical
  exact if predicate then 1 else 0

def levelRightVertex {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (point : Plane) (vertex : Fin vertexCount) : Prop :=
  planeY (polygon vertex) = planeY point ∧ planeX point < planeX (polygon vertex)

def levelRightTransition {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (point : Plane) (edge : Fin vertexCount) : Prop :=
  Xor (levelRightVertex polygon point edge)
    (levelRightVertex polygon point (finRotate vertexCount edge))

theorem levelRightVertex_iff_of_horizontal_edge {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_not_boundary : point ∉ polygon.boundary ℝ) (edge : Fin vertexCount)
    (start_level : planeY (polygon edge) = planeY point)
    (finish_level : planeY (polygon (finRotate vertexCount edge)) = planeY point) :
    levelRightVertex polygon point edge ↔
      levelRightVertex polygon point (finRotate vertexCount edge) := by
  simp only [levelRightVertex, start_level, finish_level, true_and]
  constructor
  · intro start_right
    by_contra finish_not_right
    have finish_le_point : planeX (polygon (finRotate vertexCount edge)) ≤ planeX point :=
      le_of_not_gt finish_not_right
    have point_mem_edge : point ∈ polygon.edgeSet ℝ edge :=
      mem_affineSegment_of_same_y_of_x_mem_uIcc start_level finish_level <|
        Set.mem_uIcc.mpr (Or.inr ⟨finish_le_point, start_right.le⟩)
    apply point_not_boundary
    rw [Polygon.boundary, Set.mem_iUnion]
    exact ⟨edge, point_mem_edge⟩
  · intro finish_right
    by_contra start_not_right
    have start_le_point : planeX (polygon edge) ≤ planeX point := le_of_not_gt start_not_right
    have point_mem_edge : point ∈ polygon.edgeSet ℝ edge :=
      mem_affineSegment_of_same_y_of_x_mem_uIcc start_level finish_level <|
        Set.mem_uIcc.mpr (Or.inl ⟨start_le_point, finish_right.le⟩)
    apply point_not_boundary
    rw [Polygon.boundary, Set.mem_iUnion]
    exact ⟨edge, point_mem_edge⟩

theorem parityBit_xor (left right : Prop) :
    parityBit (Xor left right) = parityBit left + parityBit right := by
  classical
  by_cases left_true : left <;> by_cases right_true : right
  · have two_eq_zero : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    simp only [parityBit, Xor, left_true, right_true, not_true_eq_false, ↓reduceIte]
    calc
      (0 : ZMod 2) = 2 := two_eq_zero.symm
      _ = 1 + 1 := by ring
  · simp [parityBit, Xor, left_true, right_true]
  · simp [parityBit, Xor, left_true, right_true]
  · simp [parityBit, Xor, left_true, right_true]

@[simp] theorem one_add_one_zmod_two : (1 : ZMod 2) + 1 = 0 := by
  calc
    (1 : ZMod 2) + 1 = 2 := by ring
    _ = 0 := ZMod.natCast_self 2

theorem cyclicTransitionSum_eq_zero {vertexCount : ℕ}
    (membership : Fin vertexCount → Prop) :
    ∑ edge, parityBit (Xor (membership edge)
      (membership (finRotate vertexCount edge))) = 0 := by
  classical
  simp_rw [parityBit_xor, Finset.sum_add_distrib]
  have rotated_sum :
      (∑ edge, parityBit (membership (finRotate vertexCount edge))) =
        ∑ edge, parityBit (membership edge) :=
    Equiv.sum_comp (finRotate vertexCount) (fun edge ↦ parityBit (membership edge))
  rw [rotated_sum]
  rw [← two_mul]
  let total : ZMod 2 := ∑ edge, parityBit (membership edge)
  change (2 : ZMod 2) * total = 0
  calc
    (2 : ZMod 2) * total = 0 * total := by rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2]
    _ = 0 := zero_mul total

theorem polygonParity_iff_crossingBitSum_eq_one {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (point : Plane) :
    polygonParity polygon point ↔
      (∑ edge, parityBit (edgeCrossesHalfOpen polygon point edge)) = 1 := by
  classical
  have bits_eq :
      (∑ edge, parityBit (edgeCrossesHalfOpen polygon point edge)) =
        ((halfOpenCrossingEdges polygon point).card : ZMod 2) := by
    simp [parityBit, halfOpenCrossingEdges, Finset.sum_boole]
  rw [polygonParity, ← ZMod.natCast_eq_one_iff_odd, ← bits_eq]

def RayGeneric {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (point : Plane) : Prop :=
  (∀ vertex, planeY point ≠ planeY (polygon vertex)) ∧
    ∀ edge, edgeStraddles polygon point edge →
      orientation (polygon edge) (polygon (finRotate vertexCount edge)) point ≠ 0

theorem rayGeneric_of_not_mem_boundary {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_not_boundary : point ∉ polygon.boundary ℝ)
    (vertex_generic : ∀ vertex, planeY point ≠ planeY (polygon vertex)) :
    RayGeneric polygon point := by
  refine ⟨vertex_generic, fun edge edge_straddles orientation_eq ↦ point_not_boundary ?_⟩
  rw [Polygon.boundary, Set.mem_iUnion]
  refine ⟨edge, ?_⟩
  exact mem_affineSegment_of_straddles_orientation_eq_zero
    (by simpa [edgeStraddles] using edge_straddles) orientation_eq

theorem edgeCrossesHalfOpen_iff_edgeCrosses_of_rayGeneric {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane} (point_generic : RayGeneric polygon point)
    (edge : Fin vertexCount) :
    edgeCrossesHalfOpen polygon point edge ↔ edgeCrosses polygon point edge := by
  let start := polygon edge
  let finish := polygon (finRotate vertexCount edge)
  have start_ne : planeY start ≠ planeY point := (point_generic.1 edge).symm
  have finish_ne : planeY finish ≠ planeY point :=
    (point_generic.1 (finRotate vertexCount edge)).symm
  have start_le_iff : planeY start ≤ planeY point ↔ planeY start < planeY point :=
    ⟨fun h ↦ lt_of_le_of_ne h start_ne, le_of_lt⟩
  have finish_le_iff : planeY finish ≤ planeY point ↔ planeY finish < planeY point :=
    ⟨fun h ↦ lt_of_le_of_ne h finish_ne, le_of_lt⟩
  simp only [edgeCrossesHalfOpen, edgeCrosses]
  change
    ((planeY start ≤ planeY point ∧ planeY point < planeY finish ∧
        0 < orientation start finish point) ∨
      (planeY finish ≤ planeY point ∧ planeY point < planeY start ∧
        orientation start finish point < 0)) ↔
    ((planeY start < planeY point ∧ planeY point < planeY finish ∧
        0 < orientation start finish point) ∨
      (planeY finish < planeY point ∧ planeY point < planeY start ∧
        orientation start finish point < 0))
  simp only [start_le_iff, finish_le_iff]

theorem polygonParity_iff_crossingParity_of_rayGeneric {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane} (point_generic : RayGeneric polygon point) :
    polygonParity polygon point ↔ crossingParity polygon point := by
  have edges_eq : halfOpenCrossingEdges polygon point = crossingEdges polygon point := by
    ext edge
    simp only [halfOpenCrossingEdges, crossingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact edgeCrossesHalfOpen_iff_edgeCrosses_of_rayGeneric polygon point_generic edge
  simp [polygonParity, crossingParity, edges_eq]

def polygonInside {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) : Set Plane :=
  (polygon.boundary ℝ)ᶜ ∩ {point | polygonParity polygon point}

def polygonOutside {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) : Set Plane :=
  (polygon.boundary ℝ)ᶜ ∩ {point | ¬polygonParity polygon point}

theorem polygonBoundary_isClosed {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) :
    IsClosed (polygon.boundary ℝ) := by
  rw [Polygon.boundary]
  apply isClosed_iUnion_of_finite
  intro edge
  rw [Polygon.edgeSet_eq_image_edgePath]
  exact (isCompact_Icc.image
    (polygon.edgePath ℝ edge).continuous_of_finiteDimensional).isClosed

theorem affineSegment_interior_eq_empty (start finish : Plane) :
    interior (affineSegment ℝ start finish) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  intro segment_interior_nonempty
  have span_eq_top : affineSpan ℝ ({start, finish} : Set Plane) = ⊤ := by
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mp
    rw [convexHull_pair, ← affineSegment_eq_segment]
    exact segment_interior_nonempty
  have direction_eq_top := congrArg AffineSubspace.direction span_eq_top
  rw [direction_affineSpan, vectorSpan_pair, AffineSubspace.direction_top] at direction_eq_top
  have rank_le_one :=
    finrank_span_le_card (R := ℝ) (M := Plane) ({start -ᵥ finish} : Set Plane)
  simp only [Set.toFinset_singleton, Finset.card_singleton] at rank_le_one
  rw [direction_eq_top, finrank_top, finrank_euclideanSpace] at rank_le_one
  norm_num at rank_le_one

theorem affineSegment_isCompact (start finish : Plane) :
    IsCompact (affineSegment ℝ start finish) := by
  rw [affineSegment_eq_segment, segment_eq_image_lineMap]
  exact isCompact_Icc.image (by fun_prop)

theorem planeY_lineMap (left right : Plane) (scale : ℝ) :
    planeY (AffineMap.lineMap left right scale) =
      (1 - scale) * planeY left + scale * planeY right := by
  simp [planeY, AffineMap.lineMap_apply_module]

theorem orientation_eq_zero_of_mem_affineSegment {start finish point : Plane}
    (point_mem : point ∈ affineSegment ℝ start finish) :
    orientation start finish point = 0 := by
  rw [affineSegment_eq_segment] at point_mem
  rcases point_mem with ⟨leftWeight, rightWeight, _, _, weights_sum, rfl⟩
  have point_x : planeX (leftWeight • start + rightWeight • finish) =
      leftWeight * planeX start + rightWeight * planeX finish := by
    simp [planeX]
  have point_y : planeY (leftWeight • start + rightWeight • finish) =
      leftWeight * planeY start + rightWeight * planeY finish := by
    simp [planeY]
  rw [orientation, point_x, point_y]
  have rightWeight_eq : rightWeight = 1 - leftWeight := by linarith
  rw [rightWeight_eq]
  ring

theorem planeY_straddles_of_mem_openSegment {start finish point : Plane}
    (point_mem : point ∈ openSegment ℝ start finish)
    (nonhorizontal : planeY start ≠ planeY finish) :
    (planeY start < planeY point ∧ planeY point < planeY finish) ∨
      (planeY finish < planeY point ∧ planeY point < planeY start) := by
  rcases point_mem with ⟨leftWeight, rightWeight, left_pos, right_pos, weights_sum, rfl⟩
  have point_y : planeY (leftWeight • start + rightWeight • finish) =
      leftWeight * planeY start + rightWeight * planeY finish := by
    simp [planeY]
  rw [point_y]
  rcases lt_or_gt_of_ne nonhorizontal with start_lt_finish | finish_lt_start
  · left
    have rightWeight_eq : rightWeight = 1 - leftWeight := by linarith
    have lower_difference :
        leftWeight * planeY start + rightWeight * planeY finish - planeY start =
          rightWeight * (planeY finish - planeY start) := by
      linear_combination planeY start * weights_sum
    have upper_difference :
        planeY finish - (leftWeight * planeY start + rightWeight * planeY finish) =
          leftWeight * (planeY finish - planeY start) := by
      rw [rightWeight_eq]
      ring
    have right_product_pos :
        0 < rightWeight * (planeY finish - planeY start) :=
      mul_pos right_pos (sub_pos.mpr start_lt_finish)
    have left_product_pos :
        0 < leftWeight * (planeY finish - planeY start) :=
      mul_pos left_pos (sub_pos.mpr start_lt_finish)
    constructor <;> nlinarith
  · right
    have rightWeight_eq : rightWeight = 1 - leftWeight := by linarith
    have lower_difference :
        leftWeight * planeY start + rightWeight * planeY finish - planeY finish =
          leftWeight * (planeY start - planeY finish) := by
      linear_combination planeY finish * weights_sum
    have upper_difference :
        planeY start - (leftWeight * planeY start + rightWeight * planeY finish) =
          rightWeight * (planeY start - planeY finish) := by
      rw [rightWeight_eq]
      ring
    have left_product_pos :
        0 < leftWeight * (planeY start - planeY finish) :=
      mul_pos left_pos (sub_pos.mpr finish_lt_start)
    have right_product_pos :
        0 < rightWeight * (planeY start - planeY finish) :=
      mul_pos right_pos (sub_pos.mpr finish_lt_start)
    constructor <;> nlinarith

theorem eq_of_mem_affineSegment_of_mem_affineSegment_of_planeY_eq_of_nonhorizontal
    {start finish first second : Plane}
    (first_mem : first ∈ affineSegment ℝ start finish)
    (second_mem : second ∈ affineSegment ℝ start finish)
    (same_height : planeY first = planeY second)
    (nonhorizontal : planeY start ≠ planeY finish) : first = second := by
  have first_orientation := orientation_eq_zero_of_mem_affineSegment first_mem
  have second_orientation := orientation_eq_zero_of_mem_affineSegment second_mem
  have height_difference_ne : planeY finish - planeY start ≠ 0 :=
    sub_ne_zero.mpr nonhorizontal.symm
  have x_difference_zero :
      (planeY finish - planeY start) * (planeX first - planeX second) = 0 := by
    calc
      (planeY finish - planeY start) * (planeX first - planeX second) =
          (planeX finish - planeX start) * (planeY first - planeY second) -
            (orientation start finish first - orientation start finish second) := by
        simp only [orientation]
        ring
      _ = 0 := by rw [first_orientation, second_orientation, same_height]; ring
  have same_x : planeX first = planeX second := by
    rw [mul_eq_zero] at x_difference_zero
    exact sub_eq_zero.mp (x_difference_zero.resolve_left height_difference_ne)
  apply PiLp.ext
  intro coordinate
  fin_cases coordinate
  · exact same_x
  · exact same_height

noncomputable def horizontalUnit : Plane := EuclideanSpace.single 0 1

theorem planeX_sub_smul_horizontalUnit (point : Plane) (distance : ℝ) :
    planeX (point - distance • horizontalUnit) = planeX point - distance := by
  simp [planeX, horizontalUnit]

theorem planeX_add_smul_horizontalUnit (point : Plane) (distance : ℝ) :
    planeX (point + distance • horizontalUnit) = planeX point + distance := by
  simp [planeX, horizontalUnit]

theorem planeY_sub_smul_horizontalUnit (point : Plane) (distance : ℝ) :
    planeY (point - distance • horizontalUnit) = planeY point := by
  simp [planeY, horizontalUnit]

theorem planeY_add_smul_horizontalUnit (point : Plane) (distance : ℝ) :
    planeY (point + distance • horizontalUnit) = planeY point := by
  simp [planeY, horizontalUnit]

theorem orientation_sub_smul_horizontalUnit (start finish point : Plane) (distance : ℝ) :
    orientation start finish (point - distance • horizontalUnit) =
      orientation start finish point + (planeY finish - planeY start) * distance := by
  simp [orientation, planeX_sub_smul_horizontalUnit, planeY_sub_smul_horizontalUnit]
  ring

theorem orientation_add_smul_horizontalUnit (start finish point : Plane) (distance : ℝ) :
    orientation start finish (point + distance • horizontalUnit) =
      orientation start finish point - (planeY finish - planeY start) * distance := by
  simp [orientation, planeX_add_smul_horizontalUnit, planeY_add_smul_horizontalUnit]
  ring

theorem edgeCrosses_horizontal_shifts_ne {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {edge : Fin vertexCount} {point : Plane}
    (point_mem : point ∈ openSegment ℝ (polygon edge)
      (polygon (finRotate vertexCount edge)))
    (nonhorizontal : planeY (polygon edge) ≠
      planeY (polygon (finRotate vertexCount edge)))
    {distance : ℝ} (distance_pos : 0 < distance) :
    edgeCrosses polygon (point - distance • horizontalUnit) edge ≠
      edgeCrosses polygon (point + distance • horizontalUnit) edge := by
  let start := polygon edge
  let finish := polygon (finRotate vertexCount edge)
  have point_straddles := planeY_straddles_of_mem_openSegment point_mem nonhorizontal
  have point_orientation : orientation start finish point = 0 := by
    apply orientation_eq_zero_of_mem_affineSegment
    simpa [start, finish, affineSegment_eq_segment] using
      openSegment_subset_segment ℝ _ _ point_mem
  have left_orientation :
      orientation start finish (point - distance • horizontalUnit) =
        (planeY finish - planeY start) * distance := by
    rw [orientation_sub_smul_horizontalUnit, point_orientation, zero_add]
  have right_orientation :
      orientation start finish (point + distance • horizontalUnit) =
        -(planeY finish - planeY start) * distance := by
    rw [orientation_add_smul_horizontalUnit, point_orientation, zero_sub]
    ring
  intro crossings_eq
  rcases point_straddles with upward | downward
  · have left_crosses : edgeCrosses polygon (point - distance • horizontalUnit) edge := by
      left
      refine ⟨?_, ?_, ?_⟩
      · simpa [start, planeY_sub_smul_horizontalUnit] using upward.1
      · simpa [finish, planeY_sub_smul_horizontalUnit] using upward.2
      · rw [left_orientation]
        exact mul_pos (sub_pos.mpr (upward.1.trans upward.2)) distance_pos
    have right_not_crosses : ¬edgeCrosses polygon (point + distance • horizontalUnit) edge := by
      rintro (right_up | right_down)
      · rw [right_orientation] at right_up
        have dy_pos : 0 < planeY finish - planeY start :=
          sub_pos.mpr (upward.1.trans upward.2)
        nlinarith
      · have point_lt_start : planeY point < planeY start := by
          simpa [start, planeY_add_smul_horizontalUnit] using right_down.2.1
        exact (not_lt_of_ge upward.1.le point_lt_start).elim
    exact right_not_crosses (crossings_eq ▸ left_crosses)
  · have left_crosses : edgeCrosses polygon (point - distance • horizontalUnit) edge := by
      right
      refine ⟨?_, ?_, ?_⟩
      · simpa [finish, planeY_sub_smul_horizontalUnit] using downward.1
      · simpa [start, planeY_sub_smul_horizontalUnit] using downward.2
      · rw [left_orientation]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr (downward.1.trans downward.2)) distance_pos
    have right_not_crosses : ¬edgeCrosses polygon (point + distance • horizontalUnit) edge := by
      rintro (right_up | right_down)
      · have point_lt_finish : planeY point < planeY finish := by
          simpa [finish, planeY_add_smul_horizontalUnit] using right_up.2.1
        exact (not_lt_of_ge downward.1.le point_lt_finish).elim
      · rw [right_orientation] at right_down
        have dy_neg : planeY finish - planeY start < 0 :=
          sub_neg.mpr (downward.1.trans downward.2)
        nlinarith
    exact right_not_crosses (crossings_eq ▸ left_crosses)

theorem horizontal_segment_inter_edge_of_edgeCrosses_ne {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {left right : Plane}
    (same_height : planeY left = planeY right) (edge : Fin vertexCount)
    (crossing_ne : edgeCrosses polygon left edge ≠ edgeCrosses polygon right edge) :
    (affineSegment ℝ left right ∩ polygon.edgeSet ℝ edge).Nonempty := by
  let start := polygon edge
  let finish := polygon (finRotate vertexCount edge)
  have intersection_of_crosses_not {first second : Plane}
      (same_height : planeY first = planeY second)
      (first_crosses : edgeCrosses polygon first edge)
      (second_not_crosses : ¬edgeCrosses polygon second edge) :
      (affineSegment ℝ first second ∩ polygon.edgeSet ℝ edge).Nonempty := by
    let along : ℝ → Plane := AffineMap.lineMap first second
    let signed : ℝ → ℝ := fun scale => orientation start finish (along scale)
    have signed_continuous : Continuous signed :=
      (continuous_orientation start finish).comp AffineMap.lineMap_continuous
    have along_height (scale : ℝ) : planeY (along scale) = planeY first := by
      rw [planeY_lineMap, same_height]
      ring
    rcases first_crosses with first_crosses | first_crosses
    · have second_orientation_nonpos : orientation start finish second ≤ 0 := by
        apply le_of_not_gt
        intro second_orientation_pos
        apply second_not_crosses
        exact Or.inl ⟨by simpa [start, finish, same_height] using first_crosses.1,
          by simpa [start, finish, same_height] using first_crosses.2.1,
          second_orientation_pos⟩
      have zero_between : (0 : ℝ) ∈ Set.Icc (signed 1) (signed 0) := by
        simpa [signed, along] using ⟨second_orientation_nonpos, first_crosses.2.2.le⟩
      obtain ⟨scale, scale_mem, signed_zero⟩ :=
        intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
          signed_continuous.continuousOn zero_between
      let point := along scale
      have point_mem_horizontal : point ∈ affineSegment ℝ first second := by
        simpa [affineSegment_eq_segment, point, along] using
          lineMap_mem_segment ℝ first second scale_mem
      have point_straddles :
          (planeY start < planeY point ∧ planeY point < planeY finish) ∨
            (planeY finish < planeY point ∧ planeY point < planeY start) := by
        change
          (planeY (polygon edge) < planeY point ∧
            planeY point < planeY (polygon (finRotate vertexCount edge))) ∨
          (planeY (polygon (finRotate vertexCount edge)) < planeY point ∧
            planeY point < planeY (polygon edge))
        rw [show planeY point = planeY first by exact along_height scale]
        exact Or.inl ⟨first_crosses.1, first_crosses.2.1⟩
      have point_mem_edge : point ∈ polygon.edgeSet ℝ edge := by
        change point ∈ affineSegment ℝ start finish
        apply mem_affineSegment_of_straddles_orientation_eq_zero point_straddles
        simpa [point, signed] using signed_zero
      exact ⟨point, point_mem_horizontal, point_mem_edge⟩
    · have second_orientation_nonneg : 0 ≤ orientation start finish second := by
        apply le_of_not_gt
        intro second_orientation_neg
        apply second_not_crosses
        exact Or.inr ⟨by simpa [start, finish, same_height] using first_crosses.1,
          by simpa [start, finish, same_height] using first_crosses.2.1,
          second_orientation_neg⟩
      have zero_between : (0 : ℝ) ∈ Set.Icc (signed 0) (signed 1) := by
        simpa [signed, along] using ⟨first_crosses.2.2.le, second_orientation_nonneg⟩
      obtain ⟨scale, scale_mem, signed_zero⟩ :=
        intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
          signed_continuous.continuousOn zero_between
      let point := along scale
      have point_mem_horizontal : point ∈ affineSegment ℝ first second := by
        simpa [affineSegment_eq_segment, point, along] using
          lineMap_mem_segment ℝ first second scale_mem
      have point_straddles :
          (planeY start < planeY point ∧ planeY point < planeY finish) ∨
            (planeY finish < planeY point ∧ planeY point < planeY start) := by
        change
          (planeY (polygon edge) < planeY point ∧
            planeY point < planeY (polygon (finRotate vertexCount edge))) ∨
          (planeY (polygon (finRotate vertexCount edge)) < planeY point ∧
            planeY point < planeY (polygon edge))
        rw [show planeY point = planeY first by exact along_height scale]
        exact Or.inr ⟨first_crosses.1, first_crosses.2.1⟩
      have point_mem_edge : point ∈ polygon.edgeSet ℝ edge := by
        change point ∈ affineSegment ℝ start finish
        apply mem_affineSegment_of_straddles_orientation_eq_zero point_straddles
        simpa [point, signed] using signed_zero
      exact ⟨point, point_mem_horizontal, point_mem_edge⟩
  by_cases left_crosses : edgeCrosses polygon left edge
  · have right_not_crosses : ¬edgeCrosses polygon right edge := by
      intro right_crosses
      exact crossing_ne (propext ⟨fun _ => right_crosses, fun _ => left_crosses⟩)
    exact intersection_of_crosses_not same_height left_crosses right_not_crosses
  · have right_crosses : edgeCrosses polygon right edge := by
      by_contra right_not_crosses
      exact crossing_ne (propext ⟨fun h => (left_crosses h).elim,
        fun h => (right_not_crosses h).elim⟩)
    simpa [affineSegment_comm ℝ right left] using
      intersection_of_crosses_not same_height.symm right_crosses left_crosses

theorem SimplePolygonData.mem_edgeSet_iff_of_mem_openSegment {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon)
    {edge second : Fin vertexCount} {point : Plane}
    (point_mem : point ∈ openSegment ℝ (polygon edge)
      (polygon (finRotate vertexCount edge))) :
    point ∈ polygon.edgeSet ℝ second ↔ second = edge := by
  constructor
  · intro point_mem_second
    by_contra second_ne
    have point_mem_both :
        point ∈ polygon.edgeSet ℝ edge ∩ polygon.edgeSet ℝ second :=
      ⟨by simpa [Polygon.edgeSet, affineSegment_eq_segment] using
        openSegment_subset_segment ℝ _ _ point_mem, point_mem_second⟩
    rw [simple.edge_intersection edge second, if_neg (Ne.symm second_ne)] at point_mem_both
    split at point_mem_both
    next edge_next =>
      simp only [Set.mem_singleton_iff] at point_mem_both
      have endpoint_mem : polygon (finRotate vertexCount edge) ∈
          openSegment ℝ (polygon edge) (polygon (finRotate vertexCount edge)) := by
        rw [point_mem_both, ← edge_next] at point_mem
        exact point_mem
      exact simple.edges_nondegenerate edge
        (right_mem_openSegment_iff.mp endpoint_mem)
    next not_edge_next =>
      split at point_mem_both
      next edge_previous =>
        simp only [Set.mem_singleton_iff] at point_mem_both
        have endpoint_mem : polygon edge ∈
            openSegment ℝ (polygon edge) (polygon (finRotate vertexCount edge)) := by
          rw [point_mem_both] at point_mem
          exact point_mem
        exact simple.edges_nondegenerate edge
          (left_mem_openSegment_iff.mp endpoint_mem)
      next not_edge_previous =>
        exact point_mem_both
  · rintro rfl
    simpa [Polygon.edgeSet, affineSegment_eq_segment] using
      openSegment_subset_segment ℝ _ _ point_mem

theorem SimplePolygonData.exists_ball_inter_boundary_eq_edgeSet {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon)
    {edge : Fin vertexCount} {point : Plane}
    (point_mem : point ∈ openSegment ℝ (polygon edge)
      (polygon (finRotate vertexCount edge))) :
    ∃ ε > 0, Metric.ball point ε ∩ polygon.boundary ℝ =
      Metric.ball point ε ∩ polygon.edgeSet ℝ edge := by
  let otherEdges : Set Plane :=
    ⋃ second : {index : Fin vertexCount // index ≠ edge}, polygon.edgeSet ℝ second
  have otherEdges_isClosed : IsClosed otherEdges := by
    apply isClosed_iUnion_of_finite
    intro second
    simpa [Polygon.edgeSet] using
      (affineSegment_isCompact (polygon second)
        (polygon (finRotate vertexCount second))).isClosed
  have point_not_otherEdges : point ∉ otherEdges := by
    change point ∉ ⋃ second : {index : Fin vertexCount // index ≠ edge},
      polygon.edgeSet ℝ second
    rw [Set.mem_iUnion]
    rintro ⟨second, point_mem_second⟩
    exact second.property
      ((simple.mem_edgeSet_iff_of_mem_openSegment point_mem).mp point_mem_second)
  obtain ⟨ε, ε_pos, ball_subset⟩ :=
    Metric.isOpen_iff.mp otherEdges_isClosed.isOpen_compl point point_not_otherEdges
  refine ⟨ε, ε_pos, Set.Subset.antisymm ?_ ?_⟩
  · rintro nearby ⟨nearby_mem_ball, nearby_mem_boundary⟩
    refine ⟨nearby_mem_ball, ?_⟩
    rw [Polygon.boundary, Set.mem_iUnion] at nearby_mem_boundary
    obtain ⟨second, nearby_mem_second⟩ := nearby_mem_boundary
    by_cases second_eq : second = edge
    · simpa [second_eq] using nearby_mem_second
    · have nearby_mem_otherEdges : nearby ∈ otherEdges := by
        change nearby ∈ ⋃ second : {index : Fin vertexCount // index ≠ edge},
          polygon.edgeSet ℝ second
        rw [Set.mem_iUnion]
        exact ⟨⟨second, second_eq⟩, nearby_mem_second⟩
      exact (ball_subset nearby_mem_ball nearby_mem_otherEdges).elim
  · rintro nearby ⟨nearby_mem_ball, nearby_mem_edge⟩
    exact ⟨nearby_mem_ball, by
      rw [Polygon.boundary]
      exact Set.mem_iUnion_of_mem edge nearby_mem_edge⟩

theorem SimplePolygonData.edgeCrosses_ne_iff_of_horizontal_boundary_intersection
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) {edge : Fin vertexCount} {point left right : Plane}
    (point_mem : point ∈ openSegment ℝ (polygon edge)
      (polygon (finRotate vertexCount edge)))
    (same_height : planeY left = planeY right)
    (boundary_intersection : affineSegment ℝ left right ∩ polygon.boundary ℝ = {point})
    (edge_crossing_ne : edgeCrosses polygon left edge ≠ edgeCrosses polygon right edge)
    (second : Fin vertexCount) :
    edgeCrosses polygon left second ≠ edgeCrosses polygon right second ↔ second = edge := by
  constructor
  · intro second_crossing_ne
    obtain ⟨candidate, candidate_mem_horizontal, candidate_mem_second⟩ :=
      horizontal_segment_inter_edge_of_edgeCrosses_ne polygon same_height second second_crossing_ne
    have candidate_mem_boundary : candidate ∈ polygon.boundary ℝ := by
      rw [Polygon.boundary]
      exact Set.mem_iUnion_of_mem second candidate_mem_second
    have candidate_eq : candidate = point := by
      have candidate_mem_singleton : candidate ∈ ({point} : Set Plane) := by
        rw [← boundary_intersection]
        exact ⟨candidate_mem_horizontal, candidate_mem_boundary⟩
      simpa using candidate_mem_singleton
    subst candidate
    exact (simple.mem_edgeSet_iff_of_mem_openSegment point_mem).mp candidate_mem_second
  · rintro rfl
    exact edge_crossing_ne

theorem parityBit_eq_add_one_of_ne (left right : Prop) (different : left ≠ right) :
    parityBit right = parityBit left + 1 := by
  by_cases left_true : left <;> by_cases right_true : right <;>
    simp [parityBit, left_true, right_true] at different ⊢

theorem zmod_two_add_one_eq_one_iff (value : ZMod 2) :
    value + 1 = 1 ↔ value ≠ 1 := by
  constructor
  · intro add_eq value_eq
    rw [value_eq] at add_eq
    have one_add_one : (1 : ZMod 2) + 1 = 0 := by
      change (2 : ZMod 2) = 0
      exact ZMod.natCast_self 2
    rw [one_add_one] at add_eq
    exact (zero_ne_one : (0 : ZMod 2) ≠ 1) add_eq
  · intro value_ne
    have val_ne_one : value.val ≠ 1 := by
      intro val_eq
      apply value_ne
      apply ZMod.val_injective 2
      rw [ZMod.val_one]
      exact val_eq
    have val_zero : value.val = 0 := by
      have val_lt := ZMod.val_lt value
      omega
    have value_zero : value = 0 := (ZMod.val_eq_zero value).mp val_zero
    simp [value_zero]

theorem SimplePolygonData.polygonParity_iff_not_of_horizontal_boundary_intersection
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) {edge : Fin vertexCount} {point left right : Plane}
    (point_mem : point ∈ openSegment ℝ (polygon edge)
      (polygon (finRotate vertexCount edge)))
    (same_height : planeY left = planeY right)
    (boundary_intersection : affineSegment ℝ left right ∩ polygon.boundary ℝ = {point})
    (edge_crossing_ne : edgeCrosses polygon left edge ≠ edgeCrosses polygon right edge)
    (left_generic : RayGeneric polygon left) (right_generic : RayGeneric polygon right) :
    polygonParity polygon right ↔ ¬polygonParity polygon left := by
  have crossing_ne_iff (second : Fin vertexCount) :
      edgeCrosses polygon left second ≠ edgeCrosses polygon right second ↔ second = edge :=
    simple.edgeCrosses_ne_iff_of_horizontal_boundary_intersection point_mem same_height
      boundary_intersection edge_crossing_ne second
  have halfOpen_ne_iff (second : Fin vertexCount) :
      edgeCrossesHalfOpen polygon left second ≠ edgeCrossesHalfOpen polygon right second ↔
        second = edge := by
    rw [propext (edgeCrossesHalfOpen_iff_edgeCrosses_of_rayGeneric polygon left_generic second),
      propext (edgeCrossesHalfOpen_iff_edgeCrosses_of_rayGeneric polygon right_generic second)]
    exact crossing_ne_iff second
  have bit_relation (second : Fin vertexCount) :
      parityBit (edgeCrossesHalfOpen polygon right second) =
        parityBit (edgeCrossesHalfOpen polygon left second) + if second = edge then 1 else 0 := by
    by_cases second_eq : second = edge
    · rw [if_pos second_eq]
      exact parityBit_eq_add_one_of_ne _ _ ((halfOpen_ne_iff second).mpr second_eq)
    · rw [if_neg second_eq, add_zero]
      congr 1
      exact not_ne_iff.mp fun crossing_ne =>
        second_eq ((halfOpen_ne_iff second).mp (Ne.symm crossing_ne))
  have sum_relation :
      (∑ second, parityBit (edgeCrossesHalfOpen polygon right second)) =
        (∑ second, parityBit (edgeCrossesHalfOpen polygon left second)) + 1 := by
    calc
      (∑ second, parityBit (edgeCrossesHalfOpen polygon right second)) =
          ∑ second, (parityBit (edgeCrossesHalfOpen polygon left second) +
            if second = edge then 1 else 0) := by
        exact Finset.sum_congr rfl fun second _ => bit_relation second
      _ = (∑ second, parityBit (edgeCrossesHalfOpen polygon left second)) +
          ∑ second, (if second = edge then 1 else 0) := Finset.sum_add_distrib
      _ = (∑ second, parityBit (edgeCrossesHalfOpen polygon left second)) + 1 := by simp
  rw [polygonParity_iff_crossingBitSum_eq_one,
    polygonParity_iff_crossingBitSum_eq_one, sum_relation,
    zmod_two_add_one_eq_one_iff]

theorem dist_sub_smul_horizontalUnit (point : Plane) {distance : ℝ}
    (distance_nonneg : 0 ≤ distance) :
    dist (point - distance • horizontalUnit) point = distance := by
  rw [dist_eq_norm]
  simp [horizontalUnit, norm_smul, Real.norm_eq_abs, abs_of_nonneg distance_nonneg]

theorem dist_add_smul_horizontalUnit (point : Plane) {distance : ℝ}
    (distance_nonneg : 0 ≤ distance) :
    dist (point + distance • horizontalUnit) point = distance := by
  rw [dist_eq_norm]
  simp [horizontalUnit, norm_smul, Real.norm_eq_abs, abs_of_nonneg distance_nonneg]

theorem planeY_eq_of_mem_affineSegment_of_endpoints_eq {left right candidate : Plane}
    (candidate_mem : candidate ∈ affineSegment ℝ left right)
    (same_height : planeY left = planeY right) : planeY candidate = planeY left := by
  rw [affineSegment_eq_segment, segment_eq_image_lineMap] at candidate_mem
  obtain ⟨scale, _, rfl⟩ := candidate_mem
  rw [planeY_lineMap, same_height]
  ring

theorem mem_affineSegment_horizontal_shifts (point : Plane) (distance : ℝ) :
    point ∈ affineSegment ℝ (point - distance • horizontalUnit)
      (point + distance • horizontalUnit) := by
  rw [affineSegment_eq_segment]
  convert midpoint_mem_segment (𝕜 := ℝ) (point - distance • horizontalUnit)
    (point + distance • horizontalUnit) using 1
  rw [midpoint_eq_smul_add]
  norm_num
  module

theorem SimplePolygonData.mem_frontier_inside_inter_frontier_outside_of_nonhorizontal_generic
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) {edge : Fin vertexCount} {point : Plane}
    (point_mem : point ∈ openSegment ℝ (polygon edge)
      (polygon (finRotate vertexCount edge)))
    (nonhorizontal : planeY (polygon edge) ≠
      planeY (polygon (finRotate vertexCount edge)))
    (vertex_generic : ∀ vertex, planeY point ≠ planeY (polygon vertex)) :
    point ∈ frontier (polygonInside polygon) ∩ frontier (polygonOutside polygon) := by
  have point_mem_edge : point ∈ polygon.edgeSet ℝ edge := by
    simpa [Polygon.edgeSet, affineSegment_eq_segment] using
      openSegment_subset_segment ℝ _ _ point_mem
  have point_mem_boundary : point ∈ polygon.boundary ℝ := by
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem edge point_mem_edge
  have neighborhoods_meet (neighborhood : Set Plane) (neighborhood_mem : neighborhood ∈ 𝓝 point) :
      (neighborhood ∩ polygonInside polygon).Nonempty ∧
        (neighborhood ∩ polygonOutside polygon).Nonempty := by
    obtain ⟨neighborhoodRadius, neighborhoodRadius_pos, neighborhoodBall_subset⟩ :=
      Metric.mem_nhds_iff.mp neighborhood_mem
    obtain ⟨edgeRadius, edgeRadius_pos, edgeBall_intersection⟩ :=
      simple.exists_ball_inter_boundary_eq_edgeSet point_mem
    let distance := min neighborhoodRadius edgeRadius / 2
    have distance_pos : 0 < distance :=
      div_pos (lt_min neighborhoodRadius_pos edgeRadius_pos) (by norm_num)
    have distance_lt_neighborhood : distance < neighborhoodRadius := by
      dsimp [distance]
      nlinarith [min_le_left neighborhoodRadius edgeRadius]
    have distance_lt_edge : distance < edgeRadius := by
      dsimp [distance]
      nlinarith [min_le_right neighborhoodRadius edgeRadius]
    let left := point - distance • horizontalUnit
    let right := point + distance • horizontalUnit
    have left_mem_neighborhood_ball : left ∈ Metric.ball point neighborhoodRadius := by
      rw [Metric.mem_ball, dist_sub_smul_horizontalUnit point distance_pos.le]
      exact distance_lt_neighborhood
    have right_mem_neighborhood_ball : right ∈ Metric.ball point neighborhoodRadius := by
      rw [Metric.mem_ball, dist_add_smul_horizontalUnit point distance_pos.le]
      exact distance_lt_neighborhood
    have left_mem_edge_ball : left ∈ Metric.ball point edgeRadius := by
      rw [Metric.mem_ball, dist_sub_smul_horizontalUnit point distance_pos.le]
      exact distance_lt_edge
    have right_mem_edge_ball : right ∈ Metric.ball point edgeRadius := by
      rw [Metric.mem_ball, dist_add_smul_horizontalUnit point distance_pos.le]
      exact distance_lt_edge
    have horizontal_subset_edge_ball : affineSegment ℝ left right ⊆ Metric.ball point edgeRadius := by
      rw [affineSegment_eq_segment]
      exact (convex_ball point edgeRadius).segment_subset left_mem_edge_ball right_mem_edge_ball
    have same_height : planeY left = planeY right := by
      simp [left, right, planeY_sub_smul_horizontalUnit, planeY_add_smul_horizontalUnit]
    have boundary_intersection :
        affineSegment ℝ left right ∩ polygon.boundary ℝ = {point} := by
      apply Set.Subset.antisymm
      · rintro candidate ⟨candidate_mem_horizontal, candidate_mem_boundary⟩
        have candidate_mem_edge : candidate ∈ polygon.edgeSet ℝ edge := by
          have candidate_mem_ball := horizontal_subset_edge_ball candidate_mem_horizontal
          have candidate_mem_ball_boundary :
              candidate ∈ Metric.ball point edgeRadius ∩ polygon.boundary ℝ :=
            ⟨candidate_mem_ball, candidate_mem_boundary⟩
          rw [edgeBall_intersection] at candidate_mem_ball_boundary
          exact candidate_mem_ball_boundary.2
        have candidate_height : planeY candidate = planeY point := by
          calc
            planeY candidate = planeY left :=
              planeY_eq_of_mem_affineSegment_of_endpoints_eq candidate_mem_horizontal same_height
            _ = planeY point := planeY_sub_smul_horizontalUnit point distance
        have candidate_eq :=
          eq_of_mem_affineSegment_of_mem_affineSegment_of_planeY_eq_of_nonhorizontal
            candidate_mem_edge point_mem_edge candidate_height nonhorizontal
        simp [candidate_eq]
      · intro candidate candidate_mem
        have candidate_eq : candidate = point := by simpa using candidate_mem
        subst candidate
        exact ⟨mem_affineSegment_horizontal_shifts point distance, point_mem_boundary⟩
    have left_ne_point : left ≠ point := by
      intro left_eq
      have x_eq := congrArg planeX left_eq
      simp [left, planeX_sub_smul_horizontalUnit] at x_eq
      linarith
    have right_ne_point : right ≠ point := by
      intro right_eq
      have x_eq := congrArg planeX right_eq
      simp [right, planeX_add_smul_horizontalUnit] at x_eq
      linarith
    have left_not_boundary : left ∉ polygon.boundary ℝ := by
      intro left_boundary
      have left_singleton : left ∈ ({point} : Set Plane) := by
        rw [← boundary_intersection]
        exact ⟨left_mem_affineSegment ℝ left right, left_boundary⟩
      exact left_ne_point (by simpa using left_singleton)
    have right_not_boundary : right ∉ polygon.boundary ℝ := by
      intro right_boundary
      have right_singleton : right ∈ ({point} : Set Plane) := by
        rw [← boundary_intersection]
        exact ⟨right_mem_affineSegment ℝ left right, right_boundary⟩
      exact right_ne_point (by simpa using right_singleton)
    have left_vertex_generic : ∀ vertex, planeY left ≠ planeY (polygon vertex) := by
      intro vertex
      simpa [left, planeY_sub_smul_horizontalUnit] using vertex_generic vertex
    have right_vertex_generic : ∀ vertex, planeY right ≠ planeY (polygon vertex) := by
      intro vertex
      simpa [right, planeY_add_smul_horizontalUnit] using vertex_generic vertex
    have left_generic := rayGeneric_of_not_mem_boundary polygon left_not_boundary left_vertex_generic
    have right_generic := rayGeneric_of_not_mem_boundary polygon right_not_boundary right_vertex_generic
    have parity_toggle : polygonParity polygon right ↔ ¬polygonParity polygon left :=
      simple.polygonParity_iff_not_of_horizontal_boundary_intersection point_mem same_height
        boundary_intersection
        (edgeCrosses_horizontal_shifts_ne polygon point_mem nonhorizontal distance_pos)
        left_generic right_generic
    have left_mem_neighborhood : left ∈ neighborhood :=
      neighborhoodBall_subset left_mem_neighborhood_ball
    have right_mem_neighborhood : right ∈ neighborhood :=
      neighborhoodBall_subset right_mem_neighborhood_ball
    by_cases left_parity : polygonParity polygon left
    · have left_inside : left ∈ polygonInside polygon := ⟨left_not_boundary, left_parity⟩
      have right_outside : right ∈ polygonOutside polygon :=
        ⟨right_not_boundary, fun right_parity => parity_toggle.mp right_parity left_parity⟩
      exact ⟨⟨left, left_mem_neighborhood, left_inside⟩,
        ⟨right, right_mem_neighborhood, right_outside⟩⟩
    · have right_parity : polygonParity polygon right := parity_toggle.mpr left_parity
      have right_inside : right ∈ polygonInside polygon := ⟨right_not_boundary, right_parity⟩
      have left_outside : left ∈ polygonOutside polygon := ⟨left_not_boundary, left_parity⟩
      exact ⟨⟨right, right_mem_neighborhood, right_inside⟩,
        ⟨left, left_mem_neighborhood, left_outside⟩⟩
  have point_mem_closure_inside : point ∈ closure (polygonInside polygon) := by
    rw [mem_closure_iff_nhds]
    intro neighborhood neighborhood_mem
    exact (neighborhoods_meet neighborhood neighborhood_mem).1
  have point_mem_closure_outside : point ∈ closure (polygonOutside polygon) := by
    rw [mem_closure_iff_nhds]
    intro neighborhood neighborhood_mem
    exact (neighborhoods_meet neighborhood neighborhood_mem).2
  constructor
  · rw [frontier]
    exact ⟨point_mem_closure_inside, fun point_interior =>
      (interior_subset point_interior).1 point_mem_boundary⟩
  · rw [frontier]
    exact ⟨point_mem_closure_outside, fun point_interior =>
      (interior_subset point_interior).1 point_mem_boundary⟩

theorem SimplePolygonData.mem_frontier_inside_inter_frontier_outside_of_nonhorizontal
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) {edge : Fin vertexCount} {point : Plane}
    (point_mem : point ∈ openSegment ℝ (polygon edge)
      (polygon (finRotate vertexCount edge)))
    (nonhorizontal : planeY (polygon edge) ≠
      planeY (polygon (finRotate vertexCount edge))) :
    point ∈ frontier (polygonInside polygon) ∩ frontier (polygonOutside polygon) := by
  rw [openSegment_eq_image_lineMap] at point_mem
  obtain ⟨scale, scale_mem, rfl⟩ := point_mem
  let edgeHeight : ℝ → ℝ := fun parameter ↦
    planeY (AffineMap.lineMap (polygon edge)
      (polygon (finRotate vertexCount edge)) parameter)
  let vertexHeights : Set ℝ := Set.range fun vertex : Fin vertexCount ↦
    planeY (polygon vertex)
  have edgeHeight_injective : Function.Injective edgeHeight := by
    intro left right heights_eq
    have factored : (left - right) *
        (planeY (polygon (finRotate vertexCount edge)) - planeY (polygon edge)) = 0 := by
      dsimp [edgeHeight] at heights_eq
      rw [planeY_lineMap, planeY_lineMap] at heights_eq
      linarith
    rcases mul_eq_zero.mp factored with parameters_eq | heights_eq
    · exact sub_eq_zero.mp parameters_eq
    · exact (sub_ne_zero.mpr nonhorizontal.symm heights_eq).elim
  have forbiddenScales_finite : (edgeHeight ⁻¹' vertexHeights).Finite :=
    (Set.finite_range fun vertex : Fin vertexCount ↦ planeY (polygon vertex)).preimage
      edgeHeight_injective.injOn
  have allowedScales_dense : Dense (edgeHeight ⁻¹' vertexHeights)ᶜ :=
    forbiddenScales_finite.countable.dense_compl ℝ
  have point_mem_closure :
      AffineMap.lineMap (polygon edge) (polygon (finRotate vertexCount edge)) scale ∈
        closure (frontier (polygonInside polygon) ∩ frontier (polygonOutside polygon)) := by
    rw [mem_closure_iff]
    intro neighborhood neighborhood_open point_mem_neighborhood
    let scaleNeighborhood : Set ℝ :=
      (AffineMap.lineMap (polygon edge) (polygon (finRotate vertexCount edge))) ⁻¹'
        neighborhood ∩ Set.Ioo 0 1
    have scaleNeighborhood_open : IsOpen scaleNeighborhood :=
      (neighborhood_open.preimage AffineMap.lineMap_continuous).inter isOpen_Ioo
    have scaleNeighborhood_nonempty : scaleNeighborhood.Nonempty :=
      ⟨scale, point_mem_neighborhood, scale_mem⟩
    obtain ⟨nearbyScale, nearbyScale_allowed, nearbyScale_mem⟩ :=
      allowedScales_dense.exists_mem_open scaleNeighborhood_open scaleNeighborhood_nonempty
    have nearby_vertex_generic : ∀ vertex,
        planeY (AffineMap.lineMap (polygon edge)
          (polygon (finRotate vertexCount edge)) nearbyScale) ≠ planeY (polygon vertex) := by
      intro vertex same_height
      apply nearbyScale_allowed
      exact ⟨vertex, same_height.symm⟩
    have nearby_frontier :=
      simple.mem_frontier_inside_inter_frontier_outside_of_nonhorizontal_generic
        (lineMap_mem_openSegment (𝕜 := ℝ) _ _ nearbyScale_mem.2) nonhorizontal
        nearby_vertex_generic
    exact ⟨_, nearbyScale_mem.1, nearby_frontier⟩
  simpa only [(isClosed_frontier.inter isClosed_frontier).closure_eq] using point_mem_closure

theorem closure_iUnion_openSegment_eq_polygonBoundary {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    closure (⋃ edge, openSegment ℝ (polygon edge) (polygon (finRotate vertexCount edge))) =
      polygon.boundary ℝ := by
  apply Set.Subset.antisymm
  · apply (polygonBoundary_isClosed polygon).closure_subset_iff.mpr
    rw [Set.iUnion_subset_iff]
    intro edge point point_mem
    rw [Polygon.boundary]
    apply Set.mem_iUnion_of_mem edge
    simpa [Polygon.edgeSet, affineSegment_eq_segment] using
      openSegment_subset_segment ℝ _ _ point_mem
  · rw [Polygon.boundary]
    apply Set.iUnion_subset
    intro edge point point_mem
    apply closure_mono (Set.subset_iUnion
      (fun index => openSegment ℝ (polygon index) (polygon (finRotate vertexCount index))) edge)
    apply segment_subset_closure_openSegment
    simpa [Polygon.edgeSet, affineSegment_eq_segment] using point_mem

theorem polygonBoundary_subset_of_isClosed_of_openSegment_subset {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {target : Set Plane} (target_isClosed : IsClosed target)
    (openSegments_subset : ∀ edge, openSegment ℝ (polygon edge)
      (polygon (finRotate vertexCount edge)) ⊆ target) :
    polygon.boundary ℝ ⊆ target := by
  rw [← closure_iUnion_openSegment_eq_polygonBoundary polygon]
  apply target_isClosed.closure_subset_iff.mpr
  rw [Set.iUnion_subset_iff]
  exact openSegments_subset

theorem polygonBoundary_interior_eq_empty {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : interior (polygon.boundary ℝ) = ∅ := by
  apply interior_eq_empty_iff_dense_compl.mpr
  rw [Polygon.boundary, Set.compl_iUnion]
  apply dense_iInter_of_isOpen
  · intro edge
    exact (affineSegment_isCompact _ _).isClosed.isOpen_compl
  · intro edge
    apply interior_eq_empty_iff_dense_compl.mp
    exact affineSegment_interior_eq_empty _ _

theorem polygonBoundary_isConnected {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount) :
    IsConnected (polygon.boundary ℝ) := by
  letI : NeZero vertexCount := ⟨vertexCount_pos.ne'⟩
  rw [Polygon.boundary]
  apply IsConnected.iUnion_of_reflTransGen
  · intro edge
    rw [Polygon.edgeSet, affineSegment_eq_segment]
    exact (convex_segment (𝕜 := ℝ) _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩
  · intro first second
    let relation : Fin vertexCount → Fin vertexCount → Prop :=
      fun left right =>
        (polygon.edgeSet ℝ left ∩ polygon.edgeSet ℝ right).Nonempty
    have rotate_step (edge : Fin vertexCount) :
        relation edge (finRotate vertexCount edge) := by
      exact ⟨polygon (finRotate vertexCount edge),
        right_mem_affineSegment ℝ _ _, left_mem_affineSegment ℝ _ _⟩
    have reaches_iterate (steps : ℕ) :
        Relation.ReflTransGen relation first
          ((finRotate vertexCount : Fin vertexCount → Fin vertexCount)^[steps] first) := by
      induction steps with
      | zero => exact Relation.ReflTransGen.refl
      | succ steps ih =>
          rw [Function.iterate_succ_apply']
          exact ih.tail (rotate_step _)
    let shift : Fin vertexCount := second - first
    have iterate_eq :
        (finRotate vertexCount : Fin vertexCount → Fin vertexCount)^[shift.val] first = second := by
      rw [← finCycle_eq_finRotate_iterate]
      simp [shift, finCycle_apply]
    rw [← iterate_eq]
    exact reaches_iterate shift.val

theorem polygonInside_union_polygonOutside {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    polygonInside polygon ∪ polygonOutside polygon = (polygon.boundary ℝ)ᶜ := by
  ext point
  simp only [polygonInside, polygonOutside, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
    Set.mem_setOf_eq]
  tauto

theorem polygonInside_disjoint_polygonOutside {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : Disjoint (polygonInside polygon) (polygonOutside polygon) := by
  exact Set.disjoint_left.mpr fun _ inside_mem outside_mem ↦ outside_mem.2 inside_mem.2

theorem eventually_lt_iff_of_continuousAt {X : Type*} [TopologicalSpace X]
    {left right : X → ℝ} {point : X} (left_continuous : ContinuousAt left point)
    (right_continuous : ContinuousAt right point) (values_ne : left point ≠ right point) :
    ∀ᶠ nearby in 𝓝 point, left nearby < right nearby ↔ left point < right point := by
  rcases lt_or_gt_of_ne values_ne with values_lt | values_gt
  · filter_upwards [left_continuous.eventually_lt right_continuous values_lt] with nearby nearby_lt
    exact iff_of_true nearby_lt values_lt
  · filter_upwards [right_continuous.eventually_lt left_continuous values_gt] with nearby nearby_gt
    exact iff_of_false (not_lt_of_ge nearby_gt.le) (not_lt_of_ge values_gt.le)

theorem eventually_le_iff_of_continuousAt {X : Type*} [TopologicalSpace X]
    {left right : X → ℝ} {point : X} (left_continuous : ContinuousAt left point)
    (right_continuous : ContinuousAt right point) (values_ne : left point ≠ right point) :
    ∀ᶠ nearby in 𝓝 point, left nearby ≤ right nearby ↔ left point ≤ right point := by
  rcases lt_or_gt_of_ne values_ne with values_lt | values_gt
  · filter_upwards [left_continuous.eventually_lt right_continuous values_lt]
      with nearby nearby_lt
    exact iff_of_true nearby_lt.le values_lt.le
  · filter_upwards [right_continuous.eventually_lt left_continuous values_gt]
      with nearby nearby_gt
    exact iff_of_false (not_le_of_gt nearby_gt) (not_le_of_gt values_gt)

theorem edgeCrossesHalfOpen_eventually_iff_of_no_level_endpoint {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_not_boundary : point ∉ polygon.boundary ℝ) (edge : Fin vertexCount)
    (start_ne : planeY (polygon edge) ≠ planeY point)
    (finish_ne : planeY (polygon (finRotate vertexCount edge)) ≠ planeY point) :
    ∀ᶠ nearby in 𝓝 point,
      edgeCrossesHalfOpen polygon nearby edge ↔ edgeCrossesHalfOpen polygon point edge := by
  let start := polygon edge
  let finish := polygon (finRotate vertexCount edge)
  have start_ne' : planeY start ≠ planeY point := start_ne
  have finish_ne' : planeY finish ≠ planeY point := finish_ne
  have start_le_point := eventually_le_iff_of_continuousAt continuousAt_const
    continuous_planeY.continuousAt start_ne'
  have point_lt_finish := eventually_lt_iff_of_continuousAt continuous_planeY.continuousAt
    continuousAt_const finish_ne'.symm
  have finish_le_point := eventually_le_iff_of_continuousAt continuousAt_const
    continuous_planeY.continuousAt finish_ne'
  have point_lt_start := eventually_lt_iff_of_continuousAt continuous_planeY.continuousAt
    continuousAt_const start_ne'.symm
  by_cases height_mem : planeY point ∈ Set.uIcc (planeY start) (planeY finish)
  · have nonhorizontal : planeY start ≠ planeY finish := by
      intro same_height
      rw [same_height, Set.uIcc_self, Set.mem_singleton_iff] at height_mem
      exact finish_ne' height_mem.symm
    have point_not_edge : point ∉ affineSegment ℝ start finish := by
      intro point_mem
      apply point_not_boundary
      rw [Polygon.boundary, Set.mem_iUnion]
      exact ⟨edge, point_mem⟩
    have orientation_ne : orientation start finish point ≠ 0 :=
      orientation_ne_zero_of_not_mem_affineSegment point_not_edge nonhorizontal height_mem
    have zero_lt_orientation := eventually_lt_iff_of_continuousAt continuousAt_const
      (continuous_orientation start finish).continuousAt orientation_ne.symm
    have orientation_lt_zero := eventually_lt_iff_of_continuousAt
      (continuous_orientation start finish).continuousAt continuousAt_const orientation_ne
    filter_upwards [start_le_point, point_lt_finish, finish_le_point, point_lt_start,
      zero_lt_orientation, orientation_lt_zero] with nearby hsp hpf hfp hps ho h'o
    simp only [edgeCrossesHalfOpen]
    change
      ((planeY start ≤ planeY nearby ∧ planeY nearby < planeY finish ∧
          0 < orientation start finish nearby) ∨
        (planeY finish ≤ planeY nearby ∧ planeY nearby < planeY start ∧
          orientation start finish nearby < 0)) ↔
      ((planeY start ≤ planeY point ∧ planeY point < planeY finish ∧
          0 < orientation start finish point) ∨
        (planeY finish ≤ planeY point ∧ planeY point < planeY start ∧
          orientation start finish point < 0))
    simp only [hsp, hpf, hfp, hps, ho, h'o]
  · filter_upwards [start_le_point, point_lt_finish, finish_le_point, point_lt_start]
      with nearby hsp hpf hfp hps
    simp only [edgeCrossesHalfOpen]
    change
      ((planeY start ≤ planeY nearby ∧ planeY nearby < planeY finish ∧
          0 < orientation start finish nearby) ∨
        (planeY finish ≤ planeY nearby ∧ planeY nearby < planeY start ∧
          orientation start finish nearby < 0)) ↔
      ((planeY start ≤ planeY point ∧ planeY point < planeY finish ∧
          0 < orientation start finish point) ∨
        (planeY finish ≤ planeY point ∧ planeY point < planeY start ∧
          orientation start finish point < 0))
    constructor
    · rintro (crosses_up | crosses_down)
      · exact False.elim <| height_mem <| Set.mem_uIcc.mpr <| Or.inl
          ⟨hsp.mp crosses_up.1, (hpf.mp crosses_up.2.1).le⟩
      · exact False.elim <| height_mem <| Set.mem_uIcc.mpr <| Or.inr
          ⟨hfp.mp crosses_down.1, (hps.mp crosses_down.2.1).le⟩
    · rintro (crosses_up | crosses_down)
      · exact False.elim <| height_mem <| Set.mem_uIcc.mpr <| Or.inl
          ⟨crosses_up.1, crosses_up.2.1.le⟩
      · exact False.elim <| height_mem <| Set.mem_uIcc.mpr <| Or.inr
          ⟨crosses_down.1, crosses_down.2.1.le⟩

theorem edgeCrossesHalfOpen_bit_eventually_of_start_level {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_not_boundary : point ∉ polygon.boundary ℝ) (edge : Fin vertexCount)
    (start_level : planeY (polygon edge) = planeY point)
    (finish_ne : planeY (polygon (finRotate vertexCount edge)) ≠ planeY point) :
    ∀ᶠ nearby in 𝓝 point,
      parityBit (edgeCrossesHalfOpen polygon nearby edge) =
        parityBit (edgeCrossesHalfOpen polygon point edge) +
          parityBit (planeY nearby < planeY point ∧ levelRightVertex polygon point edge) := by
  let start := polygon edge
  let finish := polygon (finRotate vertexCount edge)
  have start_level' : planeY start = planeY point := start_level
  have finish_ne' : planeY finish ≠ planeY point := finish_ne
  have nonhorizontal : planeY start ≠ planeY finish := fun same_height ↦
    finish_ne' (same_height ▸ start_level')
  have point_not_edge : point ∉ affineSegment ℝ start finish := by
    intro point_mem
    apply point_not_boundary
    rw [Polygon.boundary, Set.mem_iUnion]
    exact ⟨edge, point_mem⟩
  have height_mem : planeY point ∈ Set.uIcc (planeY start) (planeY finish) := by
    rw [← start_level']
    exact Set.left_mem_uIcc
  have orientation_ne : orientation start finish point ≠ 0 :=
    orientation_ne_zero_of_not_mem_affineSegment point_not_edge nonhorizontal height_mem
  have point_x_ne : planeX point ≠ planeX start := by
    intro same_x
    apply orientation_ne
    rw [orientation_eq_of_planeY_eq_start start_level', same_x]
    ring
  rcases lt_or_gt_of_ne finish_ne' with finish_lt_point | point_lt_finish
  · have finish_lt_nearby : ∀ᶠ nearby in 𝓝 point, planeY finish < planeY nearby :=
      continuousAt_const.eventually_lt continuous_planeY.continuousAt finish_lt_point
    rcases lt_or_gt_of_ne point_x_ne with point_lt_start | start_lt_point
    · have orientation_neg : orientation start finish point < 0 := by
        rw [orientation_eq_of_planeY_eq_start start_level']
        nlinarith
      have orientation_neg_nearby : ∀ᶠ nearby in 𝓝 point,
          orientation start finish nearby < 0 :=
        (continuous_orientation start finish).continuousAt.eventually_lt continuousAt_const
          orientation_neg
      filter_upwards [finish_lt_nearby, orientation_neg_nearby]
        with nearby nearby_finish nearby_orientation
      have nearby_crosses_iff :
          edgeCrossesHalfOpen polygon nearby edge ↔ planeY nearby < planeY point := by
        simp only [edgeCrossesHalfOpen]
        change
          ((planeY start ≤ planeY nearby ∧ planeY nearby < planeY finish ∧
              0 < orientation start finish nearby) ∨
            (planeY finish ≤ planeY nearby ∧ planeY nearby < planeY start ∧
              orientation start finish nearby < 0)) ↔ _
        constructor
        · rintro (crosses_up | crosses_down)
          · exact False.elim ((not_lt_of_ge nearby_finish.le) crosses_up.2.1)
          · rw [start_level'] at crosses_down
            exact crosses_down.2.1
        · intro nearby_below
          exact Or.inr ⟨nearby_finish.le, by rwa [start_level'], nearby_orientation⟩
      have point_not_crosses : ¬edgeCrossesHalfOpen polygon point edge := by
        simp only [edgeCrossesHalfOpen]
        change ¬((planeY start ≤ planeY point ∧ planeY point < planeY finish ∧
            0 < orientation start finish point) ∨
          (planeY finish ≤ planeY point ∧ planeY point < planeY start ∧
            orientation start finish point < 0))
        rw [start_level']
        simp [not_lt_of_ge finish_lt_point.le]
      have level_right : levelRightVertex polygon point edge := ⟨start_level, point_lt_start⟩
      by_cases nearby_below : planeY nearby < planeY point
      · simp [nearby_crosses_iff, point_not_crosses, nearby_below, level_right, parityBit]
      · simp [nearby_crosses_iff, point_not_crosses, nearby_below, level_right, parityBit]
    · have orientation_pos : 0 < orientation start finish point := by
        rw [orientation_eq_of_planeY_eq_start start_level']
        nlinarith
      have orientation_pos_nearby : ∀ᶠ nearby in 𝓝 point,
          0 < orientation start finish nearby :=
        continuousAt_const.eventually_lt (continuous_orientation start finish).continuousAt
          orientation_pos
      filter_upwards [finish_lt_nearby, orientation_pos_nearby]
        with nearby nearby_finish nearby_orientation
      have nearby_not_crosses : ¬edgeCrossesHalfOpen polygon nearby edge := by
        simp only [edgeCrossesHalfOpen]
        change ¬((planeY start ≤ planeY nearby ∧ planeY nearby < planeY finish ∧
            0 < orientation start finish nearby) ∨
          (planeY finish ≤ planeY nearby ∧ planeY nearby < planeY start ∧
            orientation start finish nearby < 0))
        rintro (crosses_up | crosses_down)
        · exact (not_lt_of_ge nearby_finish.le) crosses_up.2.1
        · exact (not_lt_of_ge nearby_orientation.le) crosses_down.2.2
      have point_not_crosses : ¬edgeCrossesHalfOpen polygon point edge := by
        simp only [edgeCrossesHalfOpen]
        change ¬((planeY start ≤ planeY point ∧ planeY point < planeY finish ∧
            0 < orientation start finish point) ∨
          (planeY finish ≤ planeY point ∧ planeY point < planeY start ∧
            orientation start finish point < 0))
        rw [start_level']
        simp [not_lt_of_ge finish_lt_point.le]
      have not_level_right : ¬levelRightVertex polygon point edge := by
        intro level_right
        exact (not_lt_of_ge start_lt_point.le) level_right.2
      simp [nearby_not_crosses, point_not_crosses, not_level_right, parityBit]
  · have nearby_lt_finish : ∀ᶠ nearby in 𝓝 point, planeY nearby < planeY finish :=
      continuous_planeY.continuousAt.eventually_lt continuousAt_const point_lt_finish
    rcases lt_or_gt_of_ne point_x_ne with point_lt_start | start_lt_point
    · have orientation_pos : 0 < orientation start finish point := by
        rw [orientation_eq_of_planeY_eq_start start_level']
        nlinarith
      have orientation_pos_nearby : ∀ᶠ nearby in 𝓝 point,
          0 < orientation start finish nearby :=
        continuousAt_const.eventually_lt (continuous_orientation start finish).continuousAt
          orientation_pos
      filter_upwards [nearby_lt_finish, orientation_pos_nearby]
        with nearby nearby_finish nearby_orientation
      have nearby_crosses_iff :
          edgeCrossesHalfOpen polygon nearby edge ↔ ¬planeY nearby < planeY point := by
        simp only [edgeCrossesHalfOpen]
        change
          ((planeY start ≤ planeY nearby ∧ planeY nearby < planeY finish ∧
              0 < orientation start finish nearby) ∨
            (planeY finish ≤ planeY nearby ∧ planeY nearby < planeY start ∧
              orientation start finish nearby < 0)) ↔ _
        constructor
        · rintro (crosses_up | crosses_down)
          · rw [start_level'] at crosses_up
            exact not_lt_of_ge crosses_up.1
          · exact False.elim ((not_le_of_gt nearby_finish) crosses_down.1)
        · intro nearby_not_below
          exact Or.inl ⟨by rw [start_level']; exact le_of_not_gt nearby_not_below,
            nearby_finish, nearby_orientation⟩
      have point_crosses : edgeCrossesHalfOpen polygon point edge := by
        simp only [edgeCrossesHalfOpen]
        exact Or.inl ⟨start_level'.le, point_lt_finish, orientation_pos⟩
      have level_right : levelRightVertex polygon point edge := ⟨start_level, point_lt_start⟩
      by_cases nearby_below : planeY nearby < planeY point
      · simp [nearby_crosses_iff, point_crosses, nearby_below, level_right, parityBit]
      · simp [nearby_crosses_iff, point_crosses, nearby_below, level_right, parityBit]
    · have orientation_neg : orientation start finish point < 0 := by
        rw [orientation_eq_of_planeY_eq_start start_level']
        nlinarith
      have orientation_neg_nearby : ∀ᶠ nearby in 𝓝 point,
          orientation start finish nearby < 0 :=
        (continuous_orientation start finish).continuousAt.eventually_lt continuousAt_const
          orientation_neg
      filter_upwards [nearby_lt_finish, orientation_neg_nearby]
        with nearby nearby_finish nearby_orientation
      have nearby_not_crosses : ¬edgeCrossesHalfOpen polygon nearby edge := by
        simp only [edgeCrossesHalfOpen]
        change ¬((planeY start ≤ planeY nearby ∧ planeY nearby < planeY finish ∧
            0 < orientation start finish nearby) ∨
          (planeY finish ≤ planeY nearby ∧ planeY nearby < planeY start ∧
            orientation start finish nearby < 0))
        rintro (crosses_up | crosses_down)
        · exact (not_lt_of_ge nearby_orientation.le) crosses_up.2.2
        · exact (not_le_of_gt nearby_finish) crosses_down.1
      have point_not_crosses : ¬edgeCrossesHalfOpen polygon point edge := by
        simp only [edgeCrossesHalfOpen]
        change ¬((planeY start ≤ planeY point ∧ planeY point < planeY finish ∧
            0 < orientation start finish point) ∨
          (planeY finish ≤ planeY point ∧ planeY point < planeY start ∧
            orientation start finish point < 0))
        rw [start_level']
        simp [not_lt_of_ge orientation_neg.le]
      have not_level_right : ¬levelRightVertex polygon point edge := by
        intro level_right
        exact (not_lt_of_ge start_lt_point.le) level_right.2
      simp [nearby_not_crosses, point_not_crosses, not_level_right, parityBit]

theorem edgeCrossesHalfOpen_bit_eventually_of_finish_level {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_not_boundary : point ∉ polygon.boundary ℝ) (edge : Fin vertexCount)
    (start_ne : planeY (polygon edge) ≠ planeY point)
    (finish_level : planeY (polygon (finRotate vertexCount edge)) = planeY point) :
    ∀ᶠ nearby in 𝓝 point,
      parityBit (edgeCrossesHalfOpen polygon nearby edge) =
        parityBit (edgeCrossesHalfOpen polygon point edge) +
          parityBit (planeY nearby < planeY point ∧
            levelRightVertex polygon point (finRotate vertexCount edge)) := by
  let reverseEdge : Polygon Plane 2 :=
    ⟨![polygon (finRotate vertexCount edge), polygon edge]⟩
  have reverse_boundary : reverseEdge.boundary ℝ = polygon.edgeSet ℝ edge := by
    ext candidate
    simp only [Polygon.boundary, Set.mem_iUnion]
    constructor
    · rintro ⟨reverse_index, candidate_mem⟩
      fin_cases reverse_index <;>
        simpa [reverseEdge, Polygon.edgeSet, affineSegment_comm] using candidate_mem
    · intro candidate_mem
      refine ⟨0, ?_⟩
      simpa [reverseEdge, Polygon.edgeSet, affineSegment_comm] using candidate_mem
  have point_not_reverse_boundary : point ∉ reverseEdge.boundary ℝ := by
    rw [reverse_boundary]
    intro point_mem
    apply point_not_boundary
    rw [Polygon.boundary, Set.mem_iUnion]
    exact ⟨edge, point_mem⟩
  have reverse_start_level : planeY (reverseEdge 0) = planeY point := by
    simpa [reverseEdge] using finish_level
  have reverse_finish_ne : planeY (reverseEdge (finRotate 2 0)) ≠ planeY point := by
    simpa [reverseEdge] using start_ne
  have reverse_stable := edgeCrossesHalfOpen_bit_eventually_of_start_level reverseEdge
    point_not_reverse_boundary 0 reverse_start_level reverse_finish_ne
  filter_upwards [reverse_stable] with nearby nearby_stable
  have nearby_crossing :
      edgeCrossesHalfOpen reverseEdge nearby 0 ↔ edgeCrossesHalfOpen polygon nearby edge := by
    change halfOpenSegmentCrosses (polygon (finRotate vertexCount edge)) (polygon edge) nearby ↔
      halfOpenSegmentCrosses (polygon edge) (polygon (finRotate vertexCount edge)) nearby
    exact halfOpenSegmentCrosses_comm _ _ _
  have point_crossing :
      edgeCrossesHalfOpen reverseEdge point 0 ↔ edgeCrossesHalfOpen polygon point edge := by
    change halfOpenSegmentCrosses (polygon (finRotate vertexCount edge)) (polygon edge) point ↔
      halfOpenSegmentCrosses (polygon edge) (polygon (finRotate vertexCount edge)) point
    exact halfOpenSegmentCrosses_comm _ _ _
  have level_right :
      levelRightVertex reverseEdge point 0 ↔
        levelRightVertex polygon point (finRotate vertexCount edge) := by
    rfl
  rw [propext nearby_crossing, propext point_crossing, propext level_right] at nearby_stable
  exact nearby_stable

theorem edgeCrossesHalfOpen_bit_eventually {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_not_boundary : point ∉ polygon.boundary ℝ) (edge : Fin vertexCount) :
    ∀ᶠ nearby in 𝓝 point,
      parityBit (edgeCrossesHalfOpen polygon nearby edge) =
        parityBit (edgeCrossesHalfOpen polygon point edge) +
          parityBit (planeY nearby < planeY point ∧
            levelRightTransition polygon point edge) := by
  by_cases start_level : planeY (polygon edge) = planeY point
  · by_cases finish_level :
        planeY (polygon (finRotate vertexCount edge)) = planeY point
    · have level_vertices_agree := levelRightVertex_iff_of_horizontal_edge polygon
        point_not_boundary edge start_level finish_level
      have no_transition : ¬levelRightTransition polygon point edge := by
        intro transition
        rcases transition with transition | transition
        · exact transition.2 (level_vertices_agree.mp transition.1)
        · exact transition.2 (level_vertices_agree.mpr transition.1)
      have no_crossing (nearby : Plane) : ¬edgeCrossesHalfOpen polygon nearby edge := by
        simp only [edgeCrossesHalfOpen, halfOpenSegmentCrosses]
        rintro (crosses_up | crosses_down)
        · linarith
        · linarith
      filter_upwards [] with nearby
      simp [no_crossing, no_transition, parityBit]
    · filter_upwards [edgeCrossesHalfOpen_bit_eventually_of_start_level polygon
        point_not_boundary edge start_level finish_level] with nearby nearby_bit
      have finish_not_level_right :
          ¬levelRightVertex polygon point (finRotate vertexCount edge) :=
        fun level_right ↦ finish_level level_right.1
      have transition_iff : levelRightTransition polygon point edge ↔
          levelRightVertex polygon point edge := by
        constructor
        · rintro (transition | transition)
          · exact transition.1
          · exact False.elim (finish_not_level_right transition.1)
        · intro level_right
          exact Or.inl ⟨level_right, finish_not_level_right⟩
      rw [propext transition_iff]
      exact nearby_bit
  · by_cases finish_level :
        planeY (polygon (finRotate vertexCount edge)) = planeY point
    · filter_upwards [edgeCrossesHalfOpen_bit_eventually_of_finish_level polygon
        point_not_boundary edge start_level finish_level] with nearby nearby_bit
      have start_not_level_right : ¬levelRightVertex polygon point edge :=
        fun level_right ↦ start_level level_right.1
      have transition_iff : levelRightTransition polygon point edge ↔
          levelRightVertex polygon point (finRotate vertexCount edge) := by
        constructor
        · rintro (transition | transition)
          · exact False.elim (start_not_level_right transition.1)
          · exact transition.1
        · intro level_right
          exact Or.inr ⟨level_right, start_not_level_right⟩
      rw [propext transition_iff]
      exact nearby_bit
    · filter_upwards [edgeCrossesHalfOpen_eventually_iff_of_no_level_endpoint polygon
        point_not_boundary edge start_level finish_level] with nearby nearby_crossing
      have start_not_level_right : ¬levelRightVertex polygon point edge :=
        fun level_right ↦ start_level level_right.1
      have finish_not_level_right :
          ¬levelRightVertex polygon point (finRotate vertexCount edge) :=
        fun level_right ↦ finish_level level_right.1
      have no_transition : ¬levelRightTransition polygon point edge := by
        rintro (transition | transition)
        · exact start_not_level_right transition.1
        · exact finish_not_level_right transition.1
      rw [propext nearby_crossing]
      simp [no_transition, parityBit]

theorem crossingBitSum_eventually_eq_of_not_mem_boundary {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_not_boundary : point ∉ polygon.boundary ℝ) :
    ∀ᶠ nearby in 𝓝 point,
      (∑ edge, parityBit (edgeCrossesHalfOpen polygon nearby edge)) =
        ∑ edge, parityBit (edgeCrossesHalfOpen polygon point edge) := by
  have all_edges : ∀ᶠ nearby in 𝓝 point, ∀ edge,
      parityBit (edgeCrossesHalfOpen polygon nearby edge) =
        parityBit (edgeCrossesHalfOpen polygon point edge) +
          parityBit (planeY nearby < planeY point ∧
            levelRightTransition polygon point edge) :=
    Filter.eventually_all.mpr fun edge ↦
      edgeCrossesHalfOpen_bit_eventually polygon point_not_boundary edge
  filter_upwards [all_edges] with nearby nearby_edges
  calc
    (∑ edge, parityBit (edgeCrossesHalfOpen polygon nearby edge)) =
        ∑ edge, (parityBit (edgeCrossesHalfOpen polygon point edge) +
          parityBit (planeY nearby < planeY point ∧
            levelRightTransition polygon point edge)) := by
      exact Finset.sum_congr rfl fun edge _ ↦ nearby_edges edge
    _ = (∑ edge, parityBit (edgeCrossesHalfOpen polygon point edge)) +
        ∑ edge, parityBit (planeY nearby < planeY point ∧
          levelRightTransition polygon point edge) := Finset.sum_add_distrib
    _ = ∑ edge, parityBit (edgeCrossesHalfOpen polygon point edge) := by
      have correction_zero :
          (∑ edge, parityBit (planeY nearby < planeY point ∧
            levelRightTransition polygon point edge)) = 0 := by
        by_cases nearby_below : planeY nearby < planeY point
        · simpa [nearby_below, levelRightTransition] using
            (cyclicTransitionSum_eq_zero (levelRightVertex polygon point))
        · simp [nearby_below, parityBit]
      rw [correction_zero, add_zero]

theorem polygonParity_eventually_iff_of_not_mem_boundary {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_not_boundary : point ∉ polygon.boundary ℝ) :
    ∀ᶠ nearby in 𝓝 point,
      polygonParity polygon nearby ↔ polygonParity polygon point := by
  filter_upwards [crossingBitSum_eventually_eq_of_not_mem_boundary polygon point_not_boundary]
    with nearby nearby_sum
  rw [polygonParity_iff_crossingBitSum_eq_one,
    polygonParity_iff_crossingBitSum_eq_one, nearby_sum]

theorem edgeStraddles_eventually_iff {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (vertex_generic : ∀ vertex, planeY point ≠ planeY (polygon vertex))
    (edge : Fin vertexCount) :
    ∀ᶠ nearby in 𝓝 point, edgeStraddles polygon nearby edge ↔ edgeStraddles polygon point edge := by
  let start := polygon edge
  let finish := polygon (finRotate vertexCount edge)
  have start_y_ne : planeY start ≠ planeY point := (vertex_generic edge).symm
  have finish_y_ne : planeY finish ≠ planeY point :=
    (vertex_generic (finRotate vertexCount edge)).symm
  have start_lt_point := eventually_lt_iff_of_continuousAt continuousAt_const
    continuous_planeY.continuousAt start_y_ne
  have point_lt_start := eventually_lt_iff_of_continuousAt continuous_planeY.continuousAt
    continuousAt_const start_y_ne.symm
  have finish_lt_point := eventually_lt_iff_of_continuousAt continuousAt_const
    continuous_planeY.continuousAt finish_y_ne
  have point_lt_finish := eventually_lt_iff_of_continuousAt continuous_planeY.continuousAt
    continuousAt_const finish_y_ne.symm
  filter_upwards [start_lt_point, point_lt_start, finish_lt_point, point_lt_finish]
    with nearby hsp hps hfp hpf
  simp only [edgeStraddles]
  change
    ((planeY start < planeY nearby ∧ planeY nearby < planeY finish) ∨
      (planeY finish < planeY nearby ∧ planeY nearby < planeY start)) ↔
    ((planeY start < planeY point ∧ planeY point < planeY finish) ∨
      (planeY finish < planeY point ∧ planeY point < planeY start))
  simp only [hsp, hps, hfp, hpf]

theorem edgeCrosses_eventually_iff {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane} (point_generic : RayGeneric polygon point)
    (edge : Fin vertexCount) :
    ∀ᶠ nearby in 𝓝 point, edgeCrosses polygon nearby edge ↔ edgeCrosses polygon point edge := by
  let start := polygon edge
  let finish := polygon (finRotate vertexCount edge)
  have start_y_ne : planeY start ≠ planeY point := (point_generic.1 edge).symm
  have finish_y_ne : planeY finish ≠ planeY point :=
    (point_generic.1 (finRotate vertexCount edge)).symm
  have start_lt_point := eventually_lt_iff_of_continuousAt continuousAt_const
    continuous_planeY.continuousAt start_y_ne
  have point_lt_start := eventually_lt_iff_of_continuousAt continuous_planeY.continuousAt
    continuousAt_const start_y_ne.symm
  have finish_lt_point := eventually_lt_iff_of_continuousAt continuousAt_const
    continuous_planeY.continuousAt finish_y_ne
  have point_lt_finish := eventually_lt_iff_of_continuousAt continuous_planeY.continuousAt
    continuousAt_const finish_y_ne.symm
  by_cases edge_straddles : edgeStraddles polygon point edge
  · have orientation_ne : orientation start finish point ≠ 0 := point_generic.2 edge edge_straddles
    have zero_lt_orientation := eventually_lt_iff_of_continuousAt continuousAt_const
      (continuous_orientation start finish).continuousAt orientation_ne.symm
    have orientation_lt_zero := eventually_lt_iff_of_continuousAt
      (continuous_orientation start finish).continuousAt continuousAt_const orientation_ne
    filter_upwards [start_lt_point, point_lt_start, finish_lt_point, point_lt_finish,
      zero_lt_orientation, orientation_lt_zero] with nearby hsp hps hfp hpf ho h'o
    simp only [edgeCrosses]
    change
      ((planeY start < planeY nearby ∧ planeY nearby < planeY finish ∧
          0 < orientation start finish nearby) ∨
        (planeY finish < planeY nearby ∧ planeY nearby < planeY start ∧
          orientation start finish nearby < 0)) ↔
      ((planeY start < planeY point ∧ planeY point < planeY finish ∧
          0 < orientation start finish point) ∨
        (planeY finish < planeY point ∧ planeY point < planeY start ∧
          orientation start finish point < 0))
    simp only [hsp, hps, hfp, hpf, ho, h'o]
  · filter_upwards [start_lt_point, point_lt_start, finish_lt_point, point_lt_finish]
      with nearby hsp hps hfp hpf
    simp only [edgeStraddles] at edge_straddles
    simp only [edgeCrosses]
    change
      ((planeY start < planeY nearby ∧ planeY nearby < planeY finish ∧
          0 < orientation start finish nearby) ∨
        (planeY finish < planeY nearby ∧ planeY nearby < planeY start ∧
          orientation start finish nearby < 0)) ↔
      ((planeY start < planeY point ∧ planeY point < planeY finish ∧
          0 < orientation start finish point) ∨
        (planeY finish < planeY point ∧ planeY point < planeY start ∧
          orientation start finish point < 0))
    simp only [hsp, hps, hfp, hpf]
    rcases not_or.mp edge_straddles with ⟨first_not, second_not⟩
    constructor
    · rintro (⟨first_left, first_right, _⟩ | ⟨second_left, second_right, _⟩)
      · exact (first_not ⟨first_left, first_right⟩).elim
      · exact (second_not ⟨second_left, second_right⟩).elim
    · rintro (⟨first_left, first_right, _⟩ | ⟨second_left, second_right, _⟩)
      · exact (first_not ⟨first_left, first_right⟩).elim
      · exact (second_not ⟨second_left, second_right⟩).elim

theorem crossingEdges_eventually_eq {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane} (point_generic : RayGeneric polygon point) :
    ∀ᶠ nearby in 𝓝 point, crossingEdges polygon nearby = crossingEdges polygon point := by
  have all_edges : ∀ᶠ nearby in 𝓝 point,
      ∀ edge, edgeCrosses polygon nearby edge ↔ edgeCrosses polygon point edge :=
    Filter.eventually_all.mpr (edgeCrosses_eventually_iff polygon point_generic)
  filter_upwards [all_edges] with nearby nearby_edges
  ext edge
  simp only [crossingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  exact nearby_edges edge

theorem crossingParity_eventually_iff {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane} (point_generic : RayGeneric polygon point) :
    ∀ᶠ nearby in 𝓝 point, crossingParity polygon nearby ↔ crossingParity polygon point := by
  filter_upwards [crossingEdges_eventually_eq polygon point_generic] with nearby nearby_edges
  simp [crossingParity, nearby_edges]

theorem rayGeneric_isOpen {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) :
    IsOpen {point | RayGeneric polygon point} := by
  rw [isOpen_iff_mem_nhds]
  intro point point_generic
  have all_vertices : ∀ᶠ nearby in 𝓝 point,
      ∀ vertex, planeY nearby ≠ planeY (polygon vertex) :=
    Filter.eventually_all.mpr fun vertex ↦
      continuous_planeY.continuousAt.eventually_ne (point_generic.1 vertex)
  have all_edges : ∀ᶠ nearby in 𝓝 point,
      ∀ edge, edgeStraddles polygon nearby edge →
        orientation (polygon edge) (polygon (finRotate vertexCount edge)) nearby ≠ 0 :=
    Filter.eventually_all.mpr fun edge ↦ by
      by_cases edge_straddles : edgeStraddles polygon point edge
      · have orientation_ne := point_generic.2 edge edge_straddles
        filter_upwards [edgeStraddles_eventually_iff polygon point_generic.1 edge,
          (continuous_orientation (polygon edge) (polygon (finRotate vertexCount edge))).continuousAt
            |>.eventually_ne orientation_ne] with nearby _ nearby_orientation
        exact fun _ ↦ nearby_orientation
      · filter_upwards [edgeStraddles_eventually_iff polygon point_generic.1 edge]
          with nearby nearby_straddles
        exact fun nearby_edge_straddles ↦ False.elim (edge_straddles <|
          nearby_straddles.mp nearby_edge_straddles)
  filter_upwards [all_vertices, all_edges] with nearby nearby_vertices nearby_edges
  exact ⟨nearby_vertices, nearby_edges⟩

def genericInside {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) : Set Plane :=
  {point | RayGeneric polygon point ∧ crossingParity polygon point}

def genericOutside {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) : Set Plane :=
  {point | RayGeneric polygon point ∧ ¬crossingParity polygon point}

theorem genericInside_isOpen {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) :
    IsOpen (genericInside polygon) := by
  rw [isOpen_iff_mem_nhds]
  rintro point ⟨point_generic, point_inside⟩
  have generic_nearby : ∀ᶠ nearby in 𝓝 point, RayGeneric polygon nearby :=
    (rayGeneric_isOpen polygon).mem_nhds point_generic
  filter_upwards [generic_nearby, crossingParity_eventually_iff polygon point_generic]
    with nearby nearby_generic nearby_parity
  exact ⟨nearby_generic, nearby_parity.mpr point_inside⟩

theorem genericOutside_isOpen {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) :
    IsOpen (genericOutside polygon) := by
  rw [isOpen_iff_mem_nhds]
  rintro point ⟨point_generic, point_outside⟩
  have generic_nearby : ∀ᶠ nearby in 𝓝 point, RayGeneric polygon nearby :=
    (rayGeneric_isOpen polygon).mem_nhds point_generic
  filter_upwards [generic_nearby, crossingParity_eventually_iff polygon point_generic]
    with nearby nearby_generic nearby_parity
  exact ⟨nearby_generic, nearby_parity.not.mpr point_outside⟩

theorem polygonParity_eventually_iff_of_rayGeneric {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane} (point_generic : RayGeneric polygon point) :
    ∀ᶠ nearby in 𝓝 point, polygonParity polygon nearby ↔ polygonParity polygon point := by
  have generic_nearby : ∀ᶠ nearby in 𝓝 point, RayGeneric polygon nearby :=
    (rayGeneric_isOpen polygon).mem_nhds point_generic
  filter_upwards [generic_nearby, crossingParity_eventually_iff polygon point_generic]
    with nearby nearby_generic strict_parity
  exact (polygonParity_iff_crossingParity_of_rayGeneric polygon nearby_generic).trans <|
    strict_parity.trans (polygonParity_iff_crossingParity_of_rayGeneric polygon point_generic).symm

theorem polygonParity_eventually_iff_of_not_mem_boundary_of_vertexGeneric
    {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_not_boundary : point ∉ polygon.boundary ℝ)
    (vertex_generic : ∀ vertex, planeY point ≠ planeY (polygon vertex)) :
    ∀ᶠ nearby in 𝓝 point, polygonParity polygon nearby ↔ polygonParity polygon point :=
  polygonParity_eventually_iff_of_rayGeneric polygon
    (rayGeneric_of_not_mem_boundary polygon point_not_boundary vertex_generic)

def PolygonParityLocallyConstant {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : Prop :=
  ∀ ⦃point : Plane⦄, point ∉ polygon.boundary ℝ →
    ∀ᶠ nearby in 𝓝 point, polygonParity polygon nearby ↔ polygonParity polygon point

theorem polygonParity_locallyConstant {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : PolygonParityLocallyConstant polygon := by
  intro point point_not_boundary
  exact polygonParity_eventually_iff_of_not_mem_boundary polygon point_not_boundary

theorem polygonInside_isOpen_of_parityLocallyConstant {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount)
    (parity_locally_constant : PolygonParityLocallyConstant polygon) :
    IsOpen (polygonInside polygon) := by
  rw [isOpen_iff_mem_nhds]
  rintro point ⟨point_not_boundary, point_parity⟩
  have off_boundary_nearby : ∀ᶠ nearby in 𝓝 point, nearby ∉ polygon.boundary ℝ :=
    (polygonBoundary_isClosed polygon).isOpen_compl.mem_nhds point_not_boundary
  filter_upwards [off_boundary_nearby, parity_locally_constant point_not_boundary]
    with nearby nearby_not_boundary nearby_parity
  exact ⟨nearby_not_boundary, nearby_parity.mpr point_parity⟩

theorem polygonOutside_isOpen_of_parityLocallyConstant {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount)
    (parity_locally_constant : PolygonParityLocallyConstant polygon) :
    IsOpen (polygonOutside polygon) := by
  rw [isOpen_iff_mem_nhds]
  rintro point ⟨point_not_boundary, point_parity⟩
  have off_boundary_nearby : ∀ᶠ nearby in 𝓝 point, nearby ∉ polygon.boundary ℝ :=
    (polygonBoundary_isClosed polygon).isOpen_compl.mem_nhds point_not_boundary
  filter_upwards [off_boundary_nearby, parity_locally_constant point_not_boundary]
    with nearby nearby_not_boundary nearby_parity
  exact ⟨nearby_not_boundary, nearby_parity.not.mpr point_parity⟩

theorem polygonInside_isOpen {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) :
    IsOpen (polygonInside polygon) :=
  polygonInside_isOpen_of_parityLocallyConstant polygon (polygonParity_locallyConstant polygon)

theorem polygonOutside_isOpen {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) :
    IsOpen (polygonOutside polygon) :=
  polygonOutside_isOpen_of_parityLocallyConstant polygon (polygonParity_locallyConstant polygon)

theorem frontier_polygonInside_subset_boundary {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    frontier (polygonInside polygon) ⊆ polygon.boundary ℝ := by
  have frontier_disjoint_complement :
      Disjoint (frontier (polygonInside polygon)) (polygon.boundary ℝ)ᶜ := by
    rw [← polygonInside_union_polygonOutside]
    exact (disjoint_frontier_iff_isOpen.mpr (polygonInside_isOpen polygon)).union_right
      ((polygonInside_disjoint_polygonOutside polygon).frontier_left
        (polygonOutside_isOpen polygon))
  simpa using Set.subset_compl_iff_disjoint_right.mpr frontier_disjoint_complement

theorem frontier_polygonOutside_subset_boundary {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    frontier (polygonOutside polygon) ⊆ polygon.boundary ℝ := by
  have frontier_disjoint_complement :
      Disjoint (frontier (polygonOutside polygon)) (polygon.boundary ℝ)ᶜ := by
    rw [← polygonInside_union_polygonOutside]
    exact ((polygonInside_disjoint_polygonOutside polygon).symm.frontier_left
      (polygonInside_isOpen polygon)).union_right
      (disjoint_frontier_iff_isOpen.mpr (polygonOutside_isOpen polygon))
  simpa using Set.subset_compl_iff_disjoint_right.mpr frontier_disjoint_complement

theorem polygonBoundary_eq_union_frontiers {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    polygon.boundary ℝ =
      frontier (polygonInside polygon) ∪ frontier (polygonOutside polygon) := by
  apply Set.Subset.antisymm
  · calc
      polygon.boundary ℝ = frontier (polygon.boundary ℝ)ᶜ := by
        rw [frontier_compl, (polygonBoundary_isClosed polygon).frontier_eq,
          polygonBoundary_interior_eq_empty, Set.sdiff_empty]
      _ = frontier (polygonInside polygon ∪ polygonOutside polygon) :=
        congrArg frontier (polygonInside_union_polygonOutside polygon).symm
      _ ⊆ frontier (polygonInside polygon) ∪ frontier (polygonOutside polygon) :=
        (frontier_union_subset _ _).trans
          (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)
  · exact Set.union_subset (frontier_polygonInside_subset_boundary polygon)
      (frontier_polygonOutside_subset_boundary polygon)

theorem SimplePolygonData.boundary_subset_parityFrontiers_of_all_nonhorizontal
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon)
    (all_nonhorizontal : ∀ edge,
      planeY (polygon edge) ≠ planeY (polygon (finRotate vertexCount edge))) :
    polygon.boundary ℝ ⊆
      frontier (polygonInside polygon) ∩ frontier (polygonOutside polygon) := by
  apply polygonBoundary_subset_of_isClosed_of_openSegment_subset polygon
    (isClosed_frontier.inter isClosed_frontier)
  intro edge point point_mem
  exact simple.mem_frontier_inside_inter_frontier_outside_of_nonhorizontal point_mem
    (all_nonhorizontal edge)

theorem SimplePolygonData.frontier_polygonInside_eq_boundary_of_all_nonhorizontal
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon)
    (all_nonhorizontal : ∀ edge,
      planeY (polygon edge) ≠ planeY (polygon (finRotate vertexCount edge))) :
    frontier (polygonInside polygon) = polygon.boundary ℝ := by
  exact Set.Subset.antisymm (frontier_polygonInside_subset_boundary polygon)
    fun point point_mem ↦
      (simple.boundary_subset_parityFrontiers_of_all_nonhorizontal all_nonhorizontal
        point_mem).1

theorem SimplePolygonData.frontier_polygonOutside_eq_boundary_of_all_nonhorizontal
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon)
    (all_nonhorizontal : ∀ edge,
      planeY (polygon edge) ≠ planeY (polygon (finRotate vertexCount edge))) :
    frontier (polygonOutside polygon) = polygon.boundary ℝ := by
  exact Set.Subset.antisymm (frontier_polygonOutside_subset_boundary polygon)
    fun point point_mem ↦
      (simple.boundary_subset_parityFrontiers_of_all_nonhorizontal all_nonhorizontal
        point_mem).2

theorem SimplePolygonData.frontier_shearedInside_eq_boundary
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    frontier (polygonInside (shearPolygon (polygonShearSlope polygon) polygon)) =
      (shearPolygon (polygonShearSlope polygon) polygon).boundary ℝ := by
  exact (simple.shear _).frontier_polygonInside_eq_boundary_of_all_nonhorizontal
    simple.shear_nonhorizontal

theorem SimplePolygonData.frontier_shearedOutside_eq_boundary
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    frontier (polygonOutside (shearPolygon (polygonShearSlope polygon) polygon)) =
      (shearPolygon (polygonShearSlope polygon) polygon).boundary ℝ := by
  exact (simple.shear _).frontier_polygonOutside_eq_boundary_of_all_nonhorizontal
    simple.shear_nonhorizontal

noncomputable def normalizedPolygonInside {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : Set Plane :=
  planeShear (polygonShearSlope polygon) ⁻¹'
    polygonInside (shearPolygon (polygonShearSlope polygon) polygon)

noncomputable def normalizedPolygonOutside {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : Set Plane :=
  planeShear (polygonShearSlope polygon) ⁻¹'
    polygonOutside (shearPolygon (polygonShearSlope polygon) polygon)

theorem normalizedPolygonInside_isOpen {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : IsOpen (normalizedPolygonInside polygon) := by
  exact (polygonInside_isOpen _).preimage (planeShear _).continuous

theorem normalizedPolygonOutside_isOpen {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : IsOpen (normalizedPolygonOutside polygon) := by
  exact (polygonOutside_isOpen _).preimage (planeShear _).continuous

theorem normalizedPolygon_complement_eq {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    (polygon.boundary ℝ)ᶜ = normalizedPolygonInside polygon ∪ normalizedPolygonOutside polygon := by
  ext point
  change point ∉ polygon.boundary ℝ ↔
    planeShear (polygonShearSlope polygon) point ∈
      polygonInside (shearPolygon (polygonShearSlope polygon) polygon) ∪
        polygonOutside (shearPolygon (polygonShearSlope polygon) polygon)
  rw [polygonInside_union_polygonOutside]
  simp only [Set.mem_compl_iff]
  rw [shearPolygon_boundary]
  exact not_congr (planeShear (polygonShearSlope polygon)).injective.mem_set_image.symm

theorem normalizedPolygonInside_disjoint_outside {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    Disjoint (normalizedPolygonInside polygon) (normalizedPolygonOutside polygon) := by
  exact (polygonInside_disjoint_polygonOutside _).preimage _

theorem SimplePolygonData.frontier_normalizedInside_eq_boundary
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    frontier (normalizedPolygonInside polygon) = polygon.boundary ℝ := by
  change frontier ((planeShear _).toHomeomorph ⁻¹'
    polygonInside (shearPolygon (polygonShearSlope polygon) polygon)) = _
  rw [← (planeShear _).toHomeomorph.preimage_frontier,
    simple.frontier_shearedInside_eq_boundary, shearPolygon_boundary]
  ext point
  exact (planeShear (polygonShearSlope polygon)).injective.mem_set_image

theorem SimplePolygonData.frontier_normalizedOutside_eq_boundary
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    frontier (normalizedPolygonOutside polygon) = polygon.boundary ℝ := by
  change frontier ((planeShear _).toHomeomorph ⁻¹'
    polygonOutside (shearPolygon (polygonShearSlope polygon) polygon)) = _
  rw [← (planeShear _).toHomeomorph.preimage_frontier,
    simple.frontier_shearedOutside_eq_boundary, shearPolygon_boundary]
  ext point
  exact (planeShear (polygonShearSlope polygon)).injective.mem_set_image

theorem SimplePolygonData.polygonBoundary_nonempty
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) : (polygon.boundary ℝ).Nonempty := by
  have vertexCount_pos : 0 < vertexCount := (by omega : 0 < 3).trans_le simple.three_le
  let first : Fin vertexCount := ⟨0, vertexCount_pos⟩
  exact ⟨polygon first, by
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem first (left_mem_affineSegment ℝ _ _)⟩

theorem SimplePolygonData.normalizedPolygonInside_nonempty
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) : (normalizedPolygonInside polygon).Nonempty := by
  apply (nonempty_frontier_iff.mp ?_).1
  rw [simple.frontier_normalizedInside_eq_boundary]
  exact simple.polygonBoundary_nonempty

theorem SimplePolygonData.normalizedPolygonOutside_nonempty
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) : (normalizedPolygonOutside polygon).Nonempty := by
  apply (nonempty_frontier_iff.mp ?_).1
  rw [simple.frontier_normalizedOutside_eq_boundary]
  exact simple.polygonBoundary_nonempty

theorem polygonFrontiers_inter_nonempty_of_regions_nonempty {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertexCount_pos : 0 < vertexCount)
    (inside_nonempty : (polygonInside polygon).Nonempty)
    (outside_nonempty : (polygonOutside polygon).Nonempty) :
    (frontier (polygonInside polygon) ∩ frontier (polygonOutside polygon)).Nonempty := by
  let first : Fin vertexCount := ⟨0, vertexCount_pos⟩
  have first_mem_boundary : polygon first ∈ polygon.boundary ℝ := by
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem first (left_mem_affineSegment ℝ _ _)
  have inside_ne_univ : polygonInside polygon ≠ Set.univ := by
    intro inside_eq
    have first_mem_inside : polygon first ∈ polygonInside polygon :=
      inside_eq.symm ▸ Set.mem_univ _
    exact first_mem_inside.1 first_mem_boundary
  have outside_ne_univ : polygonOutside polygon ≠ Set.univ := by
    intro outside_eq
    have first_mem_outside : polygon first ∈ polygonOutside polygon :=
      outside_eq.symm ▸ Set.mem_univ _
    exact first_mem_outside.1 first_mem_boundary
  have inside_frontier_nonempty : (frontier (polygonInside polygon)).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro frontier_eq
    rcases frontier_eq_empty_iff.mp frontier_eq with inside_empty | inside_univ
    · exact inside_nonempty.ne_empty inside_empty
    · exact inside_ne_univ inside_univ
  have outside_frontier_nonempty : (frontier (polygonOutside polygon)).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro frontier_eq
    rcases frontier_eq_empty_iff.mp frontier_eq with outside_empty | outside_univ
    · exact outside_nonempty.ne_empty outside_empty
    · exact outside_ne_univ outside_univ
  by_contra frontiers_disjoint
  rw [Set.not_nonempty_iff_eq_empty] at frontiers_disjoint
  let insideFrontier := frontier (polygonInside polygon)
  let outsideFrontier := frontier (polygonOutside polygon)
  have boundary_cover : polygon.boundary ℝ = insideFrontier ∪ outsideFrontier :=
    polygonBoundary_eq_union_frontiers polygon
  have boundary_subset_complements :
      polygon.boundary ℝ ⊆ outsideFrontierᶜ ∪ insideFrontierᶜ := by
    rw [boundary_cover]
    intro point point_mem
    rcases point_mem with point_mem_inside | point_mem_outside
    · exact Or.inl fun point_mem_outside =>
        Set.eq_empty_iff_forall_notMem.mp frontiers_disjoint point
          ⟨point_mem_inside, point_mem_outside⟩
    · exact Or.inr fun point_mem_inside =>
        Set.eq_empty_iff_forall_notMem.mp frontiers_disjoint point
          ⟨point_mem_inside, point_mem_outside⟩
  have boundary_meets_outside_complement :
      (polygon.boundary ℝ ∩ outsideFrontierᶜ).Nonempty := by
    obtain ⟨point, point_mem_inside⟩ := inside_frontier_nonempty
    refine ⟨point, frontier_polygonInside_subset_boundary polygon point_mem_inside, ?_⟩
    intro point_mem_outside
    exact Set.eq_empty_iff_forall_notMem.mp frontiers_disjoint point
      ⟨point_mem_inside, point_mem_outside⟩
  have boundary_meets_inside_complement :
      (polygon.boundary ℝ ∩ insideFrontierᶜ).Nonempty := by
    obtain ⟨point, point_mem_outside⟩ := outside_frontier_nonempty
    refine ⟨point, frontier_polygonOutside_subset_boundary polygon point_mem_outside, ?_⟩
    intro point_mem_inside
    exact Set.eq_empty_iff_forall_notMem.mp frontiers_disjoint point
      ⟨point_mem_inside, point_mem_outside⟩
  obtain ⟨point, point_mem_boundary, point_outside_both⟩ :=
    (polygonBoundary_isConnected polygon vertexCount_pos).isPreconnected
      outsideFrontierᶜ insideFrontierᶜ isClosed_frontier.isOpen_compl
      isClosed_frontier.isOpen_compl boundary_subset_complements
      boundary_meets_outside_complement boundary_meets_inside_complement
  rw [boundary_cover] at point_mem_boundary
  rcases point_mem_boundary with point_mem_inside | point_mem_outside
  · exact point_outside_both.2 point_mem_inside
  · exact point_outside_both.1 point_mem_outside

def triangleUpperHeight (triangle : PlanarTriangle) : ℝ :=
  max (max (planeY (triangle.points 0)) (planeY (triangle.points 1)))
    (planeY (triangle.points 2)) + 1

noncomputable def triangleUpperPoint (triangle : PlanarTriangle) : Plane :=
  EuclideanSpace.single (1 : Fin 2) (triangleUpperHeight triangle)

theorem triangle_vertex_planeY_lt_upperHeight (triangle : PlanarTriangle) (index : Fin 3) :
    planeY (triangle.points index) < triangleUpperHeight triangle := by
  fin_cases index <;> simp [triangleUpperHeight] <;> linarith [le_max_left
    (planeY (triangle.points 0)) (planeY (triangle.points 1)), le_max_right
    (planeY (triangle.points 0)) (planeY (triangle.points 1)), le_max_left
    (max (planeY (triangle.points 0)) (planeY (triangle.points 1)))
      (planeY (triangle.points 2)), le_max_right
    (max (planeY (triangle.points 0)) (planeY (triangle.points 1)))
      (planeY (triangle.points 2))]

@[simp] theorem triangleUpperPoint_planeY (triangle : PlanarTriangle) :
    planeY (triangleUpperPoint triangle) = triangleUpperHeight triangle := by
  simp [triangleUpperPoint, planeY]

theorem triangleUpperPoint_not_mem_closedInterior (triangle : PlanarTriangle) :
    triangleUpperPoint triangle ∉ triangle.closedInterior := by
  rintro ⟨weights, weights_sum, weights_mem, point_eq⟩
  have combination_eq :
      (∑ index, weights index • triangle.points index) = triangleUpperPoint triangle := by
    rw [← Finset.univ.affineCombination_eq_linear_combination _ _ weights_sum]
    exact point_eq
  have coordinate_eq := congrArg planeY combination_eq
  rw [triangleUpperPoint_planeY] at coordinate_eq
  simp [Fin.sum_univ_succ, planeY] at coordinate_eq
  have weight_zero_nonneg : 0 ≤ weights 0 := (weights_mem 0).1
  have weight_one_nonneg : 0 ≤ weights 1 := (weights_mem 1).1
  have weight_two_nonneg : 0 ≤ weights 2 := (weights_mem 2).1
  have first_lt := triangle_vertex_planeY_lt_upperHeight triangle 0
  have second_lt := triangle_vertex_planeY_lt_upperHeight triangle 1
  have third_lt := triangle_vertex_planeY_lt_upperHeight triangle 2
  simp only [planeY] at first_lt second_lt third_lt
  rw [Fin.sum_univ_three] at weights_sum
  have weighted_first_le := mul_le_mul_of_nonneg_left first_lt.le weight_zero_nonneg
  have weighted_second_le := mul_le_mul_of_nonneg_left second_lt.le weight_one_nonneg
  have weighted_third_le := mul_le_mul_of_nonneg_left third_lt.le weight_two_nonneg
  have weighted_height_eq :
      weights 0 * triangleUpperHeight triangle +
          (weights 1 * triangleUpperHeight triangle +
            weights 2 * triangleUpperHeight triangle) = triangleUpperHeight triangle := by
    calc
      _ = (weights 0 + weights 1 + weights 2) * triangleUpperHeight triangle := by ring
      _ = triangleUpperHeight triangle := by rw [weights_sum, one_mul]
  rcases lt_or_eq_of_le weight_zero_nonneg with weight_zero_pos | weight_zero_eq
  · have weighted_first_lt := mul_lt_mul_of_pos_left first_lt weight_zero_pos
    linarith
  · rcases lt_or_eq_of_le weight_one_nonneg with weight_one_pos | weight_one_eq
    · have weighted_second_lt := mul_lt_mul_of_pos_left second_lt weight_one_pos
      linarith
    · have weight_two_pos : 0 < weights 2 := by linarith
      have weighted_third_lt := mul_lt_mul_of_pos_left third_lt weight_two_pos
      linarith

theorem triangleUpperPoint_not_polygonParity (triangle : PlanarTriangle) :
    ¬polygonParity (Affine.Triangle.toPolygon triangle) (triangleUpperPoint triangle) := by
  have first_lt := triangle_vertex_planeY_lt_upperHeight triangle 0
  have second_lt := triangle_vertex_planeY_lt_upperHeight triangle 1
  have third_lt := triangle_vertex_planeY_lt_upperHeight triangle 2
  have crossings_empty :
      halfOpenCrossingEdges (Affine.Triangle.toPolygon triangle) (triangleUpperPoint triangle) = ∅ := by
    ext edge
    fin_cases edge <;> simp [halfOpenCrossingEdges, edgeCrossesHalfOpen,
      halfOpenSegmentCrosses, triangleUpperPoint_planeY,
      not_lt_of_ge first_lt.le, not_lt_of_ge second_lt.le, not_lt_of_ge third_lt.le]
  simp [polygonParity, crossings_empty]

theorem triangleUpperPoint_not_mem_polygonBoundary (triangle : PlanarTriangle) :
    triangleUpperPoint triangle ∉ (Affine.Triangle.toPolygon triangle).boundary ℝ := by
  rw [planarTriangle_polygonBoundary_eq_frontier]
  intro point_mem_frontier
  apply triangleUpperPoint_not_mem_closedInterior triangle
  simpa [triangle.isClosed_closedInterior.closure_eq] using
    (frontier_subset_closure point_mem_frontier)

theorem triangleUpperPoint_mem_polygonOutside (triangle : PlanarTriangle) :
    triangleUpperPoint triangle ∈
      polygonOutside (Affine.Triangle.toPolygon triangle) :=
  ⟨triangleUpperPoint_not_mem_polygonBoundary triangle,
    triangleUpperPoint_not_polygonParity triangle⟩

theorem IsPreconnected.subset_left_of_open_partition {region left right : Set Plane}
    (region_preconnected : IsPreconnected region)
    (left_open : IsOpen left) (right_open : IsOpen right)
    (region_subset : region ⊆ left ∪ right) (left_right_disjoint : Disjoint left right)
    {point : Plane} (point_mem_region : point ∈ region) (point_mem_left : point ∈ left) :
    region ⊆ left := by
  have region_triple_inter_empty : region ∩ (left ∩ right) = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨candidate, _, candidate_left, candidate_right⟩
    exact Set.disjoint_left.mp left_right_disjoint candidate_left candidate_right
  rcases (isPreconnected_iff_subset_of_disjoint.mp region_preconnected)
      left right left_open right_open region_subset region_triple_inter_empty with
    region_left | region_right
  · exact region_left
  · exact (Set.disjoint_left.mp left_right_disjoint point_mem_left
      (region_right point_mem_region)).elim

theorem isConnected_both_of_open_partition_of_component_card_eq_two
    {region left right : Set Plane}
    (left_open : IsOpen left) (right_open : IsOpen right)
    (region_eq : region = left ∪ right) (left_right_disjoint : Disjoint left right)
    (left_nonempty : left.Nonempty) (right_nonempty : right.Nonempty)
    (component_card : Nat.card (ConnectedComponents (region : Set Plane)) = 2) :
    IsConnected left ∧ IsConnected right := by
  let regionSubtype := (region : Set Plane)
  have component_class_eq (first second : regionSubtype) :
      (first : ConnectedComponents regionSubtype) = second ↔
        connectedComponentIn region first = connectedComponentIn region second := by
    rw [ConnectedComponents.coe_eq_coe,
      connectedComponentIn_eq_image first.property,
      connectedComponentIn_eq_image second.property]
    constructor
    · exact fun components_eq ↦ congrArg (fun points ↦ Subtype.val '' points) components_eq
    · exact fun images_eq ↦ Set.image_injective.mpr Subtype.val_injective images_eq
  have side_connected (primary secondary : Set Plane)
      (primary_open : IsOpen primary) (secondary_open : IsOpen secondary)
      (cover : region = primary ∪ secondary) (disjoint : Disjoint primary secondary)
      (primary_nonempty : primary.Nonempty) (secondary_nonempty : secondary.Nonempty) :
      IsConnected primary := by
    have primary_subset_region : primary ⊆ region := by
      rw [cover]
      exact Set.subset_union_left
    have secondary_subset_region : secondary ⊆ region := by
      rw [cover]
      exact Set.subset_union_right
    have component_subset_primary {point : Plane} (point_mem : point ∈ primary) :
        connectedComponentIn region point ⊆ primary := by
      apply IsPreconnected.subset_left_of_open_partition
        isPreconnected_connectedComponentIn primary_open secondary_open
      · simpa only [cover] using connectedComponentIn_subset region point
      · exact disjoint
      · exact mem_connectedComponentIn (primary_subset_region point_mem)
      · exact point_mem
    obtain ⟨base, base_mem⟩ := primary_nonempty
    let baseSubtype : regionSubtype := ⟨base, primary_subset_region base_mem⟩
    obtain ⟨otherClass, other_ne_base, other_unique⟩ :=
      (Nat.card_eq_two_iff' (baseSubtype : ConnectedComponents regionSubtype)).mp
        component_card
    have classes_ne_of_opposite_sides {primaryPoint secondaryPoint : Plane}
        (primary_mem : primaryPoint ∈ primary) (secondary_mem : secondaryPoint ∈ secondary) :
        ((⟨primaryPoint, primary_subset_region primary_mem⟩ : regionSubtype) :
            ConnectedComponents regionSubtype) ≠
          (⟨secondaryPoint, secondary_subset_region secondary_mem⟩ : regionSubtype) := by
      intro classes_eq
      have components_eq := (component_class_eq
        ⟨primaryPoint, primary_subset_region primary_mem⟩
        ⟨secondaryPoint, secondary_subset_region secondary_mem⟩).mp classes_eq
      have secondary_mem_primary_component :
          secondaryPoint ∈ connectedComponentIn region primaryPoint := by
        rw [components_eq]
        exact mem_connectedComponentIn (secondary_subset_region secondary_mem)
      exact Set.disjoint_left.mp disjoint
        (component_subset_primary primary_mem secondary_mem_primary_component) secondary_mem
    have primary_eq_component : primary = connectedComponentIn region base := by
      apply Set.Subset.antisymm
      · intro point point_mem
        let pointSubtype : regionSubtype := ⟨point, primary_subset_region point_mem⟩
        have point_class_eq_base :
            (pointSubtype : ConnectedComponents regionSubtype) = baseSubtype := by
          by_contra point_ne_base
          have point_eq_other := other_unique pointSubtype point_ne_base
          obtain ⟨secondaryPoint, secondary_mem⟩ := secondary_nonempty
          let secondarySubtype : regionSubtype :=
            ⟨secondaryPoint, secondary_subset_region secondary_mem⟩
          have secondary_ne_base :
              (secondarySubtype : ConnectedComponents regionSubtype) ≠ baseSubtype :=
            Ne.symm (classes_ne_of_opposite_sides base_mem secondary_mem)
          have secondary_eq_other := other_unique secondarySubtype secondary_ne_base
          exact classes_ne_of_opposite_sides point_mem secondary_mem
            (point_eq_other.trans secondary_eq_other.symm)
        have components_eq :=
          (component_class_eq pointSubtype baseSubtype).mp point_class_eq_base
        rw [← components_eq]
        exact mem_connectedComponentIn (primary_subset_region point_mem)
      · exact component_subset_primary base_mem
    rw [primary_eq_component]
    exact isConnected_connectedComponentIn_iff.mpr (primary_subset_region base_mem)
  exact ⟨side_connected left right left_open right_open region_eq left_right_disjoint
      left_nonempty right_nonempty,
    side_connected right left right_open left_open (region_eq.trans (Set.union_comm left right))
      left_right_disjoint.symm right_nonempty left_nonempty⟩

theorem SimplePolygonData.normalizedRegions_isConnected_of_component_card_eq_two
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon)
    (component_card :
      Nat.card (ConnectedComponents ((polygon.boundary ℝ)ᶜ : Set Plane)) = 2) :
    IsConnected (normalizedPolygonInside polygon) ∧
      IsConnected (normalizedPolygonOutside polygon) := by
  exact isConnected_both_of_open_partition_of_component_card_eq_two
    (normalizedPolygonInside_isOpen polygon) (normalizedPolygonOutside_isOpen polygon)
    (normalizedPolygon_complement_eq polygon)
    (normalizedPolygonInside_disjoint_outside polygon)
    simple.normalizedPolygonInside_nonempty simple.normalizedPolygonOutside_nonempty
    component_card

theorem SimplePolygonData.normalizedRegions_isConnected
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    IsConnected (normalizedPolygonInside polygon) ∧
      IsConnected (normalizedPolygonOutside polygon) :=
  simple.normalizedRegions_isConnected_of_component_card_eq_two
    simple.polygonBoundary_component_card_eq_two

theorem SimplePolygonData.normalizedPolygonInside_compl_eq_closure_outside
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    (normalizedPolygonInside polygon)ᶜ = closure (normalizedPolygonOutside polygon) := by
  rw [closure_eq_self_union_frontier, simple.frontier_normalizedOutside_eq_boundary]
  apply Set.Subset.antisymm
  · intro point point_not_inside
    by_cases point_mem_boundary : point ∈ polygon.boundary ℝ
    · exact Or.inr point_mem_boundary
    · apply Or.inl
      have point_mem_complement : point ∈ (polygon.boundary ℝ)ᶜ := point_mem_boundary
      rw [normalizedPolygon_complement_eq polygon] at point_mem_complement
      exact point_mem_complement.resolve_left point_not_inside
  · rintro point (point_mem_outside | point_mem_boundary)
    · intro point_mem_inside
      exact Set.disjoint_left.mp (normalizedPolygonInside_disjoint_outside polygon)
        point_mem_inside point_mem_outside
    · intro point_mem_inside
      have point_mem_complement : point ∈ (polygon.boundary ℝ)ᶜ := by
        rw [normalizedPolygon_complement_eq polygon]
        exact Or.inl point_mem_inside
      exact point_mem_complement point_mem_boundary

theorem SimplePolygonData.normalizedPolygonInside_compl_isConnected
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    IsConnected (normalizedPolygonInside polygon)ᶜ := by
  rw [simple.normalizedPolygonInside_compl_eq_closure_outside]
  exact simple.normalizedRegions_isConnected.2.closure

theorem planarTriangle_topologicalInterior_subset_polygonInside (triangle : PlanarTriangle) :
    interior triangle.closedInterior ⊆
      polygonInside (Affine.Triangle.toPolygon triangle) := by
  let polygon := Affine.Triangle.toPolygon triangle
  let data := planarTriangleFrontierData triangle
  have region_subset : interior triangle.closedInterior ⊆
      polygonInside polygon ∪ polygonOutside polygon := by
    rw [polygonInside_union_polygonOutside]
    intro point point_mem_interior point_mem_boundary
    rw [planarTriangle_polygonBoundary_eq_frontier] at point_mem_boundary
    exact Set.disjoint_left.mp disjoint_interior_frontier
      point_mem_interior point_mem_boundary
  have centroid_mem_interior : triangle.centroid ∈ interior triangle.closedInterior := by
    rw [← planarTriangle_interior_eq_topologicalInterior]
    exact planarTriangle_centroid_mem_interior triangle
  have centroid_not_boundary :
      triangle.centroid ∉ (Affine.Triangle.toPolygon triangle).boundary ℝ := by
    rw [planarTriangle_polygonBoundary_eq_frontier]
    exact Set.disjoint_left.mp disjoint_interior_frontier centroid_mem_interior
  exact IsPreconnected.subset_left_of_open_partition
    data.inside_isConnected.isPreconnected
    (polygonInside_isOpen polygon) (polygonOutside_isOpen polygon) region_subset
    (polygonInside_disjoint_polygonOutside polygon) centroid_mem_interior
    ⟨centroid_not_boundary, planarTriangle_centroid_polygonParity triangle⟩

theorem planarTriangle_compl_closedInterior_subset_polygonOutside (triangle : PlanarTriangle) :
    triangle.closedInteriorᶜ ⊆
      polygonOutside (Affine.Triangle.toPolygon triangle) := by
  let polygon := Affine.Triangle.toPolygon triangle
  let data := planarTriangleFrontierData triangle
  have region_subset : triangle.closedInteriorᶜ ⊆
      polygonOutside polygon ∪ polygonInside polygon := by
    rw [Set.union_comm, polygonInside_union_polygonOutside]
    intro point point_mem_compl point_mem_boundary
    apply point_mem_compl
    rw [planarTriangle_polygonBoundary_eq_frontier] at point_mem_boundary
    simpa [triangle.isClosed_closedInterior.closure_eq] using
      (frontier_subset_closure point_mem_boundary)
  exact IsPreconnected.subset_left_of_open_partition
    data.outside_isConnected.isPreconnected
    (polygonOutside_isOpen polygon) (polygonInside_isOpen polygon) region_subset
    (polygonInside_disjoint_polygonOutside polygon).symm
    (triangleUpperPoint_not_mem_closedInterior triangle)
    (triangleUpperPoint_mem_polygonOutside triangle)

theorem planarTriangle_polygonInside_eq_interior (triangle : PlanarTriangle) :
    polygonInside (Affine.Triangle.toPolygon triangle) = interior triangle.closedInterior := by
  apply Set.Subset.antisymm
  · intro point point_mem_inside
    have point_not_frontier : point ∉ frontier triangle.closedInterior := by
      rw [← planarTriangle_polygonBoundary_eq_frontier]
      exact point_mem_inside.1
    have point_mem_complement : point ∈ (frontier triangle.closedInterior)ᶜ :=
      point_not_frontier
    rcases (convex_frontier_complement_eq triangle.isClosed_closedInterior ▸
      point_mem_complement) with point_mem_interior | point_mem_exterior
    · exact point_mem_interior
    · exact (Set.disjoint_left.mp
        (polygonInside_disjoint_polygonOutside (Affine.Triangle.toPolygon triangle))
        point_mem_inside
        (planarTriangle_compl_closedInterior_subset_polygonOutside triangle
          point_mem_exterior)).elim
  · exact planarTriangle_topologicalInterior_subset_polygonInside triangle

theorem planarTriangle_polygonOutside_eq_compl_closedInterior (triangle : PlanarTriangle) :
    polygonOutside (Affine.Triangle.toPolygon triangle) = triangle.closedInteriorᶜ := by
  apply Set.Subset.antisymm
  · intro point point_mem_outside
    have point_not_frontier : point ∉ frontier triangle.closedInterior := by
      rw [← planarTriangle_polygonBoundary_eq_frontier]
      exact point_mem_outside.1
    have point_mem_complement : point ∈ (frontier triangle.closedInterior)ᶜ :=
      point_not_frontier
    rcases (convex_frontier_complement_eq triangle.isClosed_closedInterior ▸
      point_mem_complement) with point_mem_interior | point_mem_exterior
    · exact (Set.disjoint_left.mp
        (polygonInside_disjoint_polygonOutside (Affine.Triangle.toPolygon triangle))
        (planarTriangle_topologicalInterior_subset_polygonInside triangle point_mem_interior)
        point_mem_outside).elim
    · exact point_mem_exterior
  · exact planarTriangle_compl_closedInterior_subset_polygonOutside triangle

noncomputable def polygonCoordinateBound {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : ℝ :=
  (∑ vertex, ‖polygon vertex‖) + 1

def polygonCoordinateBox {vertexCount : ℕ} (polygon : Polygon Plane vertexCount) : Set Plane :=
  {point | -polygonCoordinateBound polygon < planeX point ∧
    planeX point < polygonCoordinateBound polygon ∧
    -polygonCoordinateBound polygon < planeY point ∧
    planeY point < polygonCoordinateBound polygon}

theorem abs_planeCoordinate_le_norm (point : Plane) (coordinate : Fin 2) :
    |point coordinate| ≤ ‖point‖ := by
  have bound := abs_real_inner_le_norm
    (EuclideanSpace.single coordinate (1 : ℝ)) point
  simpa [EuclideanSpace.inner_single_left] using bound

theorem polygonCoordinateBound_pos {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : 0 < polygonCoordinateBound polygon := by
  unfold polygonCoordinateBound
  positivity

theorem polygon_vertex_abs_coordinate_lt_bound {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertex : Fin vertexCount) (coordinate : Fin 2) :
    |polygon vertex coordinate| < polygonCoordinateBound polygon := by
  have norm_le_sum : ‖polygon vertex‖ ≤ ∑ index, ‖polygon index‖ := by
    exact Finset.single_le_sum (fun index _ ↦ norm_nonneg (polygon index))
      (Finset.mem_univ vertex)
  have coordinate_le_sum :=
    (abs_planeCoordinate_le_norm (polygon vertex) coordinate).trans norm_le_sum
  unfold polygonCoordinateBound
  linarith

theorem polygon_vertex_planeX_mem_Ioo {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertex : Fin vertexCount) :
    planeX (polygon vertex) ∈
      Set.Ioo (-polygonCoordinateBound polygon) (polygonCoordinateBound polygon) := by
  have bound := polygon_vertex_abs_coordinate_lt_bound polygon vertex (0 : Fin 2)
  simpa [planeX, abs_lt] using bound

theorem polygon_vertex_planeY_mem_Ioo {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (vertex : Fin vertexCount) :
    planeY (polygon vertex) ∈
      Set.Ioo (-polygonCoordinateBound polygon) (polygonCoordinateBound polygon) := by
  have bound := polygon_vertex_abs_coordinate_lt_bound polygon vertex (1 : Fin 2)
  simpa [planeY, abs_lt] using bound

theorem planeCoordinate_mem_Ioo_of_mem_affineSegment {start finish point : Plane}
    {lower upper : ℝ} (coordinate : Fin 2)
    (start_mem : start coordinate ∈ Set.Ioo lower upper)
    (finish_mem : finish coordinate ∈ Set.Ioo lower upper)
    (point_mem : point ∈ affineSegment ℝ start finish) :
    point coordinate ∈ Set.Ioo lower upper := by
  rcases point_mem with ⟨scale, scale_mem, rfl⟩
  have coordinate_mem :=
    (convex_Ioo lower upper).lineMap_mem start_mem finish_mem scale_mem
  simpa [AffineMap.lineMap_apply_module] using coordinate_mem

theorem polygonBoundary_subset_coordinateBox {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    polygon.boundary ℝ ⊆ polygonCoordinateBox polygon := by
  intro point point_mem
  rw [Polygon.boundary, Set.mem_iUnion] at point_mem
  obtain ⟨edge, point_mem_edge⟩ := point_mem
  have x_mem := planeCoordinate_mem_Ioo_of_mem_affineSegment (0 : Fin 2)
    (polygon_vertex_planeX_mem_Ioo polygon edge)
    (polygon_vertex_planeX_mem_Ioo polygon (finRotate vertexCount edge)) point_mem_edge
  have y_mem := planeCoordinate_mem_Ioo_of_mem_affineSegment (1 : Fin 2)
    (polygon_vertex_planeY_mem_Ioo polygon edge)
    (polygon_vertex_planeY_mem_Ioo polygon (finRotate vertexCount edge)) point_mem_edge
  exact ⟨x_mem.1, x_mem.2, y_mem.1, y_mem.2⟩

theorem orientation_neg_of_endpoints_left {start finish point : Plane}
    (start_left : planeX start < planeX point)
    (finish_left : planeX finish < planeX point)
    (start_below : planeY start ≤ planeY point)
    (finish_above : planeY point < planeY finish) :
    orientation start finish point < 0 := by
  have first_neg :
      (planeY finish - planeY point) * (planeX start - planeX point) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr finish_above) (sub_neg.mpr start_left)
  have second_nonpos :
      (planeY point - planeY start) * (planeX finish - planeX point) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr start_below) (sub_nonpos.mpr finish_left.le)
  rw [show orientation start finish point =
      (planeY finish - planeY point) * (planeX start - planeX point) +
        (planeY point - planeY start) * (planeX finish - planeX point) by
    unfold orientation
    ring]
  linarith

theorem orientation_pos_of_endpoints_right {start finish point : Plane}
    (start_right : planeX point < planeX start)
    (finish_right : planeX point < planeX finish)
    (start_below : planeY start ≤ planeY point)
    (finish_above : planeY point < planeY finish) :
    0 < orientation start finish point := by
  have first_pos :
      0 < (planeY finish - planeY point) * (planeX start - planeX point) :=
    mul_pos (sub_pos.mpr finish_above) (sub_pos.mpr start_right)
  have second_nonneg :
      0 ≤ (planeY point - planeY start) * (planeX finish - planeX point) :=
    mul_nonneg (sub_nonneg.mpr start_below) (sub_nonneg.mpr finish_right.le)
  rw [show orientation start finish point =
      (planeY finish - planeY point) * (planeX start - planeX point) +
        (planeY point - planeY start) * (planeX finish - planeX point) by
    unfold orientation
    ring]
  linarith

theorem not_halfOpenSegmentCrosses_of_endpoints_left {start finish point : Plane}
    (start_left : planeX start < planeX point)
    (finish_left : planeX finish < planeX point) :
    ¬halfOpenSegmentCrosses start finish point := by
  rintro (crosses_up | crosses_down)
  · have orientation_neg := orientation_neg_of_endpoints_left start_left finish_left
      crosses_up.1 crosses_up.2.1
    linarith
  · have swapped_orientation_neg := orientation_neg_of_endpoints_left finish_left start_left
      crosses_down.1 crosses_down.2.1
    rw [orientation_swap] at swapped_orientation_neg
    linarith

theorem halfOpenSegmentCrosses_iff_height_xor_of_endpoints_right
    {start finish point : Plane}
    (start_right : planeX point < planeX start)
    (finish_right : planeX point < planeX finish) :
    halfOpenSegmentCrosses start finish point ↔
      Xor (planeY start ≤ planeY point) (planeY finish ≤ planeY point) := by
  constructor
  · rintro (crosses_up | crosses_down)
    · exact Or.inl ⟨crosses_up.1, not_le.mpr crosses_up.2.1⟩
    · exact Or.inr ⟨crosses_down.1, not_le.mpr crosses_down.2.1⟩
  · rintro (height_up | height_down)
    · exact Or.inl ⟨height_up.1, lt_of_not_ge height_up.2,
        orientation_pos_of_endpoints_right start_right finish_right
          height_up.1 (lt_of_not_ge height_up.2)⟩
    · have swapped_orientation_pos := orientation_pos_of_endpoints_right finish_right start_right
        height_down.1 (lt_of_not_ge height_down.2)
      rw [orientation_swap] at swapped_orientation_pos
      exact Or.inr ⟨height_down.1, lt_of_not_ge height_down.2, by linarith⟩

theorem not_halfOpenSegmentCrosses_of_point_above {start finish point : Plane}
    (start_below : planeY start < planeY point)
    (finish_below : planeY finish < planeY point) :
    ¬halfOpenSegmentCrosses start finish point := by
  rintro (crosses_up | crosses_down)
  · exact (not_lt_of_ge finish_below.le crosses_up.2.1).elim
  · exact (not_lt_of_ge start_below.le crosses_down.2.1).elim

theorem not_halfOpenSegmentCrosses_of_point_below {start finish point : Plane}
    (point_below_start : planeY point < planeY start)
    (point_below_finish : planeY point < planeY finish) :
    ¬halfOpenSegmentCrosses start finish point := by
  rintro (crosses_up | crosses_down)
  · exact (not_le_of_gt point_below_start crosses_up.1).elim
  · exact (not_le_of_gt point_below_finish crosses_down.1).elim

theorem not_polygonParity_of_bound_le_planeX {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_right : polygonCoordinateBound polygon ≤ planeX point) :
    ¬polygonParity polygon point := by
  rw [polygonParity_iff_crossingBitSum_eq_one]
  have no_crossing : ∀ edge, ¬edgeCrossesHalfOpen polygon point edge := by
    intro edge
    exact not_halfOpenSegmentCrosses_of_endpoints_left
      ((polygon_vertex_planeX_mem_Ioo polygon edge).2.trans_le point_right)
      ((polygon_vertex_planeX_mem_Ioo polygon (finRotate vertexCount edge)).2.trans_le point_right)
  simp [parityBit, no_crossing]

theorem not_polygonParity_of_planeX_le_neg_bound {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_left : planeX point ≤ -polygonCoordinateBound polygon) :
    ¬polygonParity polygon point := by
  rw [polygonParity_iff_crossingBitSum_eq_one]
  have crossing_iff : ∀ edge, edgeCrossesHalfOpen polygon point edge ↔
      Xor (planeY (polygon edge) ≤ planeY point)
        (planeY (polygon (finRotate vertexCount edge)) ≤ planeY point) := by
    intro edge
    exact halfOpenSegmentCrosses_iff_height_xor_of_endpoints_right
      (point_left.trans_lt (polygon_vertex_planeX_mem_Ioo polygon edge).1)
      (point_left.trans_lt
        (polygon_vertex_planeX_mem_Ioo polygon (finRotate vertexCount edge)).1)
  simp_rw [crossing_iff]
  rw [cyclicTransitionSum_eq_zero]
  norm_num

theorem not_polygonParity_of_bound_le_planeY {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_above : polygonCoordinateBound polygon ≤ planeY point) :
    ¬polygonParity polygon point := by
  rw [polygonParity_iff_crossingBitSum_eq_one]
  have no_crossing : ∀ edge, ¬edgeCrossesHalfOpen polygon point edge := by
    intro edge
    exact not_halfOpenSegmentCrosses_of_point_above
      ((polygon_vertex_planeY_mem_Ioo polygon edge).2.trans_le point_above)
      ((polygon_vertex_planeY_mem_Ioo polygon (finRotate vertexCount edge)).2.trans_le point_above)
  simp [parityBit, no_crossing]

theorem not_polygonParity_of_planeY_le_neg_bound {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_below : planeY point ≤ -polygonCoordinateBound polygon) :
    ¬polygonParity polygon point := by
  rw [polygonParity_iff_crossingBitSum_eq_one]
  have no_crossing : ∀ edge, ¬edgeCrossesHalfOpen polygon point edge := by
    intro edge
    exact not_halfOpenSegmentCrosses_of_point_below
      (point_below.trans_lt (polygon_vertex_planeY_mem_Ioo polygon edge).1)
      (point_below.trans_lt
        (polygon_vertex_planeY_mem_Ioo polygon (finRotate vertexCount edge)).1)
  simp [parityBit, no_crossing]

theorem polygonInside_subset_coordinateBox {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    polygonInside polygon ⊆ polygonCoordinateBox polygon := by
  rintro point ⟨_, point_parity⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra point_not_left
    exact not_polygonParity_of_planeX_le_neg_bound polygon (le_of_not_gt point_not_left)
      point_parity
  · by_contra point_not_right
    exact not_polygonParity_of_bound_le_planeX polygon (le_of_not_gt point_not_right)
      point_parity
  · by_contra point_not_below
    exact not_polygonParity_of_planeY_le_neg_bound polygon (le_of_not_gt point_not_below)
      point_parity
  · by_contra point_not_above
    exact not_polygonParity_of_bound_le_planeY polygon (le_of_not_gt point_not_above)
      point_parity

theorem polygonCoordinateBox_isBounded {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    Bornology.IsBounded (polygonCoordinateBox polygon) := by
  let intervals : Fin 2 → Set ℝ := fun _ ↦
    Set.Ioo (-polygonCoordinateBound polygon) (polygonCoordinateBound polygon)
  have intervals_bounded : Bornology.IsBounded (Set.univ.pi intervals) :=
    Bornology.IsBounded.pi fun _ ↦ Metric.isBounded_Ioo _ _
  have preimage_bounded :=
    (EuclideanSpace.equiv (Fin 2) ℝ).antilipschitz.isBounded_preimage intervals_bounded
  apply preimage_bounded.subset
  intro point point_mem
  change (EuclideanSpace.equiv (Fin 2) ℝ point) ∈ Set.univ.pi intervals
  rw [Set.mem_pi]
  intro coordinate _
  fin_cases coordinate
  · exact ⟨point_mem.1, point_mem.2.1⟩
  · exact ⟨point_mem.2.2.1, point_mem.2.2.2⟩

theorem polygonInside_isBounded {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : Bornology.IsBounded (polygonInside polygon) :=
  (polygonCoordinateBox_isBounded polygon).subset (polygonInside_subset_coordinateBox polygon)

theorem normalizedPolygonInside_isBounded {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    Bornology.IsBounded (normalizedPolygonInside polygon) := by
  exact (planeShear _).antilipschitz.isBounded_preimage (polygonInside_isBounded _)

noncomputable def SimplePolygonData.normalizedPolygonJordanData
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon)
    (inside_isSimplyConnected : IsSimplyConnected (normalizedPolygonInside polygon)) :
    PolygonJordanData polygon := by
  have regions_connected := simple.normalizedRegions_isConnected
  exact {
    inside := normalizedPolygonInside polygon
    outside := normalizedPolygonOutside polygon
    inside_isOpen := normalizedPolygonInside_isOpen polygon
    outside_isOpen := normalizedPolygonOutside_isOpen polygon
    inside_isConnected := regions_connected.1
    outside_isConnected := regions_connected.2
    inside_isBounded := normalizedPolygonInside_isBounded polygon
    complement_eq := normalizedPolygon_complement_eq polygon
    inside_outside_disjoint := normalizedPolygonInside_disjoint_outside polygon
    frontier_inside := simple.frontier_normalizedInside_eq_boundary
    frontier_outside := simple.frontier_normalizedOutside_eq_boundary
    inside_isSimplyConnected := inside_isSimplyConnected }

noncomputable def polygonUpperPoint {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : Plane :=
  EuclideanSpace.single (1 : Fin 2) (polygonCoordinateBound polygon)

@[simp] theorem polygonUpperPoint_planeY {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    planeY (polygonUpperPoint polygon) = polygonCoordinateBound polygon := by
  simp [polygonUpperPoint, planeY]

theorem polygonUpperPoint_not_mem_boundary {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    polygonUpperPoint polygon ∉ polygon.boundary ℝ := by
  intro point_mem
  have box_mem := polygonBoundary_subset_coordinateBox polygon point_mem
  have upper_bound := box_mem.2.2.2
  rw [polygonUpperPoint_planeY] at upper_bound
  exact (lt_irrefl _ upper_bound).elim

theorem polygonUpperPoint_not_polygonParity {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    ¬polygonParity polygon (polygonUpperPoint polygon) :=
  not_polygonParity_of_bound_le_planeY polygon (polygonUpperPoint_planeY polygon).le

theorem polygonUpperPoint_mem_polygonOutside {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) :
    polygonUpperPoint polygon ∈ polygonOutside polygon :=
  ⟨polygonUpperPoint_not_mem_boundary polygon, polygonUpperPoint_not_polygonParity polygon⟩

theorem polygonOutside_nonempty {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) : (polygonOutside polygon).Nonempty :=
  ⟨polygonUpperPoint polygon, polygonUpperPoint_mem_polygonOutside polygon⟩

def planarTrianglePolygonJordanData (triangle : PlanarTriangle) :
    PolygonJordanData (Affine.Triangle.toPolygon triangle) := by
  let data := planarTriangleFrontierData triangle
  refine {
    inside := polygonInside (Affine.Triangle.toPolygon triangle)
    outside := polygonOutside (Affine.Triangle.toPolygon triangle)
    inside_isOpen := polygonInside_isOpen _
    outside_isOpen := polygonOutside_isOpen _
    inside_isConnected := ?_
    outside_isConnected := ?_
    inside_isBounded := ?_
    complement_eq := (polygonInside_union_polygonOutside _).symm
    inside_outside_disjoint := polygonInside_disjoint_polygonOutside _
    frontier_inside := ?_
    frontier_outside := ?_
    inside_isSimplyConnected := ?_ }
  · rw [planarTriangle_polygonInside_eq_interior]
    exact data.inside_isConnected
  · rw [planarTriangle_polygonOutside_eq_compl_closedInterior]
    exact data.outside_isConnected
  · rw [planarTriangle_polygonInside_eq_interior]
    exact data.inside_isBounded
  · rw [planarTriangle_polygonInside_eq_interior,
      planarTriangle_polygonBoundary_eq_frontier]
    exact data.frontier_inside
  · rw [planarTriangle_polygonOutside_eq_compl_closedInterior,
      planarTriangle_polygonBoundary_eq_frontier]
    exact data.frontier_outside
  · rw [planarTriangle_polygonInside_eq_interior]
    exact data.inside_isSimplyConnected

theorem SimplePolygonData.not_wbtw_zero_one_two
    {polygon : Polygon Plane 3} (simple : SimplePolygonData polygon) :
    ¬Wbtw ℝ (polygon 0) (polygon 1) (polygon 2) := by
  intro between
  have rotate_zero : finRotate 3 (0 : Fin 3) = 1 := by
    exact finRotate_of_lt (n := 2) (k := 0) (by omega)
  have rotate_two : finRotate 3 (2 : Fin 3) = 0 := by
    exact finRotate_last' (n := 2)
  have point_mem : polygon 1 ∈ polygon.edgeSet ℝ 0 ∩ polygon.edgeSet ℝ 2 := by
    constructor
    · exact right_mem_affineSegment ℝ _ _
    · rw [Polygon.edgeSet, affineSegment_comm]
      exact between
  have intersection := simple.edge_intersection (0 : Fin 3) (2 : Fin 3)
  simp only [rotate_zero, ↓reduceIte, rotate_two] at intersection
  rw [intersection] at point_mem
  have vertices_eq : polygon (1 : Fin 3) = polygon (0 : Fin 3) := point_mem
  exact (by omega : (1 : Fin 3) ≠ 0) (simple.vertices_injective vertices_eq)

theorem SimplePolygonData.not_wbtw_one_two_zero
    {polygon : Polygon Plane 3} (simple : SimplePolygonData polygon) :
    ¬Wbtw ℝ (polygon 1) (polygon 2) (polygon 0) := by
  intro between
  have rotate_zero : finRotate 3 (0 : Fin 3) = 1 := by
    exact finRotate_of_lt (n := 2) (k := 0) (by omega)
  have rotate_one : finRotate 3 (1 : Fin 3) = 2 := by
    exact finRotate_of_lt (n := 2) (k := 1) (by omega)
  have point_mem : polygon 2 ∈ polygon.edgeSet ℝ 1 ∩ polygon.edgeSet ℝ 0 := by
    constructor
    · exact right_mem_affineSegment ℝ _ _
    · rw [Polygon.edgeSet, affineSegment_comm]
      exact between
  have intersection := simple.edge_intersection (1 : Fin 3) (0 : Fin 3)
  simp only [rotate_one, ↓reduceIte, rotate_zero] at intersection
  rw [intersection] at point_mem
  have vertices_eq : polygon (2 : Fin 3) = polygon (1 : Fin 3) := point_mem
  exact (by omega : (2 : Fin 3) ≠ 1) (simple.vertices_injective vertices_eq)

theorem SimplePolygonData.not_wbtw_two_zero_one
    {polygon : Polygon Plane 3} (simple : SimplePolygonData polygon) :
    ¬Wbtw ℝ (polygon 2) (polygon 0) (polygon 1) := by
  intro between
  have rotate_one : finRotate 3 (1 : Fin 3) = 2 := by
    exact finRotate_of_lt (n := 2) (k := 1) (by omega)
  have rotate_two : finRotate 3 (2 : Fin 3) = 0 := by
    exact finRotate_last' (n := 2)
  have point_mem : polygon 0 ∈ polygon.edgeSet ℝ 2 ∩ polygon.edgeSet ℝ 1 := by
    constructor
    · exact right_mem_affineSegment ℝ _ _
    · rw [Polygon.edgeSet, affineSegment_comm]
      exact between
  have intersection := simple.edge_intersection (2 : Fin 3) (1 : Fin 3)
  simp only [rotate_two, ↓reduceIte, rotate_one] at intersection
  rw [intersection] at point_mem
  have vertices_eq : polygon (0 : Fin 3) = polygon (2 : Fin 3) := point_mem
  exact (by omega : (0 : Fin 3) ≠ 2) (simple.vertices_injective vertices_eq)

theorem SimplePolygonData.affineIndependent_three
    {polygon : Polygon Plane 3} (simple : SimplePolygonData polygon) :
    AffineIndependent ℝ polygon := by
  have independent :
      AffineIndependent ℝ ![polygon 0, polygon 1, polygon 2] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro collinear
    rcases collinear.wbtw_or_wbtw_or_wbtw with between | between | between
    · exact simple.not_wbtw_zero_one_two between
    · exact simple.not_wbtw_one_two_zero between
    · exact simple.not_wbtw_two_zero_one between
  have vertices_eq : polygon.vertices =
      ![polygon.vertices 0, polygon.vertices 1, polygon.vertices 2] := List.ofFn_inj.mp rfl
  simpa [← vertices_eq] using independent

theorem SimplePolygonData.hasNondegenerateVertices_three
    {polygon : Polygon Plane 3} (simple : SimplePolygonData polygon) :
    polygon.HasNondegenerateVertices ℝ := by
  have independent := simple.affineIndependent_three
  have vertices_eq : polygon.vertices =
      ![polygon.vertices 0, polygon.vertices 1, polygon.vertices 2] := List.ofFn_inj.mp rfl
  have independent' :
      AffineIndependent ℝ ![polygon.vertices 0, polygon.vertices 1, polygon.vertices 2] := by
    simpa [← vertices_eq] using independent
  intro index
  fin_cases index
  · simpa using independent'
  · simpa using independent'.comm_left.comm_right
  · simpa using independent'.comm_right.comm_left

theorem simplePolygonData_three_of_hasNondegenerateVertices
    {polygon : Polygon Plane 3} (nondegenerate : polygon.HasNondegenerateVertices ℝ) :
    SimplePolygonData polygon := by
  let triangle := polygon.toTriangle ℝ nondegenerate
  have triangle_polygon : triangle.toPolygon = polygon :=
    Polygon.toTriangle_toPolygon polygon nondegenerate
  rw [← triangle_polygon]
  exact planarTriangleSimplePolygonData triangle

theorem SimplePolygonData.polygonInside_isSimplyConnected_three
    {polygon : Polygon Plane 3} (simple : SimplePolygonData polygon) :
    IsSimplyConnected (polygonInside polygon) := by
  let nondegenerate := simple.hasNondegenerateVertices_three
  let triangle := polygon.toTriangle ℝ nondegenerate
  have triangle_polygon : triangle.toPolygon = polygon := by
    exact Polygon.toTriangle_toPolygon polygon nondegenerate
  rw [← triangle_polygon]
  exact (planarTrianglePolygonJordanData triangle).inside_isSimplyConnected

theorem SimplePolygonData.normalizedPolygonInside_isSimplyConnected_three
    {polygon : Polygon Plane 3} (simple : SimplePolygonData polygon) :
    IsSimplyConnected (normalizedPolygonInside polygon) := by
  let slope := polygonShearSlope polygon
  let sheared := shearPolygon slope polygon
  have sheared_simple : SimplePolygonData sheared := simple.shear slope
  have sheared_simplyConnected : IsSimplyConnected (polygonInside sheared) :=
    sheared_simple.polygonInside_isSimplyConnected_three
  change IsSimplyConnected ((planeShear slope).toHomeomorph ⁻¹' polygonInside sheared)
  exact (planeShear slope).toHomeomorph.isSimplyConnected_preimage.mpr sheared_simplyConnected

def dropLastPolygon {P : Type*} {n : ℕ} (polygon : Polygon P (n + 2)) :
    Polygon P (n + 1) :=
  ⟨fun index => polygon index.castSucc⟩

@[simp] theorem dropLast_apply {P : Type*} {n : ℕ} (polygon : Polygon P (n + 2))
    (index : Fin (n + 1)) :
    dropLastPolygon polygon index = polygon index.castSucc :=
  rfl

theorem castSucc_finRotate_eq_finRotate_castSucc_of_ne_last {n : ℕ}
    {index : Fin (n + 1)} (index_ne_last : index ≠ Fin.last n) :
    (finRotate (n + 1) index).castSucc = finRotate (n + 2) index.castSucc := by
  apply Fin.ext
  change ((finRotate (n + 1) index : Fin (n + 1)) : ℕ) =
    ((finRotate (n + 2) index.castSucc : Fin (n + 2)) : ℕ)
  rw [coe_finRotate_of_ne_last index_ne_last,
    coe_finRotate_of_ne_last index.castSucc_ne_last]
  rfl

theorem dropLast_edgeSet_of_ne_last {n : ℕ} (polygon : Polygon Plane (n + 2))
    {edge : Fin (n + 1)} (edge_ne_last : edge ≠ Fin.last n) :
    (dropLastPolygon polygon).edgeSet ℝ edge = polygon.edgeSet ℝ edge.castSucc := by
  rw [Polygon.edgeSet, Polygon.edgeSet, dropLast_apply, dropLast_apply,
    castSucc_finRotate_eq_finRotate_castSucc_of_ne_last edge_ne_last]

theorem dropLast_edgeSet_last {n : ℕ} (polygon : Polygon Plane (n + 2)) :
    (dropLastPolygon polygon).edgeSet ℝ (Fin.last n) =
      affineSegment ℝ (polygon (Fin.last n).castSucc) (polygon 0) := by
  rw [Polygon.edgeSet, dropLast_apply, finRotate_last, dropLast_apply]
  rfl

structure DropLastDiagonalData {n : ℕ} (polygon : Polygon Plane (n + 2)) : Prop where
  edge_intersection : ∀ edge : Fin (n + 1), edge ≠ Fin.last n →
    polygon.edgeSet ℝ edge.castSucc ∩
        affineSegment ℝ (polygon (Fin.last n).castSucc) (polygon 0) =
      if finRotate (n + 1) edge = Fin.last n then
        {polygon (Fin.last n).castSucc}
      else if finRotate (n + 1) (Fin.last n) = edge then
        {polygon edge.castSucc}
      else ∅

theorem SimplePolygonData.dropLastDiagonalData_of_openSegment_disjoint_boundary
    {n : ℕ} {polygon : Polygon Plane (n + 2)}
    (simple : SimplePolygonData polygon)
    (two_le : 2 ≤ n)
    (diagonal_disjoint :
      Disjoint
        (openSegment ℝ (polygon (Fin.last n).castSucc) (polygon 0))
        (polygon.boundary ℝ)) :
    DropLastDiagonalData polygon := by
  let penultimate : Fin (n + 2) := (Fin.last n).castSucc
  have zero_lt_n : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 2) two_le
  have rotate_zero : finRotate (n + 1) (0 : Fin (n + 1)) =
      (⟨1, Nat.succ_lt_succ zero_lt_n⟩ : Fin (n + 1)) :=
    finRotate_of_lt zero_lt_n
  have rotate_zero_ne_last :
      finRotate (n + 1) (0 : Fin (n + 1)) ≠ Fin.last n := by
    rw [rotate_zero]
    intro indices_eq
    have values_eq := congrArg Fin.val indices_eq
    simp only [Fin.val_last] at values_eq
    omega
  refine ⟨?_⟩
  intro edge edge_ne_last
  have rotate_cast_iff :
      finRotate (n + 2) edge.castSucc = (Fin.last n).castSucc ↔
        finRotate (n + 1) edge = Fin.last n := by
    rw [← castSucc_finRotate_eq_finRotate_castSucc_of_ne_last edge_ne_last]
    exact Fin.castSucc_inj
  have penultimate_mem_edge_iff :
      polygon penultimate ∈ polygon.edgeSet ℝ edge.castSucc ↔
        finRotate (n + 1) edge = Fin.last n := by
    rw [simple.vertex_mem_edgeSet_iff]
    constructor
    · rintro (penultimate_eq_edge | rotate_edge_eq_penultimate)
      · have edge_eq_last : edge = Fin.last n := by
          apply Fin.castSucc_injective (n + 1)
          exact penultimate_eq_edge.symm
        exact (edge_ne_last edge_eq_last).elim
      · exact rotate_cast_iff.mp rotate_edge_eq_penultimate
    · intro rotate_edge_eq_last
      exact Or.inr (rotate_cast_iff.mpr rotate_edge_eq_last)
  have zero_mem_edge_iff :
      polygon 0 ∈ polygon.edgeSet ℝ edge.castSucc ↔ edge = 0 := by
    rw [simple.vertex_mem_edgeSet_iff]
    constructor
    · rintro (zero_eq_edge | rotate_edge_eq_zero)
      · apply Fin.castSucc_injective (n + 1)
        simpa only [Fin.castSucc_zero] using zero_eq_edge.symm
      · have rotate_reduced_eq_zero :
            finRotate (n + 1) edge = (0 : Fin (n + 1)) := by
          apply Fin.castSucc_injective (n + 1)
          rw [castSucc_finRotate_eq_finRotate_castSucc_of_ne_last edge_ne_last]
          simpa only [Fin.castSucc_zero] using rotate_edge_eq_zero
        have edge_eq_last : edge = Fin.last n := by
          apply (finRotate (n + 1)).injective
          rw [rotate_reduced_eq_zero, finRotate_last]
        exact (edge_ne_last edge_eq_last).elim
    · rintro rfl
      exact Or.inl rfl
  have intersection_subset_endpoints :
      polygon.edgeSet ℝ edge.castSucc ∩
          affineSegment ℝ (polygon penultimate) (polygon 0) ⊆
        {polygon penultimate, polygon 0} := by
    rintro point ⟨point_mem_edge, point_mem_diagonal⟩
    by_cases point_eq_penultimate : point = polygon penultimate
    · exact Set.mem_insert_iff.mpr (Or.inl point_eq_penultimate)
    by_cases point_eq_zero : point = polygon 0
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr point_eq_zero))
    exfalso
    have point_mem_openDiagonal :
        point ∈ openSegment ℝ (polygon penultimate) (polygon 0) := by
      apply mem_openSegment_of_ne_left_right
        (Ne.symm point_eq_penultimate) (Ne.symm point_eq_zero)
      rwa [affineSegment_eq_segment] at point_mem_diagonal
    apply Set.disjoint_left.mp diagonal_disjoint point_mem_openDiagonal
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem edge.castSucc point_mem_edge
  by_cases incoming : finRotate (n + 1) edge = Fin.last n
  · rw [if_pos incoming]
    apply Set.Subset.antisymm
    · intro point point_mem
      rcases Set.mem_insert_iff.mp (intersection_subset_endpoints point_mem) with
        point_eq_penultimate | point_eq_zero
      · exact Set.mem_singleton_iff.mpr point_eq_penultimate
      · have point_eq_zero' := Set.mem_singleton_iff.mp point_eq_zero
        have edge_eq_zero : edge = 0 :=
          zero_mem_edge_iff.mp (point_eq_zero' ▸ point_mem.1)
        subst edge
        exact (rotate_zero_ne_last incoming).elim
    · rintro point point_eq
      have point_eq_penultimate := Set.mem_singleton_iff.mp point_eq
      subst point
      refine ⟨penultimate_mem_edge_iff.mpr incoming, ?_⟩
      rw [affineSegment_eq_segment]
      exact left_mem_segment ℝ _ _
  · rw [if_neg incoming]
    by_cases outgoing : finRotate (n + 1) (Fin.last n) = edge
    · rw [if_pos outgoing]
      have edge_eq_zero : edge = 0 := by simpa only [finRotate_last] using outgoing.symm
      apply Set.Subset.antisymm
      · intro point point_mem
        rcases Set.mem_insert_iff.mp (intersection_subset_endpoints point_mem) with
          point_eq_penultimate | point_eq_zero
        · have penultimate_mem := point_eq_penultimate ▸ point_mem.1
          exact (incoming (penultimate_mem_edge_iff.mp penultimate_mem)).elim
        · have point_eq_zero' := Set.mem_singleton_iff.mp point_eq_zero
          exact Set.mem_singleton_iff.mpr (by
            simpa only [edge_eq_zero, Fin.castSucc_zero] using point_eq_zero')
      · intro point point_mem
        have point_eq_zero : point = polygon 0 := by
          rw [Set.mem_singleton_iff] at point_mem
          simpa only [edge_eq_zero, Fin.castSucc_zero] using point_mem
        rw [point_eq_zero]
        refine ⟨zero_mem_edge_iff.mpr edge_eq_zero, ?_⟩
        rw [affineSegment_eq_segment]
        exact right_mem_segment ℝ _ _
    · rw [if_neg outgoing]
      apply Set.Subset.antisymm
      · intro point point_mem
        rcases Set.mem_insert_iff.mp (intersection_subset_endpoints point_mem) with
          point_eq_penultimate | point_eq_zero
        · have penultimate_mem := point_eq_penultimate ▸ point_mem.1
          exact (incoming (penultimate_mem_edge_iff.mp penultimate_mem)).elim
        · have point_eq_zero' := Set.mem_singleton_iff.mp point_eq_zero
          have edge_eq_zero : edge = 0 :=
            zero_mem_edge_iff.mp (point_eq_zero' ▸ point_mem.1)
          apply outgoing
          rw [finRotate_last, edge_eq_zero]
      · exact Set.empty_subset _

theorem finRotate_castSucc_eq_castSucc_iff_of_ne_last {n : ℕ}
    {first second : Fin (n + 1)} (first_ne_last : first ≠ Fin.last n) :
    finRotate (n + 2) first.castSucc = second.castSucc ↔
      finRotate (n + 1) first = second := by
  rw [← castSucc_finRotate_eq_finRotate_castSucc_of_ne_last first_ne_last]
  exact Fin.castSucc_inj

theorem SimplePolygonData.dropLast {n : ℕ} {polygon : Polygon Plane (n + 2)}
    (simple : SimplePolygonData polygon) (two_le : 2 ≤ n)
    (diagonal : DropLastDiagonalData polygon) :
    SimplePolygonData (dropLastPolygon polygon) := by
  have vertices_injective : Function.Injective (dropLastPolygon polygon) := by
    intro first second vertices_eq
    apply Fin.castSucc_injective (n + 1)
    exact simple.vertices_injective vertices_eq
  refine {
    three_le := by omega
    vertices_injective := vertices_injective
    edges_nondegenerate := ?_
    edge_intersection := ?_ }
  · intro edge vertices_eq
    have indices_eq := vertices_injective vertices_eq
    by_cases edge_last : edge = Fin.last n
    · subst edge
      have values_eq := congrArg Fin.val indices_eq
      simp only [finRotate_last, Fin.val_last, Fin.val_zero] at values_eq
      omega
    · exact (lt_finRotate_iff_ne_last edge).mpr edge_last |>.ne indices_eq
  · intro first second
    by_cases first_last : first = Fin.last n
    · subst first
      by_cases second_last : second = Fin.last n
      · subst second
        simp
      · rw [dropLast_edgeSet_last, dropLast_edgeSet_of_ne_last polygon second_last,
          Set.inter_comm, diagonal.edge_intersection second second_last]
        rw [if_neg (Ne.symm second_last), finRotate_last]
        have rotate_zero_eq :
            finRotate (n + 1) (0 : Fin (n + 1)) =
              (⟨1, by omega⟩ : Fin (n + 1)) := by
          exact finRotate_of_lt (show 0 < n by omega)
        have rotate_zero_ne_last :
            finRotate (n + 1) (0 : Fin (n + 1)) ≠ Fin.last n := by
          rw [rotate_zero_eq]
          intro indices_eq
          have values_eq := congrArg Fin.val indices_eq
          simp only [Fin.val_last] at values_eq
          omega
        by_cases second_zero : second = 0
        · subst second
          rw [if_neg rotate_zero_ne_last, if_pos rfl, if_pos rfl]
          rfl
        · rw [if_neg (Ne.symm second_zero), if_neg (Ne.symm second_zero)]
          rfl
    · by_cases second_last : second = Fin.last n
      · subst second
        rw [dropLast_edgeSet_of_ne_last polygon first_last, dropLast_edgeSet_last,
          diagonal.edge_intersection first first_last]
        simp [first_last]
      · rw [dropLast_edgeSet_of_ne_last polygon first_last,
          dropLast_edgeSet_of_ne_last polygon second_last,
          simple.edge_intersection]
        simp only [dropLast_apply]
        simp only [Fin.castSucc_inj,
          finRotate_castSucc_eq_castSucc_iff_of_ne_last first_last,
          finRotate_castSucc_eq_castSucc_iff_of_ne_last second_last]

def removedLastTriangle {n : ℕ} (polygon : Polygon Plane (n + 2)) :
    Polygon Plane 3 :=
  ⟨![polygon (Fin.last n).castSucc, polygon (Fin.last (n + 1)), polygon 0]⟩

@[simp] theorem removedLastTriangle_zero {n : ℕ} (polygon : Polygon Plane (n + 2)) :
    removedLastTriangle polygon 0 = polygon (Fin.last n).castSucc := by
  rfl

@[simp] theorem removedLastTriangle_one {n : ℕ} (polygon : Polygon Plane (n + 2)) :
    removedLastTriangle polygon 1 = polygon (Fin.last (n + 1)) := by
  rfl

@[simp] theorem removedLastTriangle_two {n : ℕ} (polygon : Polygon Plane (n + 2)) :
    removedLastTriangle polygon 2 = polygon 0 := by
  rfl

@[simp] theorem finRotate_penultimate {n : ℕ} :
    finRotate (n + 2) (Fin.last n).castSucc = Fin.last (n + 1) := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last (Fin.last n))]
  rfl

@[simp] theorem dropLast_edgeCrossesHalfOpen_of_ne_last {n : ℕ}
    (polygon : Polygon Plane (n + 2)) (point : Plane) {edge : Fin (n + 1)}
    (edge_ne_last : edge ≠ Fin.last n) :
    edgeCrossesHalfOpen (dropLastPolygon polygon) point edge ↔
      edgeCrossesHalfOpen polygon point edge.castSucc := by
  rw [edgeCrossesHalfOpen, edgeCrossesHalfOpen, dropLast_apply, dropLast_apply,
    castSucc_finRotate_eq_finRotate_castSucc_of_ne_last edge_ne_last]

@[simp] theorem dropLast_edgeCrossesHalfOpen_last {n : ℕ}
    (polygon : Polygon Plane (n + 2)) (point : Plane) :
    edgeCrossesHalfOpen (dropLastPolygon polygon) point (Fin.last n) ↔
      halfOpenSegmentCrosses (polygon (Fin.last n).castSucc) (polygon 0) point := by
  rw [edgeCrossesHalfOpen, dropLast_apply, finRotate_last, dropLast_apply]
  rfl

@[simp] theorem removedLastTriangle_edgeCrossesHalfOpen_zero {n : ℕ}
    (polygon : Polygon Plane (n + 2)) (point : Plane) :
    edgeCrossesHalfOpen (removedLastTriangle polygon) point 0 ↔
      edgeCrossesHalfOpen polygon point (Fin.last n).castSucc := by
  change halfOpenSegmentCrosses (polygon (Fin.last n).castSucc)
      (polygon (Fin.last (n + 1))) point ↔ _
  rw [edgeCrossesHalfOpen, finRotate_penultimate]

@[simp] theorem removedLastTriangle_edgeCrossesHalfOpen_one {n : ℕ}
    (polygon : Polygon Plane (n + 2)) (point : Plane) :
    edgeCrossesHalfOpen (removedLastTriangle polygon) point 1 ↔
      edgeCrossesHalfOpen polygon point (Fin.last (n + 1)) := by
  change halfOpenSegmentCrosses (polygon (Fin.last (n + 1))) (polygon 0) point ↔ _
  rw [edgeCrossesHalfOpen, finRotate_last]

@[simp] theorem removedLastTriangle_edgeCrossesHalfOpen_two {n : ℕ}
    (polygon : Polygon Plane (n + 2)) (point : Plane) :
    edgeCrossesHalfOpen (removedLastTriangle polygon) point 2 ↔
      halfOpenSegmentCrosses (polygon (Fin.last n).castSucc) (polygon 0) point := by
  change halfOpenSegmentCrosses (polygon 0) (polygon (Fin.last n).castSucc) point ↔ _
  exact halfOpenSegmentCrosses_comm _ _ _

@[simp] theorem removedLastTriangle_edgeSet_zero {n : ℕ}
    (polygon : Polygon Plane (n + 2)) :
    (removedLastTriangle polygon).edgeSet ℝ 0 =
      polygon.edgeSet ℝ (Fin.last n).castSucc := by
  change affineSegment ℝ (polygon (Fin.last n).castSucc)
      (polygon (Fin.last (n + 1))) = _
  rw [Polygon.edgeSet, finRotate_penultimate]

@[simp] theorem removedLastTriangle_edgeSet_one {n : ℕ}
    (polygon : Polygon Plane (n + 2)) :
    (removedLastTriangle polygon).edgeSet ℝ 1 =
      polygon.edgeSet ℝ (Fin.last (n + 1)) := by
  change affineSegment ℝ (polygon (Fin.last (n + 1))) (polygon 0) = _
  rw [Polygon.edgeSet, finRotate_last]

@[simp] theorem removedLastTriangle_edgeSet_two {n : ℕ}
    (polygon : Polygon Plane (n + 2)) :
    (removedLastTriangle polygon).edgeSet ℝ 2 =
      (dropLastPolygon polygon).edgeSet ℝ (Fin.last n) := by
  rw [dropLast_edgeSet_last]
  change affineSegment ℝ (polygon 0) (polygon (Fin.last n).castSucc) = _
  exact affineSegment_comm ℝ _ _

theorem polygonBoundary_union_dropLast_eq_dropLast_union_removedLastTriangle {n : ℕ}
    (polygon : Polygon Plane (n + 2)) :
    polygon.boundary ℝ ∪ (dropLastPolygon polygon).boundary ℝ =
      (dropLastPolygon polygon).boundary ℝ ∪
        (removedLastTriangle polygon).boundary ℝ := by
  ext point
  simp only [Polygon.boundary, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨edge, point_mem⟩ | point_mem_drop)
    · cases edge using Fin.lastCases with
      | last =>
          exact Or.inr ⟨1, by simpa using point_mem⟩
      | cast edge =>
          cases edge using Fin.lastCases with
          | last =>
              exact Or.inr ⟨0, by simpa using point_mem⟩
          | cast edge =>
              exact Or.inl ⟨edge.castSucc, by
                rw [dropLast_edgeSet_of_ne_last polygon edge.castSucc_ne_last]
                exact point_mem⟩
    · exact Or.inl point_mem_drop
  · rintro (point_mem_drop | ⟨edge, point_mem⟩)
    · exact Or.inr point_mem_drop
    · fin_cases edge
      · exact Or.inl ⟨(Fin.last n).castSucc, by simpa using point_mem⟩
      · exact Or.inl ⟨Fin.last (n + 1), by simpa using point_mem⟩
      · exact Or.inr ⟨Fin.last n, by simpa using point_mem⟩

@[simp] theorem parityBit_odd (cardinality : ℕ) :
    parityBit (Odd cardinality) = (cardinality : ZMod 2) := by
  by_cases cardinality_odd : Odd cardinality
  · rw [parityBit, if_pos cardinality_odd,
      ZMod.natCast_eq_one_iff_odd.mpr cardinality_odd]
  · have cardinality_even : Even cardinality := Nat.not_odd_iff_even.mp cardinality_odd
    rw [parityBit, if_neg cardinality_odd,
      ZMod.natCast_eq_zero_iff_even.mpr cardinality_even]

@[simp] theorem parityBit_polygonParity {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (point : Plane) :
    parityBit (polygonParity polygon point) =
      ∑ edge, parityBit (edgeCrossesHalfOpen polygon point edge) := by
  classical
  rw [polygonParity, parityBit_odd]
  simp [halfOpenCrossingEdges, parityBit, Finset.sum_boole]

@[simp] theorem parityBit_eq_parityBit_iff (left right : Prop) :
    parityBit left = parityBit right ↔ (left ↔ right) := by
  classical
  by_cases left_true : left <;> by_cases right_true : right <;>
    simp [parityBit, left_true, right_true]

theorem crossingBitSum_dropLast_add_removedLastTriangle {n : ℕ}
    (polygon : Polygon Plane (n + 2)) (point : Plane) :
    (∑ edge, parityBit (edgeCrossesHalfOpen polygon point edge)) =
      (∑ edge, parityBit (edgeCrossesHalfOpen (dropLastPolygon polygon) point edge)) +
        ∑ edge, parityBit (edgeCrossesHalfOpen (removedLastTriangle polygon) point edge) := by
  classical
  let common : ZMod 2 :=
    ∑ edge : Fin n,
      parityBit (edgeCrossesHalfOpen polygon point edge.castSucc.castSucc)
  let penultimate : ZMod 2 :=
    parityBit (edgeCrossesHalfOpen polygon point (Fin.last n).castSucc)
  let final : ZMod 2 :=
    parityBit (edgeCrossesHalfOpen polygon point (Fin.last (n + 1)))
  let diagonal : ZMod 2 :=
    parityBit (halfOpenSegmentCrosses
      (polygon (Fin.last n).castSucc) (polygon 0) point)
  have original_sum :
      (∑ edge, parityBit (edgeCrossesHalfOpen polygon point edge)) =
        (common + penultimate) + final := by
    simp only [common, penultimate, final, Fin.sum_univ_castSucc]
  have reduced_common :
      (∑ edge : Fin n,
          parityBit
            (edgeCrossesHalfOpen (dropLastPolygon polygon) point edge.castSucc)) = common := by
    dsimp [common]
    apply Finset.sum_congr rfl
    intro edge _
    apply congrArg parityBit
    apply propext
    exact dropLast_edgeCrossesHalfOpen_of_ne_last polygon point edge.castSucc_ne_last
  have reduced_sum :
      (∑ edge,
          parityBit (edgeCrossesHalfOpen (dropLastPolygon polygon) point edge)) =
        common + diagonal := by
    rw [Fin.sum_univ_castSucc, reduced_common]
    simp only [diagonal, dropLast_edgeCrossesHalfOpen_last]
  have triangle_sum :
      (∑ edge,
          parityBit (edgeCrossesHalfOpen (removedLastTriangle polygon) point edge)) =
        penultimate + final + diagonal := by
    rw [Fin.sum_univ_three]
    simp only [penultimate, final, diagonal,
      removedLastTriangle_edgeCrossesHalfOpen_zero,
      removedLastTriangle_edgeCrossesHalfOpen_one,
      removedLastTriangle_edgeCrossesHalfOpen_two]
  rw [original_sum, reduced_sum, triangle_sum]
  ring_nf
  rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, mul_zero, add_zero]

theorem polygonParity_dropLast_xor_removedLastTriangle {n : ℕ}
    (polygon : Polygon Plane (n + 2)) (point : Plane) :
    polygonParity polygon point ↔
      Xor (polygonParity (dropLastPolygon polygon) point)
        (polygonParity (removedLastTriangle polygon) point) := by
  rw [← parityBit_eq_parityBit_iff, parityBit_polygonParity,
    parityBit_xor, parityBit_polygonParity, parityBit_polygonParity]
  exact crossingBitSum_dropLast_add_removedLastTriangle polygon point

open scoped symmDiff in
theorem polygonParitySet_dropLast_symmDiff_removedLastTriangle {n : ℕ}
    (polygon : Polygon Plane (n + 2)) :
    {point | polygonParity polygon point} =
      {point | polygonParity (dropLastPolygon polygon) point} ∆
        {point | polygonParity (removedLastTriangle polygon) point} := by
  ext point
  rw [Set.mem_symmDiff]
  simpa only [Set.mem_setOf_eq, Xor, and_comm] using
    polygonParity_dropLast_xor_removedLastTriangle polygon point

theorem mem_polygonInside_iff_xor_dropLast_removedLastTriangle {n : ℕ}
    (polygon : Polygon Plane (n + 2)) {point : Plane}
    (point_not_boundary : point ∉ polygon.boundary ℝ)
    (point_not_drop_boundary : point ∉ (dropLastPolygon polygon).boundary ℝ) :
    point ∈ polygonInside polygon ↔
      Xor (point ∈ polygonInside (dropLastPolygon polygon))
        (point ∈ polygonInside (removedLastTriangle polygon)) := by
  have point_not_triangle_boundary :
      point ∉ (removedLastTriangle polygon).boundary ℝ := by
    have point_not_left :
        point ∉ polygon.boundary ℝ ∪ (dropLastPolygon polygon).boundary ℝ := by
      simpa only [Set.mem_union, not_or] using ⟨point_not_boundary, point_not_drop_boundary⟩
    rw [polygonBoundary_union_dropLast_eq_dropLast_union_removedLastTriangle] at point_not_left
    exact fun point_mem_triangle => point_not_left (Or.inr point_mem_triangle)
  simp only [polygonInside, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
    point_not_boundary, point_not_drop_boundary, point_not_triangle_boundary,
    not_false_eq_true, true_and]
  exact polygonParity_dropLast_xor_removedLastTriangle polygon point

def rotatePolygon {P : Type*} {vertexCount : ℕ} (polygon : Polygon P vertexCount)
    (shift : Fin vertexCount) : Polygon P vertexCount :=
  ⟨fun index => polygon (finCycle shift index)⟩

@[simp] theorem rotatePolygon_apply {P : Type*} {vertexCount : ℕ}
    (polygon : Polygon P vertexCount) (shift index : Fin vertexCount) :
    rotatePolygon polygon shift index = polygon (finCycle shift index) :=
  rfl

theorem rotatePolygon_range {P : Type*} {vertexCount : ℕ}
    (polygon : Polygon P vertexCount) (shift : Fin vertexCount) :
    Set.range (rotatePolygon polygon shift) = Set.range polygon := by
  apply Set.Subset.antisymm
  · rintro point ⟨index, rfl⟩
    exact ⟨finCycle shift index, rfl⟩
  · rintro point ⟨index, rfl⟩
    obtain ⟨rotatedIndex, index_eq⟩ := (finCycle shift).surjective index
    exact ⟨rotatedIndex, by simp only [rotatePolygon_apply, index_eq]⟩

theorem finCycle_finRotate {vertexCount : ℕ} (shift index : Fin vertexCount) :
    finCycle shift (finRotate vertexCount index) =
      finRotate vertexCount (finCycle shift index) := by
  ext
  simp [finCycle_apply, finRotate_apply, add_comm, add_assoc]

theorem rotatePolygon_edgeSet {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (shift edge : Fin vertexCount) :
    (rotatePolygon polygon shift).edgeSet ℝ edge =
      polygon.edgeSet ℝ (finCycle shift edge) := by
  rw [Polygon.edgeSet, Polygon.edgeSet, rotatePolygon_apply, rotatePolygon_apply,
    finCycle_finRotate]

theorem rotatePolygon_boundary {vertexCount : ℕ} (polygon : Polygon Plane vertexCount)
    (shift : Fin vertexCount) :
    (rotatePolygon polygon shift).boundary ℝ = polygon.boundary ℝ := by
  rw [Polygon.boundary, Polygon.boundary]
  simp_rw [rotatePolygon_edgeSet]
  exact (finCycle shift).surjective.iUnion_comp (fun edge => polygon.edgeSet ℝ edge)

theorem rotatePolygon_edgeCrossesHalfOpen {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (shift : Fin vertexCount) (point : Plane)
    (edge : Fin vertexCount) :
    edgeCrossesHalfOpen (rotatePolygon polygon shift) point edge ↔
      edgeCrossesHalfOpen polygon point (finCycle shift edge) := by
  rw [edgeCrossesHalfOpen, edgeCrossesHalfOpen, rotatePolygon_apply, rotatePolygon_apply,
    finCycle_finRotate]

theorem rotatePolygon_polygonParity {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (shift : Fin vertexCount) (point : Plane) :
    polygonParity (rotatePolygon polygon shift) point ↔ polygonParity polygon point := by
  rw [polygonParity_iff_crossingBitSum_eq_one, polygonParity_iff_crossingBitSum_eq_one]
  have crossing_sum_eq :
      (∑ edge, parityBit (edgeCrossesHalfOpen (rotatePolygon polygon shift) point edge)) =
        ∑ edge, parityBit (edgeCrossesHalfOpen polygon point edge) := by
    simp_rw [rotatePolygon_edgeCrossesHalfOpen]
    exact Equiv.sum_comp (finCycle shift)
      (fun edge => parityBit (edgeCrossesHalfOpen polygon point edge))
  rw [crossing_sum_eq]

theorem rotatePolygon_polygonInside {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (shift : Fin vertexCount) :
    polygonInside (rotatePolygon polygon shift) = polygonInside polygon := by
  ext point
  simp only [polygonInside, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
    rotatePolygon_boundary, rotatePolygon_polygonParity]

theorem rotatePolygon_polygonOutside {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) (shift : Fin vertexCount) :
    polygonOutside (rotatePolygon polygon shift) = polygonOutside polygon := by
  ext point
  simp only [polygonOutside, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
    rotatePolygon_boundary, rotatePolygon_polygonParity]

theorem SimplePolygonData.rotate {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) (shift : Fin vertexCount) :
    SimplePolygonData (rotatePolygon polygon shift) := by
  refine {
    three_le := simple.three_le
    vertices_injective := simple.vertices_injective.comp (finCycle shift).injective
    edges_nondegenerate := ?_
    edge_intersection := ?_ }
  · intro edge vertices_eq
    exact simple.edges_nondegenerate (finCycle shift edge)
      (by simpa only [rotatePolygon_apply, finCycle_finRotate] using vertices_eq)
  · intro first second
    rw [rotatePolygon_edgeSet, rotatePolygon_edgeSet, simple.edge_intersection]
    simp only [← finCycle_finRotate, (finCycle shift).injective.eq_iff,
      rotatePolygon_apply]

structure RotatedExtremeVertexData {n : ℕ} (polygon : Polygon Plane (n + 2))
    (shift : Fin (n + 2)) : Prop where
  last_extreme :
    rotatePolygon polygon shift (Fin.last (n + 1)) ∈
      (convexHull ℝ (Set.range (rotatePolygon polygon shift))).extremePoints ℝ
  removed_nondegenerate :
    (removedLastTriangle (rotatePolygon polygon shift)).HasNondegenerateVertices ℝ

theorem SimplePolygonData.exists_rotatedExtremeVertexData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} (simple : SimplePolygonData polygon) :
    ∃ shift : Fin (n + 2), RotatedExtremeVertexData polygon shift := by
  obtain ⟨index, index_extreme, _⟩ :=
    simple.exists_extremeVertex_affineIndependent_neighbors
  obtain ⟨shift, shift_spec⟩ :=
    (finCycle (Fin.last (n + 1))).surjective index
  have rotate_last : finCycle shift (Fin.last (n + 1)) = index := by
    simpa only [finCycle_apply, add_comm] using shift_spec
  have last_extreme :
      rotatePolygon polygon shift (Fin.last (n + 1)) ∈
        (convexHull ℝ (Set.range (rotatePolygon polygon shift))).extremePoints ℝ := by
    rw [rotatePolygon_apply, rotate_last, rotatePolygon_range]
    exact index_extreme
  have rotated_simple : SimplePolygonData (rotatePolygon polygon shift) :=
    simple.rotate shift
  have previous_last :
      (finRotate (n + 2)).symm (Fin.last (n + 1)) =
        (Fin.last n).castSucc := by
    apply (finRotate (n + 2)).injective
    rw [(finRotate (n + 2)).apply_symm_apply, finRotate_penultimate]
  have removed_independent :
      AffineIndependent ℝ
        ![rotatePolygon polygon shift (Fin.last n).castSucc,
          rotatePolygon polygon shift (Fin.last (n + 1)),
          rotatePolygon polygon shift 0] := by
    simpa only [previous_last, finRotate_last] using
      rotated_simple.affineIndependent_neighbors_of_extremeVertex last_extreme
  have removed_nondegenerate :
      (removedLastTriangle (rotatePolygon polygon shift)).HasNondegenerateVertices ℝ := by
    intro triangleIndex
    fin_cases triangleIndex
    · simpa using removed_independent
    · simpa using removed_independent.comm_left.comm_right
    · simpa using removed_independent.comm_right.comm_left
  exact ⟨shift, last_extreme, removed_nondegenerate⟩

noncomputable def RotatedExtremeVertexData.removedTriangle {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) : PlanarTriangle :=
  (removedLastTriangle (rotatePolygon polygon shift)).toTriangle ℝ
    candidate.removed_nondegenerate

noncomputable def RotatedExtremeVertexData.removedTriangleBasis {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    AffineBasis (Fin 3) ℝ Plane :=
  ⟨candidate.removedTriangle.points, candidate.removedTriangle.independent,
    candidate.removedTriangle.span_eq_top finrank_euclideanSpace_fin⟩

@[simp] theorem RotatedExtremeVertexData.removedTriangleBasis_apply {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) (index : Fin 3) :
    candidate.removedTriangleBasis index =
      removedLastTriangle (rotatePolygon polygon shift) index := by
  rfl

theorem RotatedExtremeVertexData.removedTriangle_toPolygon {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    Affine.Triangle.toPolygon candidate.removedTriangle =
      removedLastTriangle (rotatePolygon polygon shift) := by
  exact Polygon.toTriangle_toPolygon _ candidate.removed_nondegenerate

noncomputable def RotatedExtremeVertexData.removedHeight {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) (point : Plane) : ℝ :=
  candidate.removedTriangleBasis.coord 1 point

noncomputable def RotatedExtremeVertexData.removedMinCoord {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) (point : Plane) : ℝ :=
  min (candidate.removedTriangleBasis.coord 0 point)
    (min (candidate.removedTriangleBasis.coord 1 point)
      (candidate.removedTriangleBasis.coord 2 point))

theorem RotatedExtremeVertexData.removedMinCoord_continuous {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    Continuous candidate.removedMinCoord := by
  exact (continuous_barycentric_coord candidate.removedTriangleBasis 0).min
    ((continuous_barycentric_coord candidate.removedTriangleBasis 1).min
      (continuous_barycentric_coord candidate.removedTriangleBasis 2))

theorem RotatedExtremeVertexData.mem_removedTriangle_closedInterior_iff_minCoord_nonneg
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) (point : Plane) :
    point ∈ candidate.removedTriangle.closedInterior ↔
      0 ≤ candidate.removedMinCoord point := by
  rw [← candidate.removedTriangle.convexHull_eq_closedInterior]
  change point ∈ convexHull ℝ (Set.range candidate.removedTriangleBasis) ↔ _
  rw [candidate.removedTriangleBasis.convexHull_eq_nonneg_coord]
  constructor
  · intro coordinates_nonneg
    rw [show candidate.removedMinCoord point =
        min (candidate.removedTriangleBasis.coord 0 point)
          (min (candidate.removedTriangleBasis.coord 1 point)
            (candidate.removedTriangleBasis.coord 2 point)) from rfl,
      le_min_iff, le_min_iff]
    exact ⟨coordinates_nonneg 0, coordinates_nonneg 1, coordinates_nonneg 2⟩
  · intro minimum_nonneg coordinate
    rw [show candidate.removedMinCoord point =
        min (candidate.removedTriangleBasis.coord 0 point)
          (min (candidate.removedTriangleBasis.coord 1 point)
            (candidate.removedTriangleBasis.coord 2 point)) from rfl,
      le_min_iff, le_min_iff] at minimum_nonneg
    fin_cases coordinate
    · exact minimum_nonneg.1
    · exact minimum_nonneg.2.1
    · exact minimum_nonneg.2.2

theorem RotatedExtremeVertexData.mem_removedTriangle_interior_iff_minCoord_pos
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) (point : Plane) :
    point ∈ interior candidate.removedTriangle.closedInterior ↔
      0 < candidate.removedMinCoord point := by
  rw [← candidate.removedTriangle.convexHull_eq_closedInterior]
  change point ∈ interior (convexHull ℝ (Set.range candidate.removedTriangleBasis)) ↔ _
  rw [candidate.removedTriangleBasis.interior_convexHull]
  constructor
  · intro coordinates_pos
    rw [show candidate.removedMinCoord point =
        min (candidate.removedTriangleBasis.coord 0 point)
          (min (candidate.removedTriangleBasis.coord 1 point)
            (candidate.removedTriangleBasis.coord 2 point)) from rfl,
      lt_min_iff, lt_min_iff]
    exact ⟨coordinates_pos 0, coordinates_pos 1, coordinates_pos 2⟩
  · intro minimum_pos coordinate
    rw [show candidate.removedMinCoord point =
        min (candidate.removedTriangleBasis.coord 0 point)
          (min (candidate.removedTriangleBasis.coord 1 point)
            (candidate.removedTriangleBasis.coord 2 point)) from rfl,
      lt_min_iff, lt_min_iff] at minimum_pos
    fin_cases coordinate
    · exact minimum_pos.1
    · exact minimum_pos.2.1
    · exact minimum_pos.2.2

theorem RotatedExtremeVertexData.exists_positiveHeight_removedBoundary_between
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    {outside inside : Plane}
    (outside_not_mem : outside ∉ candidate.removedTriangle.closedInterior)
    (inside_mem : inside ∈ interior candidate.removedTriangle.closedInterior)
    (outside_height_pos : 0 < candidate.removedHeight outside)
    (inside_height_pos : 0 < candidate.removedHeight inside) :
    ∃ point ∈ openSegment ℝ outside inside,
      point ∈ (removedLastTriangle (rotatePolygon polygon shift)).boundary ℝ ∧
        0 < candidate.removedHeight point := by
  let path : ℝ → Plane := AffineMap.lineMap outside inside
  let gauge : ℝ → ℝ := fun parameter ↦ candidate.removedMinCoord (path parameter)
  have outside_gauge_neg : gauge 0 < 0 := by
    have not_nonneg : ¬0 ≤ candidate.removedMinCoord outside := by
      intro minimum_nonneg
      exact outside_not_mem
        ((candidate.mem_removedTriangle_closedInterior_iff_minCoord_nonneg outside).mpr
          minimum_nonneg)
    simpa only [gauge, path, AffineMap.lineMap_apply_zero] using lt_of_not_ge not_nonneg
  have inside_gauge_pos : 0 < gauge 1 := by
    have minimum_pos :=
      (candidate.mem_removedTriangle_interior_iff_minCoord_pos inside).mp inside_mem
    simpa only [gauge, path, AffineMap.lineMap_apply_one] using minimum_pos
  have gauge_continuous : Continuous gauge :=
    candidate.removedMinCoord_continuous.comp AffineMap.lineMap_continuous
  have zero_between : (0 : ℝ) ∈ Set.Ioo (gauge 0) (gauge 1) :=
    ⟨outside_gauge_neg, inside_gauge_pos⟩
  obtain ⟨parameter, parameter_mem, gauge_eq_zero⟩ :=
    intermediate_value_Ioo (show (0 : ℝ) ≤ 1 by norm_num)
      gauge_continuous.continuousOn zero_between
  let point := path parameter
  have point_mem_segment : point ∈ openSegment ℝ outside inside := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨parameter, parameter_mem, rfl⟩
  have point_mem_closed : point ∈ candidate.removedTriangle.closedInterior := by
    apply (candidate.mem_removedTriangle_closedInterior_iff_minCoord_nonneg point).mpr
    change 0 ≤ gauge parameter
    rw [gauge_eq_zero]
  have point_not_mem_interior : point ∉ interior candidate.removedTriangle.closedInterior := by
    intro point_mem_interior
    have minimum_pos :=
      (candidate.mem_removedTriangle_interior_iff_minCoord_pos point).mp point_mem_interior
    change 0 < gauge parameter at minimum_pos
    linarith
  have point_mem_frontier : point ∈ frontier candidate.removedTriangle.closedInterior := by
    rw [candidate.removedTriangle.isClosed_closedInterior.frontier_eq]
    exact ⟨point_mem_closed, point_not_mem_interior⟩
  have point_mem_removedBoundary :
      point ∈ (removedLastTriangle (rotatePolygon polygon shift)).boundary ℝ := by
    rw [← candidate.removedTriangle_toPolygon,
      planarTriangle_polygonBoundary_eq_frontier]
    exact point_mem_frontier
  have point_height_pos : 0 < candidate.removedHeight point := by
    change 0 < candidate.removedTriangleBasis.coord 1
      (AffineMap.lineMap outside inside parameter)
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    have first_term_pos :
        0 < (1 - parameter) * candidate.removedHeight outside :=
      mul_pos (sub_pos.mpr parameter_mem.2) outside_height_pos
    have second_term_pos :
        0 < parameter * candidate.removedHeight inside :=
      mul_pos parameter_mem.1 inside_height_pos
    change 0 < (1 - parameter) * candidate.removedHeight outside +
      parameter * candidate.removedHeight inside
    positivity
  exact ⟨point, point_mem_segment, point_mem_removedBoundary, point_height_pos⟩

@[simp] theorem RotatedExtremeVertexData.removedHeight_last {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    candidate.removedHeight
        (rotatePolygon polygon shift (Fin.last (n + 1))) = 1 := by
  change candidate.removedTriangleBasis.coord 1
      (candidate.removedTriangleBasis 1) = 1
  exact candidate.removedTriangleBasis.coord_apply_eq 1

@[simp] theorem RotatedExtremeVertexData.removedHeight_penultimate {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    candidate.removedHeight
        (rotatePolygon polygon shift (Fin.last n).castSucc) = 0 := by
  change candidate.removedTriangleBasis.coord 1
      (candidate.removedTriangleBasis 0) = 0
  exact candidate.removedTriangleBasis.coord_apply_ne (by omega)

@[simp] theorem RotatedExtremeVertexData.removedHeight_zero {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    candidate.removedHeight (rotatePolygon polygon shift 0) = 0 := by
  change candidate.removedTriangleBasis.coord 1
      (candidate.removedTriangleBasis 2) = 0
  exact candidate.removedTriangleBasis.coord_apply_ne (by omega)

theorem RotatedExtremeVertexData.removedHeight_eq_zero_of_mem_diagonal {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) {point : Plane}
    (point_mem : point ∈ affineSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0)) :
    candidate.removedHeight point = 0 := by
  rw [affineSegment_eq_segment, segment_eq_image_lineMap] at point_mem
  obtain ⟨parameter, _, rfl⟩ := point_mem
  change candidate.removedTriangleBasis.coord 1
      (AffineMap.lineMap
        (rotatePolygon polygon shift (Fin.last n).castSucc)
        (rotatePolygon polygon shift 0) parameter) = 0
  rw [AffineMap.apply_lineMap]
  change AffineMap.lineMap
      (candidate.removedHeight
        (rotatePolygon polygon shift (Fin.last n).castSucc))
      (candidate.removedHeight (rotatePolygon polygon shift 0)) parameter = 0
  rw [candidate.removedHeight_penultimate, candidate.removedHeight_zero,
    AffineMap.lineMap_same]
  rfl

theorem RotatedExtremeVertexData.removedTriangleCoord_nonneg_of_mem {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) {point : Plane}
    (point_mem : point ∈ candidate.removedTriangle.closedInterior)
    (index : Fin 3) :
    0 ≤ candidate.removedTriangleBasis.coord index point := by
  have point_mem_hull :
      point ∈ convexHull ℝ (Set.range candidate.removedTriangleBasis) := by
    rw [show Set.range candidate.removedTriangleBasis =
        Set.range candidate.removedTriangle.points from rfl,
      candidate.removedTriangle.convexHull_eq_closedInterior]
    exact point_mem
  rw [candidate.removedTriangleBasis.convexHull_eq_nonneg_coord] at point_mem_hull
  exact point_mem_hull index

theorem RotatedExtremeVertexData.removedHeight_nonneg_of_mem {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) {point : Plane}
    (point_mem : point ∈ candidate.removedTriangle.closedInterior) :
    0 ≤ candidate.removedHeight point :=
  candidate.removedTriangleCoord_nonneg_of_mem point_mem 1

theorem RotatedExtremeVertexData.removedHeight_lt_one_of_index_ne_last {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon) {index : Fin (n + 2)}
    (index_ne_last : index ≠ Fin.last (n + 1))
    (index_mem : rotatePolygon polygon shift index ∈
      candidate.removedTriangle.closedInterior) :
    candidate.removedHeight (rotatePolygon polygon shift index) < 1 := by
  let basis := candidate.removedTriangleBasis
  let point := rotatePolygon polygon shift index
  have coord_zero_nonneg : 0 ≤ basis.coord 0 point :=
    candidate.removedTriangleCoord_nonneg_of_mem index_mem 0
  have coord_one_nonneg : 0 ≤ basis.coord 1 point :=
    candidate.removedTriangleCoord_nonneg_of_mem index_mem 1
  have coord_two_nonneg : 0 ≤ basis.coord 2 point :=
    candidate.removedTriangleCoord_nonneg_of_mem index_mem 2
  have coord_sum : basis.coord 0 point + basis.coord 1 point + basis.coord 2 point = 1 := by
    simpa only [Fin.sum_univ_three] using basis.sum_coord_apply_eq_one point
  have coord_one_le : basis.coord 1 point ≤ 1 := by linarith
  apply lt_of_le_of_ne coord_one_le
  intro coord_one_eq
  have coord_zero_eq : basis.coord 0 point = 0 := by linarith
  have coord_two_eq : basis.coord 2 point = 0 := by linarith
  have point_eq_last : point = basis 1 := by
    have basis_one_eq_point := basis.linear_combination_coord_eq_self point
    simp only [Fin.sum_univ_three, coord_zero_eq, coord_one_eq, coord_two_eq,
      zero_smul, one_smul, zero_add, add_zero] at basis_one_eq_point
    exact basis_one_eq_point.symm
  have basis_one_eq_last :
      basis 1 = rotatePolygon polygon shift (Fin.last (n + 1)) := by
    rfl
  apply index_ne_last
  apply (simple.rotate shift).vertices_injective
  exact point_eq_last.trans basis_one_eq_last

structure RemovedTriangleHighestVertexData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) where
  index : Fin (n + 2)
  index_ne_last : index ≠ Fin.last (n + 1)
  index_mem : rotatePolygon polygon shift index ∈ candidate.removedTriangle.closedInterior
  height_nonneg : 0 ≤ candidate.removedHeight (rotatePolygon polygon shift index)
  height_lt_one : candidate.removedHeight (rotatePolygon polygon shift index) < 1
  maximal : ∀ other : Fin (n + 2), other ≠ Fin.last (n + 1) →
    rotatePolygon polygon shift other ∈ candidate.removedTriangle.closedInterior →
    candidate.removedHeight (rotatePolygon polygon shift other) ≤
      candidate.removedHeight (rotatePolygon polygon shift index)

theorem RotatedExtremeVertexData.exists_removedTriangleHighestVertexData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon) :
    Nonempty (RemovedTriangleHighestVertexData candidate) := by
  classical
  let indices := Finset.univ.filter fun index : Fin (n + 2) ↦
    index ≠ Fin.last (n + 1) ∧
      rotatePolygon polygon shift index ∈ candidate.removedTriangle.closedInterior
  have penultimate_mem : (Fin.last n).castSucc ∈ indices := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Fin.castSucc_ne_last (Fin.last n), ?_⟩
    change candidate.removedTriangle.points 0 ∈ candidate.removedTriangle.closedInterior
    exact candidate.removedTriangle.point_mem_closedInterior 0
  obtain ⟨index, index_mem, maximal⟩ := indices.exists_max_image
    (fun other ↦ candidate.removedHeight (rotatePolygon polygon shift other))
    ⟨_, penultimate_mem⟩
  have index_spec := (Finset.mem_filter.mp index_mem).2
  refine ⟨{
    index := index
    index_ne_last := index_spec.1
    index_mem := index_spec.2
    height_nonneg := candidate.removedHeight_nonneg_of_mem index_spec.2
    height_lt_one := candidate.removedHeight_lt_one_of_index_ne_last
      simple index_spec.1 index_spec.2
    maximal := ?_ }⟩
  intro other other_ne_last other_mem
  exact maximal other (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, other_ne_last, other_mem⟩)

theorem RemovedTriangleHighestVertexData.height_pos_of_exists {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (exists_positive : ∃ other : Fin (n + 2),
      other ≠ Fin.last (n + 1) ∧
        rotatePolygon polygon shift other ∈ candidate.removedTriangle.closedInterior ∧
        0 < candidate.removedHeight (rotatePolygon polygon shift other)) :
    0 < candidate.removedHeight (rotatePolygon polygon shift highest.index) := by
  obtain ⟨other, other_ne_last, other_mem, other_pos⟩ := exists_positive
  exact other_pos.trans_le (highest.maximal other other_ne_last other_mem)

theorem RemovedTriangleHighestVertexData.mem_interior_of_height_pos {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (height_pos :
      0 < candidate.removedHeight (rotatePolygon polygon shift highest.index)) :
    rotatePolygon polygon shift highest.index ∈
      interior candidate.removedTriangle.closedInterior := by
  let rotated := rotatePolygon polygon shift
  let basis := candidate.removedTriangleBasis
  let point := rotated highest.index
  have coord_zero_nonneg : 0 ≤ basis.coord 0 point :=
    candidate.removedTriangleCoord_nonneg_of_mem highest.index_mem 0
  have coord_one_nonneg : 0 ≤ basis.coord 1 point :=
    candidate.removedTriangleCoord_nonneg_of_mem highest.index_mem 1
  have coord_two_nonneg : 0 ≤ basis.coord 2 point :=
    candidate.removedTriangleCoord_nonneg_of_mem highest.index_mem 2
  have coord_sum : basis.coord 0 point + basis.coord 1 point + basis.coord 2 point = 1 := by
    simpa only [Fin.sum_univ_three] using basis.sum_coord_apply_eq_one point
  have coord_zero_pos : 0 < basis.coord 0 point := by
    apply lt_of_le_of_ne coord_zero_nonneg
    intro coord_zero_eq
    have coord_zero_eq_zero : basis.coord 0 point = 0 := coord_zero_eq.symm
    have coord_one_add_two : basis.coord 1 point + basis.coord 2 point = 1 := by
      linarith
    have basis_combination := basis.linear_combination_coord_eq_self point
    simp only [Fin.sum_univ_three, coord_zero_eq_zero, zero_smul, zero_add]
      at basis_combination
    have point_mem_segment : point ∈ segment ℝ (basis 1) (basis 2) :=
      ⟨_, _, coord_one_nonneg, coord_two_nonneg, coord_one_add_two, basis_combination⟩
    have point_mem_edge : point ∈ rotated.edgeSet ℝ (Fin.last (n + 1)) := by
      rw [Polygon.edgeSet, finRotate_last, affineSegment_eq_segment]
      simpa only [basis, RotatedExtremeVertexData.removedTriangleBasis_apply,
        removedLastTriangle_one, removedLastTriangle_two] using point_mem_segment
    rcases ((simple.rotate shift).vertex_mem_edgeSet_iff
      highest.index (Fin.last (n + 1))).mp point_mem_edge with index_last | index_zero
    · exact highest.index_ne_last index_last
    · have index_eq_zero : highest.index = 0 := by
        simpa only [finRotate_last] using index_zero.symm
      have point_eq_zero : point = rotated 0 := congrArg rotated index_eq_zero
      have height_eq_zero : candidate.removedHeight point = 0 := by
        rw [point_eq_zero]
        exact candidate.removedHeight_zero
      change 0 < candidate.removedHeight point at height_pos
      linarith
  have coord_two_pos : 0 < basis.coord 2 point := by
    apply lt_of_le_of_ne coord_two_nonneg
    intro coord_two_eq
    have coord_two_eq_zero : basis.coord 2 point = 0 := coord_two_eq.symm
    have coord_zero_add_one : basis.coord 0 point + basis.coord 1 point = 1 := by
      linarith
    have basis_combination := basis.linear_combination_coord_eq_self point
    simp only [Fin.sum_univ_three, coord_two_eq_zero, zero_smul, add_zero]
      at basis_combination
    have point_mem_segment : point ∈ segment ℝ (basis 0) (basis 1) :=
      ⟨_, _, coord_zero_nonneg, coord_one_nonneg, coord_zero_add_one, basis_combination⟩
    have point_mem_edge : point ∈ rotated.edgeSet ℝ (Fin.last n).castSucc := by
      rw [Polygon.edgeSet, finRotate_penultimate, affineSegment_eq_segment]
      simpa only [basis, RotatedExtremeVertexData.removedTriangleBasis_apply,
        removedLastTriangle_zero, removedLastTriangle_one] using point_mem_segment
    rcases ((simple.rotate shift).vertex_mem_edgeSet_iff
      highest.index (Fin.last n).castSucc).mp point_mem_edge with index_penultimate | index_last
    · have point_eq_penultimate : point = rotated (Fin.last n).castSucc :=
        congrArg rotated index_penultimate
      have height_eq_zero : candidate.removedHeight point = 0 := by
        rw [point_eq_penultimate]
        exact candidate.removedHeight_penultimate
      change 0 < candidate.removedHeight point at height_pos
      linarith
    · have index_eq_last : highest.index = Fin.last (n + 1) := by
        simpa only [finRotate_penultimate] using index_last.symm
      exact highest.index_ne_last index_eq_last
  have coord_one_pos : 0 < basis.coord 1 point := by
    exact height_pos
  rw [← candidate.removedTriangle.convexHull_eq_closedInterior]
  change point ∈ interior (convexHull ℝ (Set.range basis))
  rw [basis.interior_convexHull]
  intro coordinate
  fin_cases coordinate
  · exact coord_zero_pos
  · exact coord_one_pos
  · exact coord_two_pos

theorem RemovedTriangleHighestVertexData.openSegment_subset_triangleInterior {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (height_pos :
      0 < candidate.removedHeight (rotatePolygon polygon shift highest.index)) :
    openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift highest.index) ⊆
      interior candidate.removedTriangle.closedInterior := by
  apply (planarTriangle_closedInterior_isConvex candidate.removedTriangle)
    |>.openSegment_self_interior_subset_interior
  · change candidate.removedTriangle.points 1 ∈ candidate.removedTriangle.closedInterior
    exact candidate.removedTriangle.point_mem_closedInterior 1
  · exact highest.mem_interior_of_height_pos simple height_pos

theorem RemovedTriangleHighestVertexData.removedHeight_lt_of_mem_openSegment {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate) {point : Plane}
    (point_mem : point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift highest.index)) :
    candidate.removedHeight (rotatePolygon polygon shift highest.index) <
      candidate.removedHeight point := by
  rw [openSegment_eq_image_lineMap] at point_mem
  obtain ⟨parameter, parameter_mem, rfl⟩ := point_mem
  change candidate.removedTriangleBasis.coord 1
      (rotatePolygon polygon shift highest.index) <
    candidate.removedTriangleBasis.coord 1
      (AffineMap.lineMap
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift highest.index) parameter)
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  have last_coord : candidate.removedTriangleBasis.coord 1
      (rotatePolygon polygon shift (Fin.last (n + 1))) = 1 := by
    exact candidate.removedHeight_last
  simp only [last_coord, smul_eq_mul, mul_one]
  change candidate.removedHeight (rotatePolygon polygon shift highest.index) <
    (1 - parameter) +
      parameter * candidate.removedHeight (rotatePolygon polygon shift highest.index)
  have product_pos : 0 < (1 - parameter) *
      (1 - candidate.removedHeight (rotatePolygon polygon shift highest.index)) :=
    mul_pos (sub_pos.mpr parameter_mem.2) (sub_pos.mpr highest.height_lt_one)
  nlinarith

theorem RemovedTriangleHighestVertexData.openSegment_disjoint_vertexRange {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (height_pos :
      0 < candidate.removedHeight (rotatePolygon polygon shift highest.index)) :
    Disjoint (Set.range (rotatePolygon polygon shift))
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift highest.index)) := by
  rw [Set.disjoint_left]
  rintro point ⟨index, rfl⟩ point_mem_segment
  have index_ne_last : index ≠ Fin.last (n + 1) := by
    intro index_eq_last
    subst index
    have endpoint_eq := (left_mem_openSegment_iff.mp point_mem_segment)
    exact highest.index_ne_last
      ((simple.rotate shift).vertices_injective endpoint_eq.symm)
  have point_mem_closed :
      rotatePolygon polygon shift index ∈ candidate.removedTriangle.closedInterior :=
    interior_subset
      (highest.openSegment_subset_triangleInterior simple height_pos point_mem_segment)
  have height_le := highest.maximal index index_ne_last point_mem_closed
  have height_gt := highest.removedHeight_lt_of_mem_openSegment point_mem_segment
  exact (not_lt_of_ge height_le) height_gt

theorem RemovedTriangleHighestVertexData.openSegment_disjoint_removedBoundary {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (height_pos :
      0 < candidate.removedHeight (rotatePolygon polygon shift highest.index)) :
    Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift highest.index))
      ((removedLastTriangle (rotatePolygon polygon shift)).boundary ℝ) := by
  rw [Set.disjoint_left]
  intro point point_mem_segment point_mem_boundary
  have point_mem_triangleInterior :
      point ∈ interior candidate.removedTriangle.closedInterior :=
    highest.openSegment_subset_triangleInterior simple height_pos point_mem_segment
  have point_mem_removedInside :
      point ∈ polygonInside
        (removedLastTriangle (rotatePolygon polygon shift)) := by
    rw [← candidate.removedTriangle_toPolygon,
      planarTriangle_polygonInside_eq_interior]
    exact point_mem_triangleInterior
  exact point_mem_removedInside.1 point_mem_boundary

theorem RemovedTriangleHighestVertexData.exists_nonincident_openEdge_of_mem_boundary {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (height_pos :
      0 < candidate.removedHeight (rotatePolygon polygon shift highest.index))
    {point : Plane}
    (point_mem_segment : point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift highest.index))
    (point_mem_boundary : point ∈ (rotatePolygon polygon shift).boundary ℝ) :
    ∃ edge : Fin (n + 2),
      edge ≠ (Fin.last n).castSucc ∧
        edge ≠ Fin.last (n + 1) ∧
        point ∈ openSegment ℝ
          (rotatePolygon polygon shift edge)
          (rotatePolygon polygon shift (finRotate (n + 2) edge)) := by
  let rotated := rotatePolygon polygon shift
  rw [Polygon.boundary, Set.mem_iUnion] at point_mem_boundary
  obtain ⟨edge, point_mem_edge⟩ := point_mem_boundary
  have edge_ne_penultimate : edge ≠ (Fin.last n).castSucc := by
    intro edge_eq
    subst edge
    apply Set.disjoint_left.mp
      (highest.openSegment_disjoint_removedBoundary simple height_pos)
      point_mem_segment
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem (0 : Fin 3) (by
      simpa only [removedLastTriangle_edgeSet_zero] using point_mem_edge)
  have edge_ne_last : edge ≠ Fin.last (n + 1) := by
    intro edge_eq
    subst edge
    apply Set.disjoint_left.mp
      (highest.openSegment_disjoint_removedBoundary simple height_pos)
      point_mem_segment
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem (1 : Fin 3) (by
      simpa only [removedLastTriangle_edgeSet_one] using point_mem_edge)
  have point_mem_closedSegment : point ∈ segment ℝ
      (rotated edge) (rotated (finRotate (n + 2) edge)) := by
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using point_mem_edge
  have point_ne_start : rotated edge ≠ point := by
    intro start_eq
    apply Set.disjoint_left.mp
      (highest.openSegment_disjoint_vertexRange simple height_pos)
      ⟨edge, rfl⟩
    rwa [start_eq]
  have point_ne_finish : rotated (finRotate (n + 2) edge) ≠ point := by
    intro finish_eq
    apply Set.disjoint_left.mp
      (highest.openSegment_disjoint_vertexRange simple height_pos)
      ⟨finRotate (n + 2) edge, rfl⟩
    rwa [finish_eq]
  exact ⟨edge, edge_ne_penultimate, edge_ne_last,
    mem_openSegment_of_ne_left_right point_ne_start point_ne_finish
      point_mem_closedSegment⟩

theorem RemovedTriangleHighestVertexData.openSegment_disjoint_boundary {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (height_pos :
      0 < candidate.removedHeight (rotatePolygon polygon shift highest.index)) :
    Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift highest.index))
      ((rotatePolygon polygon shift).boundary ℝ) := by
  let rotated := rotatePolygon polygon shift
  rw [Set.disjoint_left]
  intro point point_mem_diagonal point_mem_boundary
  obtain ⟨edge, edge_ne_penultimate, edge_ne_last, point_mem_openEdge⟩ :=
    highest.exists_nonincident_openEdge_of_mem_boundary simple height_pos
      point_mem_diagonal point_mem_boundary
  have point_mem_triangleInterior :
      point ∈ interior candidate.removedTriangle.closedInterior :=
    highest.openSegment_subset_triangleInterior simple height_pos point_mem_diagonal
  have point_height_gt :
      candidate.removedHeight (rotated highest.index) <
        candidate.removedHeight point :=
    highest.removedHeight_lt_of_mem_openSegment point_mem_diagonal
  have point_height_pos : 0 < candidate.removedHeight point :=
    highest.height_nonneg.trans_lt point_height_gt
  have finish_ne_last : finRotate (n + 2) edge ≠ Fin.last (n + 1) := by
    intro finish_eq_last
    apply edge_ne_penultimate
    apply (finRotate (n + 2)).injective
    rw [finish_eq_last, finRotate_penultimate]
  have endpoint_impossible : ∀ endpoint : Fin (n + 2),
      endpoint ≠ Fin.last (n + 1) →
      candidate.removedHeight point ≤ candidate.removedHeight (rotated endpoint) →
      openSegment ℝ (rotated endpoint) point ⊆
        openSegment ℝ (rotated edge) (rotated (finRotate (n + 2) edge)) → False := by
    intro endpoint endpoint_ne_last point_height_le_endpoint nested_segment
    have endpoint_height_gt :
        candidate.removedHeight (rotated highest.index) <
          candidate.removedHeight (rotated endpoint) :=
      point_height_gt.trans_le point_height_le_endpoint
    have endpoint_height_pos : 0 < candidate.removedHeight (rotated endpoint) :=
      point_height_pos.trans_le point_height_le_endpoint
    by_cases endpoint_mem :
        rotated endpoint ∈ candidate.removedTriangle.closedInterior
    · exact (not_lt_of_ge (highest.maximal endpoint endpoint_ne_last endpoint_mem))
        endpoint_height_gt
    · obtain ⟨boundaryPoint, boundaryPoint_mem_segment,
          boundaryPoint_mem_removedBoundary, boundaryPoint_height_pos⟩ :=
        candidate.exists_positiveHeight_removedBoundary_between endpoint_mem
          point_mem_triangleInterior endpoint_height_pos point_height_pos
      have boundaryPoint_mem_openEdge : boundaryPoint ∈ openSegment ℝ
          (rotated edge) (rotated (finRotate (n + 2) edge)) :=
        nested_segment boundaryPoint_mem_segment
      rw [Polygon.boundary, Set.mem_iUnion] at boundaryPoint_mem_removedBoundary
      obtain ⟨removedEdge, boundaryPoint_mem_removedEdge⟩ :=
        boundaryPoint_mem_removedBoundary
      fin_cases removedEdge
      · have boundaryPoint_mem_incident :
            boundaryPoint ∈ rotated.edgeSet ℝ (Fin.last n).castSucc := by
          change boundaryPoint ∈
            (removedLastTriangle (rotatePolygon polygon shift)).edgeSet ℝ 0
              at boundaryPoint_mem_removedEdge
          rw [removedLastTriangle_edgeSet_zero] at boundaryPoint_mem_removedEdge
          exact boundaryPoint_mem_removedEdge
        have incident_eq := ((simple.rotate shift).mem_edgeSet_iff_of_mem_openSegment
          boundaryPoint_mem_openEdge).mp boundaryPoint_mem_incident
        exact edge_ne_penultimate incident_eq.symm
      · have boundaryPoint_mem_incident :
            boundaryPoint ∈ rotated.edgeSet ℝ (Fin.last (n + 1)) := by
          change boundaryPoint ∈
            (removedLastTriangle (rotatePolygon polygon shift)).edgeSet ℝ 1
              at boundaryPoint_mem_removedEdge
          rw [removedLastTriangle_edgeSet_one] at boundaryPoint_mem_removedEdge
          exact boundaryPoint_mem_removedEdge
        have incident_eq := ((simple.rotate shift).mem_edgeSet_iff_of_mem_openSegment
          boundaryPoint_mem_openEdge).mp boundaryPoint_mem_incident
        exact edge_ne_last incident_eq.symm
      · have boundaryPoint_mem_diagonal : boundaryPoint ∈ affineSegment ℝ
            (rotated (Fin.last n).castSucc) (rotated 0) := by
          change boundaryPoint ∈
            (removedLastTriangle (rotatePolygon polygon shift)).edgeSet ℝ 2
              at boundaryPoint_mem_removedEdge
          rw [removedLastTriangle_edgeSet_two, dropLast_edgeSet_last]
            at boundaryPoint_mem_removedEdge
          exact boundaryPoint_mem_removedEdge
        have boundaryPoint_height_zero :=
          candidate.removedHeight_eq_zero_of_mem_diagonal boundaryPoint_mem_diagonal
        linarith
  rw [openSegment_eq_image_lineMap] at point_mem_openEdge
  obtain ⟨parameter, parameter_mem, point_eq⟩ := point_mem_openEdge
  have point_height_eq : candidate.removedHeight point =
      (1 - parameter) * candidate.removedHeight (rotated edge) +
        parameter * candidate.removedHeight (rotated (finRotate (n + 2) edge)) := by
    rw [← point_eq]
    change candidate.removedTriangleBasis.coord 1
        (AffineMap.lineMap (rotated edge) (rotated (finRotate (n + 2) edge)) parameter) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    rfl
  by_cases point_le_start :
      candidate.removedHeight point ≤ candidate.removedHeight (rotated edge)
  · exact endpoint_impossible edge edge_ne_last point_le_start
      (openSegment_left_subset_of_mem_openSegment
        (show point ∈ openSegment ℝ (rotated edge)
          (rotated (finRotate (n + 2) edge)) by
            rw [openSegment_eq_image_lineMap]
            exact ⟨parameter, parameter_mem, point_eq⟩))
  · have start_lt_point :
        candidate.removedHeight (rotated edge) < candidate.removedHeight point :=
      lt_of_not_ge point_le_start
    have point_le_finish : candidate.removedHeight point ≤
        candidate.removedHeight (rotated (finRotate (n + 2) edge)) := by
      by_contra not_point_le_finish
      have finish_lt_point : candidate.removedHeight (rotated (finRotate (n + 2) edge)) <
          candidate.removedHeight point := lt_of_not_ge not_point_le_finish
      have first_difference_pos : 0 < (1 - parameter) *
          (candidate.removedHeight point - candidate.removedHeight (rotated edge)) :=
        mul_pos (sub_pos.mpr parameter_mem.2) (sub_pos.mpr start_lt_point)
      have second_difference_pos : 0 < parameter *
          (candidate.removedHeight point -
            candidate.removedHeight (rotated (finRotate (n + 2) edge))) :=
        mul_pos parameter_mem.1 (sub_pos.mpr finish_lt_point)
      nlinarith
    exact endpoint_impossible (finRotate (n + 2) edge) finish_ne_last point_le_finish
      (openSegment_right_subset_of_mem_openSegment
        (show point ∈ openSegment ℝ (rotated edge)
          (rotated (finRotate (n + 2) edge)) by
            rw [openSegment_eq_image_lineMap]
            exact ⟨parameter, parameter_mem, point_eq⟩))

theorem RemovedTriangleHighestVertexData.openSegment_disjoint_boundary_of_subset_triangleInterior
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (segment_subset :
      openSegment ℝ
          (rotatePolygon polygon shift (Fin.last (n + 1)))
          (rotatePolygon polygon shift highest.index) ⊆
        interior candidate.removedTriangle.closedInterior) :
    Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift highest.index))
      ((rotatePolygon polygon shift).boundary ℝ) := by
  let rotated := rotatePolygon polygon shift
  have segment_disjoint_vertexRange :
      Disjoint (Set.range rotated)
        (openSegment ℝ (rotated (Fin.last (n + 1))) (rotated highest.index)) := by
    rw [Set.disjoint_left]
    rintro point ⟨index, rfl⟩ point_mem_segment
    have index_ne_last : index ≠ Fin.last (n + 1) := by
      intro index_eq_last
      subst index
      have endpoint_eq := left_mem_openSegment_iff.mp point_mem_segment
      exact highest.index_ne_last
        ((simple.rotate shift).vertices_injective endpoint_eq.symm)
    have point_mem_closed :
        rotated index ∈ candidate.removedTriangle.closedInterior :=
      interior_subset (segment_subset point_mem_segment)
    have height_le := highest.maximal index index_ne_last point_mem_closed
    have height_gt := highest.removedHeight_lt_of_mem_openSegment point_mem_segment
    exact (not_lt_of_ge height_le) height_gt
  have segment_disjoint_removedBoundary :
      Disjoint
        (openSegment ℝ (rotated (Fin.last (n + 1))) (rotated highest.index))
        ((removedLastTriangle rotated).boundary ℝ) := by
    rw [Set.disjoint_left]
    intro point point_mem_segment point_mem_boundary
    have point_mem_removedInside : point ∈ polygonInside (removedLastTriangle rotated) := by
      rw [← candidate.removedTriangle_toPolygon,
        planarTriangle_polygonInside_eq_interior]
      exact segment_subset point_mem_segment
    exact point_mem_removedInside.1 point_mem_boundary
  rw [Set.disjoint_left]
  intro point point_mem_diagonal point_mem_boundary
  rw [Polygon.boundary, Set.mem_iUnion] at point_mem_boundary
  obtain ⟨edge, point_mem_edge⟩ := point_mem_boundary
  have edge_ne_penultimate : edge ≠ (Fin.last n).castSucc := by
    intro edge_eq
    subst edge
    apply Set.disjoint_left.mp segment_disjoint_removedBoundary point_mem_diagonal
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem (0 : Fin 3) (by
      simpa only [removedLastTriangle_edgeSet_zero] using point_mem_edge)
  have edge_ne_last : edge ≠ Fin.last (n + 1) := by
    intro edge_eq
    subst edge
    apply Set.disjoint_left.mp segment_disjoint_removedBoundary point_mem_diagonal
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem (1 : Fin 3) (by
      simpa only [removedLastTriangle_edgeSet_one] using point_mem_edge)
  have point_mem_closedSegment :
      point ∈ segment ℝ (rotated edge) (rotated (finRotate (n + 2) edge)) := by
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using point_mem_edge
  have point_ne_start : rotated edge ≠ point := by
    intro start_eq
    apply Set.disjoint_left.mp segment_disjoint_vertexRange ⟨edge, rfl⟩
    rwa [start_eq]
  have point_ne_finish : rotated (finRotate (n + 2) edge) ≠ point := by
    intro finish_eq
    apply Set.disjoint_left.mp segment_disjoint_vertexRange
      ⟨finRotate (n + 2) edge, rfl⟩
    rwa [finish_eq]
  have point_mem_openEdge :
      point ∈ openSegment ℝ (rotated edge) (rotated (finRotate (n + 2) edge)) :=
    mem_openSegment_of_ne_left_right point_ne_start point_ne_finish point_mem_closedSegment
  have point_mem_triangleInterior :
      point ∈ interior candidate.removedTriangle.closedInterior :=
    segment_subset point_mem_diagonal
  have point_height_gt :
      candidate.removedHeight (rotated highest.index) < candidate.removedHeight point :=
    highest.removedHeight_lt_of_mem_openSegment point_mem_diagonal
  have point_height_pos : 0 < candidate.removedHeight point :=
    highest.height_nonneg.trans_lt point_height_gt
  have finish_ne_last : finRotate (n + 2) edge ≠ Fin.last (n + 1) := by
    intro finish_eq_last
    apply edge_ne_penultimate
    apply (finRotate (n + 2)).injective
    rw [finish_eq_last, finRotate_penultimate]
  have endpoint_impossible : ∀ endpoint : Fin (n + 2),
      endpoint ≠ Fin.last (n + 1) →
      candidate.removedHeight point ≤ candidate.removedHeight (rotated endpoint) →
      openSegment ℝ (rotated endpoint) point ⊆
        openSegment ℝ (rotated edge) (rotated (finRotate (n + 2) edge)) → False := by
    intro endpoint endpoint_ne_last point_height_le_endpoint nested_segment
    have endpoint_height_gt : candidate.removedHeight (rotated highest.index) <
        candidate.removedHeight (rotated endpoint) :=
      point_height_gt.trans_le point_height_le_endpoint
    have endpoint_height_pos : 0 < candidate.removedHeight (rotated endpoint) :=
      point_height_pos.trans_le point_height_le_endpoint
    by_cases endpoint_mem : rotated endpoint ∈ candidate.removedTriangle.closedInterior
    · exact (not_lt_of_ge (highest.maximal endpoint endpoint_ne_last endpoint_mem))
        endpoint_height_gt
    · obtain ⟨boundaryPoint, boundaryPoint_mem_segment,
          boundaryPoint_mem_removedBoundary, boundaryPoint_height_pos⟩ :=
        candidate.exists_positiveHeight_removedBoundary_between endpoint_mem
          point_mem_triangleInterior endpoint_height_pos point_height_pos
      have boundaryPoint_mem_openEdge : boundaryPoint ∈ openSegment ℝ
          (rotated edge) (rotated (finRotate (n + 2) edge)) :=
        nested_segment boundaryPoint_mem_segment
      rw [Polygon.boundary, Set.mem_iUnion] at boundaryPoint_mem_removedBoundary
      obtain ⟨removedEdge, boundaryPoint_mem_removedEdge⟩ :=
        boundaryPoint_mem_removedBoundary
      fin_cases removedEdge
      · have boundaryPoint_mem_incident :
            boundaryPoint ∈ rotated.edgeSet ℝ (Fin.last n).castSucc := by
          change boundaryPoint ∈ (removedLastTriangle rotated).edgeSet ℝ 0
            at boundaryPoint_mem_removedEdge
          rw [removedLastTriangle_edgeSet_zero] at boundaryPoint_mem_removedEdge
          exact boundaryPoint_mem_removedEdge
        have incident_eq := ((simple.rotate shift).mem_edgeSet_iff_of_mem_openSegment
          boundaryPoint_mem_openEdge).mp boundaryPoint_mem_incident
        exact edge_ne_penultimate incident_eq.symm
      · have boundaryPoint_mem_incident :
            boundaryPoint ∈ rotated.edgeSet ℝ (Fin.last (n + 1)) := by
          change boundaryPoint ∈ (removedLastTriangle rotated).edgeSet ℝ 1
            at boundaryPoint_mem_removedEdge
          rw [removedLastTriangle_edgeSet_one] at boundaryPoint_mem_removedEdge
          exact boundaryPoint_mem_removedEdge
        have incident_eq := ((simple.rotate shift).mem_edgeSet_iff_of_mem_openSegment
          boundaryPoint_mem_openEdge).mp boundaryPoint_mem_incident
        exact edge_ne_last incident_eq.symm
      · have boundaryPoint_mem_removedDiagonal : boundaryPoint ∈ affineSegment ℝ
            (rotated (Fin.last n).castSucc) (rotated 0) := by
          change boundaryPoint ∈ (removedLastTriangle rotated).edgeSet ℝ 2
            at boundaryPoint_mem_removedEdge
          rw [removedLastTriangle_edgeSet_two, dropLast_edgeSet_last]
            at boundaryPoint_mem_removedEdge
          exact boundaryPoint_mem_removedEdge
        have boundaryPoint_height_zero :=
          candidate.removedHeight_eq_zero_of_mem_diagonal
            boundaryPoint_mem_removedDiagonal
        linarith
  rw [openSegment_eq_image_lineMap] at point_mem_openEdge
  obtain ⟨parameter, parameter_mem, point_eq⟩ := point_mem_openEdge
  have point_height_eq : candidate.removedHeight point =
      (1 - parameter) * candidate.removedHeight (rotated edge) +
        parameter * candidate.removedHeight (rotated (finRotate (n + 2) edge)) := by
    rw [← point_eq]
    change candidate.removedTriangleBasis.coord 1
        (AffineMap.lineMap (rotated edge) (rotated (finRotate (n + 2) edge)) parameter) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    rfl
  by_cases point_le_start :
      candidate.removedHeight point ≤ candidate.removedHeight (rotated edge)
  · exact endpoint_impossible edge edge_ne_last point_le_start
      (openSegment_left_subset_of_mem_openSegment
        (show point ∈ openSegment ℝ (rotated edge)
          (rotated (finRotate (n + 2) edge)) by
            rw [openSegment_eq_image_lineMap]
            exact ⟨parameter, parameter_mem, point_eq⟩))
  · have start_lt_point :
        candidate.removedHeight (rotated edge) < candidate.removedHeight point :=
      lt_of_not_ge point_le_start
    have point_le_finish : candidate.removedHeight point ≤
        candidate.removedHeight (rotated (finRotate (n + 2) edge)) := by
      by_contra not_point_le_finish
      have finish_lt_point : candidate.removedHeight (rotated (finRotate (n + 2) edge)) <
          candidate.removedHeight point := lt_of_not_ge not_point_le_finish
      have first_difference_pos : 0 < (1 - parameter) *
          (candidate.removedHeight point - candidate.removedHeight (rotated edge)) :=
        mul_pos (sub_pos.mpr parameter_mem.2) (sub_pos.mpr start_lt_point)
      have second_difference_pos : 0 < parameter *
          (candidate.removedHeight point -
            candidate.removedHeight (rotated (finRotate (n + 2) edge))) :=
        mul_pos parameter_mem.1 (sub_pos.mpr finish_lt_point)
      nlinarith
    exact endpoint_impossible (finRotate (n + 2) edge) finish_ne_last point_le_finish
      (openSegment_right_subset_of_mem_openSegment
        (show point ∈ openSegment ℝ (rotated edge)
          (rotated (finRotate (n + 2) edge)) by
            rw [openSegment_eq_image_lineMap]
            exact ⟨parameter, parameter_mem, point_eq⟩))

theorem RemovedTriangleHighestVertexData.vertexRange_disjoint_triangleInterior_of_height_eq_zero
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (height_eq_zero :
      candidate.removedHeight (rotatePolygon polygon shift highest.index) = 0) :
    Disjoint (Set.range (rotatePolygon polygon shift))
      (interior candidate.removedTriangle.closedInterior) := by
  rw [Set.disjoint_left]
  rintro point ⟨index, rfl⟩ point_mem_interior
  have point_minCoord_pos :
      0 < candidate.removedMinCoord (rotatePolygon polygon shift index) :=
    (candidate.mem_removedTriangle_interior_iff_minCoord_pos _).mp point_mem_interior
  have minCoord_le_height :
      candidate.removedMinCoord (rotatePolygon polygon shift index) ≤
        candidate.removedHeight (rotatePolygon polygon shift index) := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have point_height_pos :
      0 < candidate.removedHeight (rotatePolygon polygon shift index) :=
    point_minCoord_pos.trans_le minCoord_le_height
  have index_ne_last : index ≠ Fin.last (n + 1) := by
    intro index_eq_last
    subst index
    have last_not_mem : rotatePolygon polygon shift (Fin.last (n + 1)) ∉
        interior candidate.removedTriangle.closedInterior := by
      rw [← planarTriangle_interior_eq_topologicalInterior]
      change candidate.removedTriangle.points 1 ∉ candidate.removedTriangle.interior
      exact candidate.removedTriangle.point_notMem_interior 1
    exact last_not_mem point_mem_interior
  have point_height_le := highest.maximal index index_ne_last
    (interior_subset point_mem_interior)
  rw [height_eq_zero] at point_height_le
  linarith

theorem RemovedTriangleHighestVertexData.triangleInterior_disjoint_boundary_of_height_eq_zero
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (height_eq_zero :
      candidate.removedHeight (rotatePolygon polygon shift highest.index) = 0) :
    Disjoint (interior candidate.removedTriangle.closedInterior)
      ((rotatePolygon polygon shift).boundary ℝ) := by
  let rotated := rotatePolygon polygon shift
  rw [Set.disjoint_left]
  intro point point_mem_triangleInterior point_mem_boundary
  have point_mem_removedInside :
      point ∈ polygonInside (removedLastTriangle rotated) := by
    rw [← candidate.removedTriangle_toPolygon,
      planarTriangle_polygonInside_eq_interior]
    exact point_mem_triangleInterior
  have point_not_removedBoundary :
      point ∉ (removedLastTriangle rotated).boundary ℝ :=
    point_mem_removedInside.1
  rw [Polygon.boundary, Set.mem_iUnion] at point_mem_boundary
  obtain ⟨edge, point_mem_edge⟩ := point_mem_boundary
  have point_mem_closedSegment :
      point ∈ segment ℝ (rotated edge) (rotated (finRotate (n + 2) edge)) := by
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using point_mem_edge
  have vertexRange_disjoint :=
    highest.vertexRange_disjoint_triangleInterior_of_height_eq_zero height_eq_zero
  have point_ne_start : rotated edge ≠ point := by
    intro start_eq
    apply Set.disjoint_left.mp vertexRange_disjoint ⟨edge, rfl⟩
    rwa [start_eq]
  have point_ne_finish : rotated (finRotate (n + 2) edge) ≠ point := by
    intro finish_eq
    apply Set.disjoint_left.mp vertexRange_disjoint
      ⟨finRotate (n + 2) edge, rfl⟩
    rwa [finish_eq]
  have point_mem_openEdge :
      point ∈ openSegment ℝ (rotated edge) (rotated (finRotate (n + 2) edge)) :=
    mem_openSegment_of_ne_left_right point_ne_start point_ne_finish
      point_mem_closedSegment
  have edge_ne_penultimate : edge ≠ (Fin.last n).castSucc := by
    intro edge_eq
    subst edge
    apply point_not_removedBoundary
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem (0 : Fin 3) (by
      simpa only [removedLastTriangle_edgeSet_zero] using point_mem_edge)
  have edge_ne_last : edge ≠ Fin.last (n + 1) := by
    intro edge_eq
    subst edge
    apply point_not_removedBoundary
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem (1 : Fin 3) (by
      simpa only [removedLastTriangle_edgeSet_one] using point_mem_edge)
  have finish_ne_last : finRotate (n + 2) edge ≠ Fin.last (n + 1) := by
    intro finish_eq_last
    apply edge_ne_penultimate
    apply (finRotate (n + 2)).injective
    rw [finish_eq_last, finRotate_penultimate]
  have point_minCoord_pos : 0 < candidate.removedMinCoord point :=
    (candidate.mem_removedTriangle_interior_iff_minCoord_pos point).mp
      point_mem_triangleInterior
  have minCoord_le_height :
      candidate.removedMinCoord point ≤ candidate.removedHeight point := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have point_height_pos : 0 < candidate.removedHeight point :=
    point_minCoord_pos.trans_le minCoord_le_height
  have endpoint_impossible : ∀ endpoint : Fin (n + 2),
      endpoint ≠ Fin.last (n + 1) →
      candidate.removedHeight point ≤ candidate.removedHeight (rotated endpoint) →
      openSegment ℝ (rotated endpoint) point ⊆
        openSegment ℝ (rotated edge) (rotated (finRotate (n + 2) edge)) → False := by
    intro endpoint endpoint_ne_last point_height_le_endpoint nested_segment
    have endpoint_height_pos : 0 < candidate.removedHeight (rotated endpoint) :=
      point_height_pos.trans_le point_height_le_endpoint
    by_cases endpoint_mem :
        rotated endpoint ∈ candidate.removedTriangle.closedInterior
    · have endpoint_height_le := highest.maximal endpoint endpoint_ne_last endpoint_mem
      rw [height_eq_zero] at endpoint_height_le
      linarith
    · obtain ⟨boundaryPoint, boundaryPoint_mem_segment,
          boundaryPoint_mem_removedBoundary, boundaryPoint_height_pos⟩ :=
        candidate.exists_positiveHeight_removedBoundary_between endpoint_mem
          point_mem_triangleInterior endpoint_height_pos point_height_pos
      have boundaryPoint_mem_openEdge : boundaryPoint ∈ openSegment ℝ
          (rotated edge) (rotated (finRotate (n + 2) edge)) :=
        nested_segment boundaryPoint_mem_segment
      rw [Polygon.boundary, Set.mem_iUnion] at boundaryPoint_mem_removedBoundary
      obtain ⟨removedEdge, boundaryPoint_mem_removedEdge⟩ :=
        boundaryPoint_mem_removedBoundary
      fin_cases removedEdge
      · have boundaryPoint_mem_incident :
            boundaryPoint ∈ rotated.edgeSet ℝ (Fin.last n).castSucc := by
          change boundaryPoint ∈
            (removedLastTriangle rotated).edgeSet ℝ 0 at boundaryPoint_mem_removedEdge
          rw [removedLastTriangle_edgeSet_zero] at boundaryPoint_mem_removedEdge
          exact boundaryPoint_mem_removedEdge
        have incident_eq := ((simple.rotate shift).mem_edgeSet_iff_of_mem_openSegment
          boundaryPoint_mem_openEdge).mp boundaryPoint_mem_incident
        exact edge_ne_penultimate incident_eq.symm
      · have boundaryPoint_mem_incident :
            boundaryPoint ∈ rotated.edgeSet ℝ (Fin.last (n + 1)) := by
          change boundaryPoint ∈
            (removedLastTriangle rotated).edgeSet ℝ 1 at boundaryPoint_mem_removedEdge
          rw [removedLastTriangle_edgeSet_one] at boundaryPoint_mem_removedEdge
          exact boundaryPoint_mem_removedEdge
        have incident_eq := ((simple.rotate shift).mem_edgeSet_iff_of_mem_openSegment
          boundaryPoint_mem_openEdge).mp boundaryPoint_mem_incident
        exact edge_ne_last incident_eq.symm
      · have boundaryPoint_mem_diagonal : boundaryPoint ∈ affineSegment ℝ
            (rotated (Fin.last n).castSucc) (rotated 0) := by
          change boundaryPoint ∈
            (removedLastTriangle rotated).edgeSet ℝ 2 at boundaryPoint_mem_removedEdge
          rw [removedLastTriangle_edgeSet_two, dropLast_edgeSet_last]
            at boundaryPoint_mem_removedEdge
          exact boundaryPoint_mem_removedEdge
        have boundaryPoint_height_zero :=
          candidate.removedHeight_eq_zero_of_mem_diagonal boundaryPoint_mem_diagonal
        linarith
  rw [openSegment_eq_image_lineMap] at point_mem_openEdge
  obtain ⟨parameter, parameter_mem, point_eq⟩ := point_mem_openEdge
  have point_height_eq : candidate.removedHeight point =
      (1 - parameter) * candidate.removedHeight (rotated edge) +
        parameter * candidate.removedHeight (rotated (finRotate (n + 2) edge)) := by
    rw [← point_eq]
    change candidate.removedTriangleBasis.coord 1
        (AffineMap.lineMap (rotated edge) (rotated (finRotate (n + 2) edge)) parameter) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    rfl
  by_cases point_le_start :
      candidate.removedHeight point ≤ candidate.removedHeight (rotated edge)
  · exact endpoint_impossible edge edge_ne_last point_le_start
      (openSegment_left_subset_of_mem_openSegment
        (show point ∈ openSegment ℝ (rotated edge)
          (rotated (finRotate (n + 2) edge)) by
            rw [openSegment_eq_image_lineMap]
            exact ⟨parameter, parameter_mem, point_eq⟩))
  · have start_lt_point :
        candidate.removedHeight (rotated edge) < candidate.removedHeight point :=
      lt_of_not_ge point_le_start
    have point_le_finish : candidate.removedHeight point ≤
        candidate.removedHeight (rotated (finRotate (n + 2) edge)) := by
      by_contra not_point_le_finish
      have finish_lt_point : candidate.removedHeight (rotated (finRotate (n + 2) edge)) <
          candidate.removedHeight point := lt_of_not_ge not_point_le_finish
      have first_difference_pos : 0 < (1 - parameter) *
          (candidate.removedHeight point - candidate.removedHeight (rotated edge)) :=
        mul_pos (sub_pos.mpr parameter_mem.2) (sub_pos.mpr start_lt_point)
      have second_difference_pos : 0 < parameter *
          (candidate.removedHeight point -
            candidate.removedHeight (rotated (finRotate (n + 2) edge))) :=
        mul_pos parameter_mem.1 (sub_pos.mpr finish_lt_point)
      nlinarith
    exact endpoint_impossible (finRotate (n + 2) edge) finish_ne_last point_le_finish
      (openSegment_right_subset_of_mem_openSegment
        (show point ∈ openSegment ℝ (rotated edge)
          (rotated (finRotate (n + 2) edge)) by
            rw [openSegment_eq_image_lineMap]
            exact ⟨parameter, parameter_mem, point_eq⟩))

theorem RotatedExtremeVertexData.exists_triangleInterior_between_openDiagonal_and_positiveHeight
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    {diagonalPoint point : Plane}
    (diagonalPoint_mem : diagonalPoint ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0))
    (point_height_pos : 0 < candidate.removedHeight point) :
    ∃ interiorPoint ∈ openSegment ℝ diagonalPoint point,
      interiorPoint ∈ interior candidate.removedTriangle.closedInterior := by
  let basis := candidate.removedTriangleBasis
  rw [openSegment_eq_image_lineMap] at diagonalPoint_mem
  obtain ⟨diagonalParameter, diagonalParameter_mem, diagonalPoint_eq⟩ :=
    diagonalPoint_mem
  have basis_coord_zero_two : basis.coord 0 (basis 2) = 0 :=
    basis.coord_apply_ne (i := 0) (j := 2) (by omega)
  have basis_coord_two_zero : basis.coord 2 (basis 0) = 0 :=
    basis.coord_apply_ne (i := 2) (j := 0) (by omega)
  have diagonal_coord_zero :
      basis.coord 0 diagonalPoint = 1 - diagonalParameter := by
    rw [← diagonalPoint_eq]
    change basis.coord 0 (AffineMap.lineMap (basis 0) (basis 2) diagonalParameter) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    rw [basis.coord_apply_eq, basis_coord_zero_two]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
  have diagonal_coord_two :
      basis.coord 2 diagonalPoint = diagonalParameter := by
    rw [← diagonalPoint_eq]
    change basis.coord 2 (AffineMap.lineMap (basis 0) (basis 2) diagonalParameter) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    rw [basis_coord_two_zero, basis.coord_apply_eq]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
  have diagonal_coord_zero_pos : 0 < basis.coord 0 diagonalPoint := by
    rw [diagonal_coord_zero]
    linarith [diagonalParameter_mem.2]
  have diagonal_coord_two_pos : 0 < basis.coord 2 diagonalPoint := by
    rw [diagonal_coord_two]
    exact diagonalParameter_mem.1
  let path : ℝ → Plane := AffineMap.lineMap diagonalPoint point
  let goodParameters : Set ℝ :=
    {parameter | 0 < basis.coord 0 (path parameter)} ∩
      {parameter | 0 < basis.coord 2 (path parameter)}
  have goodParameters_isOpen : IsOpen goodParameters := by
    exact (isOpen_lt continuous_const
      ((continuous_barycentric_coord basis 0).comp AffineMap.lineMap_continuous)).inter
      (isOpen_lt continuous_const
        ((continuous_barycentric_coord basis 2).comp AffineMap.lineMap_continuous))
  have zero_mem_goodParameters : (0 : ℝ) ∈ goodParameters := by
    constructor
    · change 0 < basis.coord 0 (path 0)
      simpa only [path, AffineMap.lineMap_apply_zero] using diagonal_coord_zero_pos
    · change 0 < basis.coord 2 (path 0)
      simpa only [path, AffineMap.lineMap_apply_zero] using diagonal_coord_two_pos
  have zero_mem_closure_parameters : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  obtain ⟨parameter, parameter_mem_good, parameter_mem_interval⟩ :=
    mem_closure_iff.mp zero_mem_closure_parameters goodParameters
      goodParameters_isOpen zero_mem_goodParameters
  let interiorPoint := path parameter
  have interiorPoint_mem_segment :
      interiorPoint ∈ openSegment ℝ diagonalPoint point := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨parameter, parameter_mem_interval, rfl⟩
  have diagonal_height_zero : candidate.removedHeight diagonalPoint = 0 := by
    apply candidate.removedHeight_eq_zero_of_mem_diagonal
    rw [affineSegment_eq_segment]
    exact openSegment_subset_segment ℝ _ _ (by
      rw [openSegment_eq_image_lineMap]
      exact ⟨diagonalParameter, diagonalParameter_mem, diagonalPoint_eq⟩)
  have interiorPoint_mem_triangle :
      interiorPoint ∈ interior candidate.removedTriangle.closedInterior := by
    rw [← candidate.removedTriangle.convexHull_eq_closedInterior]
    change interiorPoint ∈ interior (convexHull ℝ (Set.range basis))
    rw [basis.interior_convexHull]
    intro coordinate
    fin_cases coordinate
    · exact parameter_mem_good.1
    · change 0 < basis.coord 1 (AffineMap.lineMap diagonalPoint point parameter)
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      change 0 < (1 - parameter) * candidate.removedHeight diagonalPoint +
        parameter * candidate.removedHeight point
      rw [diagonal_height_zero]
      simpa only [mul_zero, zero_add] using
        mul_pos parameter_mem_interval.1 point_height_pos
    · exact parameter_mem_good.2
  exact ⟨interiorPoint, interiorPoint_mem_segment, interiorPoint_mem_triangle⟩

theorem RemovedTriangleHighestVertexData.exists_vertex_mem_openDiagonal_of_mem_boundary
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (two_le : 2 ≤ n)
    (height_eq_zero :
      candidate.removedHeight (rotatePolygon polygon shift highest.index) = 0)
    {diagonalPoint : Plane}
    (diagonalPoint_mem : diagonalPoint ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0))
    (diagonalPoint_mem_boundary :
      diagonalPoint ∈ (rotatePolygon polygon shift).boundary ℝ) :
    ∃ index : Fin (n + 2),
      rotatePolygon polygon shift index ∈ openSegment ℝ
        (rotatePolygon polygon shift (Fin.last n).castSucc)
        (rotatePolygon polygon shift 0) := by
  let rotated := rotatePolygon polygon shift
  let basis := candidate.removedTriangleBasis
  let penultimate : Fin (n + 2) := (Fin.last n).castSucc
  let last : Fin (n + 2) := Fin.last (n + 1)
  have basis_zero : basis 0 = rotated penultimate := by rfl
  have basis_two : basis 2 = rotated 0 := by rfl
  by_cases diagonalPoint_mem_vertexRange : diagonalPoint ∈ Set.range rotated
  · obtain ⟨index, rfl⟩ := diagonalPoint_mem_vertexRange
    exact ⟨index, diagonalPoint_mem⟩
  rw [Polygon.boundary, Set.mem_iUnion] at diagonalPoint_mem_boundary
  obtain ⟨edge, diagonalPoint_mem_edge⟩ := diagonalPoint_mem_boundary
  have diagonalPoint_mem_closedEdge : diagonalPoint ∈
      segment ℝ (rotated edge) (rotated (finRotate (n + 2) edge)) := by
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using diagonalPoint_mem_edge
  have diagonalPoint_ne_start : rotated edge ≠ diagonalPoint := by
    intro point_eq
    apply diagonalPoint_mem_vertexRange
    exact ⟨edge, point_eq⟩
  have diagonalPoint_ne_finish :
      rotated (finRotate (n + 2) edge) ≠ diagonalPoint := by
    intro point_eq
    apply diagonalPoint_mem_vertexRange
    exact ⟨finRotate (n + 2) edge, point_eq⟩
  have diagonalPoint_mem_openEdge : diagonalPoint ∈
      openSegment ℝ (rotated edge) (rotated (finRotate (n + 2) edge)) :=
    mem_openSegment_of_ne_left_right diagonalPoint_ne_start diagonalPoint_ne_finish
      diagonalPoint_mem_closedEdge
  have triangleInterior_disjoint_boundary :=
    highest.triangleInterior_disjoint_boundary_of_height_eq_zero simple height_eq_zero
  have start_height_nonpos : candidate.removedHeight (rotated edge) ≤ 0 := by
    apply le_of_not_gt
    intro start_height_pos
    obtain ⟨interiorPoint, interiorPoint_mem_segment,
        interiorPoint_mem_triangle⟩ :=
      candidate.exists_triangleInterior_between_openDiagonal_and_positiveHeight
        diagonalPoint_mem start_height_pos
    apply Set.disjoint_left.mp triangleInterior_disjoint_boundary
      interiorPoint_mem_triangle
    rw [Polygon.boundary]
    apply Set.mem_iUnion_of_mem edge
    rw [Polygon.edgeSet, affineSegment_eq_segment]
    apply openSegment_subset_segment ℝ _ _
    apply openSegment_left_subset_of_mem_openSegment diagonalPoint_mem_openEdge
    rwa [openSegment_symm ℝ]
  have finish_height_nonpos :
      candidate.removedHeight (rotated (finRotate (n + 2) edge)) ≤ 0 := by
    apply le_of_not_gt
    intro finish_height_pos
    obtain ⟨interiorPoint, interiorPoint_mem_segment,
        interiorPoint_mem_triangle⟩ :=
      candidate.exists_triangleInterior_between_openDiagonal_and_positiveHeight
        diagonalPoint_mem finish_height_pos
    apply Set.disjoint_left.mp triangleInterior_disjoint_boundary
      interiorPoint_mem_triangle
    rw [Polygon.boundary]
    apply Set.mem_iUnion_of_mem edge
    rw [Polygon.edgeSet, affineSegment_eq_segment]
    apply openSegment_subset_segment ℝ _ _
    apply openSegment_right_subset_of_mem_openSegment diagonalPoint_mem_openEdge
    rwa [openSegment_symm ℝ]
  have diagonalPoint_height_zero : candidate.removedHeight diagonalPoint = 0 := by
    apply candidate.removedHeight_eq_zero_of_mem_diagonal
    rw [affineSegment_eq_segment]
    exact openSegment_subset_segment ℝ _ _ diagonalPoint_mem
  rw [openSegment_eq_image_lineMap] at diagonalPoint_mem_openEdge
  obtain ⟨edgeParameter, edgeParameter_mem, diagonalPoint_edge_eq⟩ :=
    diagonalPoint_mem_openEdge
  have diagonalPoint_height_eq : candidate.removedHeight diagonalPoint =
      (1 - edgeParameter) * candidate.removedHeight (rotated edge) +
        edgeParameter * candidate.removedHeight (rotated (finRotate (n + 2) edge)) := by
    rw [← diagonalPoint_edge_eq]
    change basis.coord 1
        (AffineMap.lineMap (rotated edge) (rotated (finRotate (n + 2) edge))
          edgeParameter) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    rfl
  have start_height_zero : candidate.removedHeight (rotated edge) = 0 := by
    by_contra start_height_ne
    have start_height_neg : candidate.removedHeight (rotated edge) < 0 :=
      lt_of_le_of_ne start_height_nonpos start_height_ne
    have start_term_neg : (1 - edgeParameter) * candidate.removedHeight (rotated edge) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr edgeParameter_mem.2) start_height_neg
    have finish_term_nonpos : edgeParameter *
        candidate.removedHeight (rotated (finRotate (n + 2) edge)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos edgeParameter_mem.1.le finish_height_nonpos
    rw [diagonalPoint_height_zero] at diagonalPoint_height_eq
    linarith
  have finish_height_zero :
      candidate.removedHeight (rotated (finRotate (n + 2) edge)) = 0 := by
    by_contra finish_height_ne
    have finish_height_neg :
        candidate.removedHeight (rotated (finRotate (n + 2) edge)) < 0 :=
      lt_of_le_of_ne finish_height_nonpos finish_height_ne
    have start_term_nonpos : (1 - edgeParameter) *
        candidate.removedHeight (rotated edge) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr edgeParameter_mem.2.le)
        start_height_nonpos
    have finish_term_neg : edgeParameter *
        candidate.removedHeight (rotated (finRotate (n + 2) edge)) < 0 :=
      mul_neg_of_pos_of_neg edgeParameter_mem.1 finish_height_neg
    rw [diagonalPoint_height_zero] at diagonalPoint_height_eq
    linarith
  have mem_openDiagonal_of_height_zero_coord : ∀ {point : Plane},
      candidate.removedHeight point = 0 →
      basis.coord 0 point ∈ Set.Ioo (0 : ℝ) 1 →
      point ∈ openSegment ℝ (rotated penultimate) (rotated 0) := by
    intro point point_height_zero point_coord_mem
    change basis.coord 1 point = 0 at point_height_zero
    have coord_sum : basis.coord 0 point + basis.coord 1 point + basis.coord 2 point = 1 := by
      simpa only [Fin.sum_univ_three] using basis.sum_coord_apply_eq_one point
    have coord_two : basis.coord 2 point = 1 - basis.coord 0 point := by
      linarith
    have reconstruction := basis.linear_combination_coord_eq_self point
    rw [openSegment_eq_image_lineMap]
    refine ⟨1 - basis.coord 0 point,
      ⟨sub_pos.mpr point_coord_mem.2, sub_lt_self 1 point_coord_mem.1⟩, ?_⟩
    change AffineMap.lineMap (basis 0) (basis 2) (1 - basis.coord 0 point) = point
    rw [AffineMap.lineMap_apply_module]
    rw [show 1 - (1 - basis.coord 0 point) = basis.coord 0 point by ring,
      ← coord_two]
    simpa only [Fin.sum_univ_three, point_height_zero, zero_smul, add_zero]
      using reconstruction
  by_cases start_mem_diagonal :
      rotated edge ∈ openSegment ℝ (rotated penultimate) (rotated 0)
  · exact ⟨edge, start_mem_diagonal⟩
  by_cases finish_mem_diagonal : rotated (finRotate (n + 2) edge) ∈
      openSegment ℝ (rotated penultimate) (rotated 0)
  · exact ⟨finRotate (n + 2) edge, finish_mem_diagonal⟩
  have start_coord_not_mem :
      basis.coord 0 (rotated edge) ∉ Set.Ioo (0 : ℝ) 1 := by
    intro start_coord_mem
    exact start_mem_diagonal
      (mem_openDiagonal_of_height_zero_coord start_height_zero start_coord_mem)
  have finish_coord_not_mem : basis.coord 0 (rotated (finRotate (n + 2) edge)) ∉
      Set.Ioo (0 : ℝ) 1 := by
    intro finish_coord_mem
    exact finish_mem_diagonal
      (mem_openDiagonal_of_height_zero_coord finish_height_zero finish_coord_mem)
  rw [openSegment_eq_image_lineMap] at diagonalPoint_mem
  obtain ⟨diagonalParameter, diagonalParameter_mem, diagonalPoint_diagonal_eq⟩ :=
    diagonalPoint_mem
  have basis_coord_zero_two : basis.coord 0 (basis 2) = 0 :=
    basis.coord_apply_ne (i := 0) (j := 2) (by omega)
  have diagonalPoint_coord_zero :
      basis.coord 0 diagonalPoint = 1 - diagonalParameter := by
    rw [← diagonalPoint_diagonal_eq]
    change basis.coord 0 (AffineMap.lineMap (basis 0) (basis 2) diagonalParameter) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      basis.coord_apply_eq, basis_coord_zero_two]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
  have diagonalPoint_coord_mem : basis.coord 0 diagonalPoint ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [diagonalPoint_coord_zero]
    constructor <;> linarith [diagonalParameter_mem.1, diagonalParameter_mem.2]
  have diagonalPoint_coord_eq : basis.coord 0 diagonalPoint =
      (1 - edgeParameter) * basis.coord 0 (rotated edge) +
        edgeParameter * basis.coord 0 (rotated (finRotate (n + 2) edge)) := by
    rw [← diagonalPoint_edge_eq, AffineMap.apply_lineMap,
      AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
  have start_coord_cases : basis.coord 0 (rotated edge) ≤ 0 ∨
      1 ≤ basis.coord 0 (rotated edge) := by
    by_cases start_coord_pos : 0 < basis.coord 0 (rotated edge)
    · exact Or.inr (le_of_not_gt fun start_coord_lt_one ↦
        start_coord_not_mem ⟨start_coord_pos, start_coord_lt_one⟩)
    · exact Or.inl (le_of_not_gt start_coord_pos)
  have finish_coord_cases : basis.coord 0 (rotated (finRotate (n + 2) edge)) ≤ 0 ∨
      1 ≤ basis.coord 0 (rotated (finRotate (n + 2) edge)) := by
    by_cases finish_coord_pos : 0 < basis.coord 0 (rotated (finRotate (n + 2) edge))
    · exact Or.inr (le_of_not_gt fun finish_coord_lt_one ↦
        finish_coord_not_mem ⟨finish_coord_pos, finish_coord_lt_one⟩)
    · exact Or.inl (le_of_not_gt finish_coord_pos)
  rcases start_coord_cases with start_coord_low | start_coord_high
  · rcases finish_coord_cases with finish_coord_low | finish_coord_high
    · have start_term_nonpos : (1 - edgeParameter) * basis.coord 0 (rotated edge) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr edgeParameter_mem.2.le)
          start_coord_low
      have finish_term_nonpos : edgeParameter *
          basis.coord 0 (rotated (finRotate (n + 2) edge)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos edgeParameter_mem.1.le finish_coord_low
      linarith [diagonalPoint_coord_mem.1]
    · have edge_contains_coord (target : ℝ)
          (start_le : basis.coord 0 (rotated edge) ≤ target)
          (target_le : target ≤ basis.coord 0 (rotated (finRotate (n + 2) edge))) :
          ∃ parameter ∈ Set.Icc (0 : ℝ) 1,
            basis.coord 0 (AffineMap.lineMap (rotated edge)
              (rotated (finRotate (n + 2) edge)) parameter) = target := by
        let coordPath : ℝ → ℝ := fun parameter ↦ basis.coord 0
          (AffineMap.lineMap (rotated edge) (rotated (finRotate (n + 2) edge)) parameter)
        have target_mem : target ∈ Set.Icc (coordPath 0) (coordPath 1) := by
          simpa only [coordPath, AffineMap.lineMap_apply_zero,
            AffineMap.lineMap_apply_one] using ⟨start_le, target_le⟩
        exact intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
          ((continuous_barycentric_coord basis 0).comp
            AffineMap.lineMap_continuous).continuousOn target_mem
      obtain ⟨zeroParameter, zeroParameter_mem, zeroCoord⟩ :=
        edge_contains_coord 0 start_coord_low (by linarith)
      obtain ⟨oneParameter, oneParameter_mem, oneCoord⟩ :=
        edge_contains_coord 1 (by linarith) finish_coord_high
      have path_height_zero (parameter : ℝ) : candidate.removedHeight
          (AffineMap.lineMap (rotated edge) (rotated (finRotate (n + 2) edge)) parameter) = 0 := by
        change basis.coord 1
          (AffineMap.lineMap (rotated edge) (rotated (finRotate (n + 2) edge)) parameter) = 0
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
        change (1 - parameter) * candidate.removedHeight (rotated edge) +
          parameter * candidate.removedHeight (rotated (finRotate (n + 2) edge)) = 0
        rw [start_height_zero, finish_height_zero]
        ring
      have eq_basis_two_of_height_coord_zero (point : Plane)
          (point_height_zero : candidate.removedHeight point = 0)
          (point_coord_zero : basis.coord 0 point = 0) : point = basis 2 := by
        change basis.coord 1 point = 0 at point_height_zero
        have coord_sum : basis.coord 0 point + basis.coord 1 point + basis.coord 2 point = 1 := by
          simpa only [Fin.sum_univ_three] using basis.sum_coord_apply_eq_one point
        have coord_two : basis.coord 2 point = 1 := by linarith
        have reconstruction := basis.linear_combination_coord_eq_self point
        simp only [Fin.sum_univ_three, point_coord_zero, point_height_zero, coord_two,
          zero_smul, one_smul, zero_add] at reconstruction
        exact reconstruction.symm
      have eq_basis_zero_of_height_coord_one (point : Plane)
          (point_height_zero : candidate.removedHeight point = 0)
          (point_coord_one : basis.coord 0 point = 1) : point = basis 0 := by
        change basis.coord 1 point = 0 at point_height_zero
        have coord_sum : basis.coord 0 point + basis.coord 1 point + basis.coord 2 point = 1 := by
          simpa only [Fin.sum_univ_three] using basis.sum_coord_apply_eq_one point
        have coord_two : basis.coord 2 point = 0 := by linarith
        have reconstruction := basis.linear_combination_coord_eq_self point
        simp only [Fin.sum_univ_three, point_coord_one, point_height_zero, coord_two,
          zero_smul, one_smul, add_zero] at reconstruction
        exact reconstruction.symm
      have zeroPoint_eq :
          AffineMap.lineMap (rotated edge) (rotated (finRotate (n + 2) edge))
            zeroParameter = basis 2 :=
        eq_basis_two_of_height_coord_zero _ (path_height_zero _) zeroCoord
      have onePoint_eq :
          AffineMap.lineMap (rotated edge) (rotated (finRotate (n + 2) edge))
            oneParameter = basis 0 :=
        eq_basis_zero_of_height_coord_one _ (path_height_zero _) oneCoord
      have zero_vertex_mem_edge : rotated 0 ∈ rotated.edgeSet ℝ edge := by
        rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image_lineMap]
        exact ⟨zeroParameter, zeroParameter_mem, zeroPoint_eq.trans basis_two⟩
      have penultimate_vertex_mem_edge : rotated penultimate ∈ rotated.edgeSet ℝ edge := by
        rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image_lineMap]
        exact ⟨oneParameter, oneParameter_mem, onePoint_eq.trans basis_zero⟩
      have zero_incidence := ((simple.rotate shift).vertex_mem_edgeSet_iff 0 edge).mp
        zero_vertex_mem_edge
      have penultimate_incidence :=
        ((simple.rotate shift).vertex_mem_edgeSet_iff penultimate edge).mp
          penultimate_vertex_mem_edge
      rcases zero_incidence with zero_eq_edge | rotate_edge_eq_zero <;>
        rcases penultimate_incidence with penultimate_eq_edge | rotate_edge_eq_penultimate
      · have values_eq := congrArg Fin.val (penultimate_eq_edge.trans zero_eq_edge.symm)
        simp only [penultimate, Fin.val_last, Fin.val_castSucc, Fin.val_zero] at values_eq
        omega
      · subst edge
        have rotate_zero : finRotate (n + 2) (0 : Fin (n + 2)) =
            (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : Fin (n + 2)) :=
          finRotate_of_lt (Nat.zero_lt_succ n)
        rw [rotate_zero] at rotate_edge_eq_penultimate
        have values_eq := congrArg Fin.val rotate_edge_eq_penultimate
        simp only [penultimate, Fin.val_last, Fin.val_castSucc] at values_eq
        omega
      · subst edge
        rw [finRotate_penultimate] at rotate_edge_eq_zero
        have values_eq := congrArg Fin.val rotate_edge_eq_zero
        simp only [Fin.val_last, Fin.val_zero] at values_eq
        omega
      · have indices_eq := rotate_edge_eq_zero.symm.trans rotate_edge_eq_penultimate
        have values_eq := congrArg Fin.val indices_eq
        simp only [penultimate, Fin.val_last, Fin.val_castSucc, Fin.val_zero] at values_eq
        omega
  · rcases finish_coord_cases with finish_coord_low | finish_coord_high
    · have edge_contains_coord (target : ℝ)
          (finish_le : basis.coord 0 (rotated (finRotate (n + 2) edge)) ≤ target)
          (target_le : target ≤ basis.coord 0 (rotated edge)) :
          ∃ parameter ∈ Set.Icc (0 : ℝ) 1,
            basis.coord 0 (AffineMap.lineMap (rotated (finRotate (n + 2) edge))
              (rotated edge) parameter) = target := by
        let coordPath : ℝ → ℝ := fun parameter ↦ basis.coord 0
          (AffineMap.lineMap (rotated (finRotate (n + 2) edge)) (rotated edge) parameter)
        have target_mem : target ∈ Set.Icc (coordPath 0) (coordPath 1) := by
          simpa only [coordPath, AffineMap.lineMap_apply_zero,
            AffineMap.lineMap_apply_one] using ⟨finish_le, target_le⟩
        exact intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
          ((continuous_barycentric_coord basis 0).comp
            AffineMap.lineMap_continuous).continuousOn target_mem
      obtain ⟨zeroParameter, zeroParameter_mem, zeroCoord⟩ :=
        edge_contains_coord 0 finish_coord_low (by linarith)
      obtain ⟨oneParameter, oneParameter_mem, oneCoord⟩ :=
        edge_contains_coord 1 (by linarith) start_coord_high
      have path_height_zero (parameter : ℝ) : candidate.removedHeight
          (AffineMap.lineMap (rotated (finRotate (n + 2) edge)) (rotated edge) parameter) = 0 := by
        change basis.coord 1
          (AffineMap.lineMap (rotated (finRotate (n + 2) edge)) (rotated edge) parameter) = 0
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
        change (1 - parameter) * candidate.removedHeight (rotated (finRotate (n + 2) edge)) +
          parameter * candidate.removedHeight (rotated edge) = 0
        rw [start_height_zero, finish_height_zero]
        ring
      have eq_basis_two_of_height_coord_zero (point : Plane)
          (point_height_zero : candidate.removedHeight point = 0)
          (point_coord_zero : basis.coord 0 point = 0) : point = basis 2 := by
        change basis.coord 1 point = 0 at point_height_zero
        have coord_sum : basis.coord 0 point + basis.coord 1 point + basis.coord 2 point = 1 := by
          simpa only [Fin.sum_univ_three] using basis.sum_coord_apply_eq_one point
        have coord_two : basis.coord 2 point = 1 := by linarith
        have reconstruction := basis.linear_combination_coord_eq_self point
        simp only [Fin.sum_univ_three, point_coord_zero, point_height_zero, coord_two,
          zero_smul, one_smul, zero_add] at reconstruction
        exact reconstruction.symm
      have eq_basis_zero_of_height_coord_one (point : Plane)
          (point_height_zero : candidate.removedHeight point = 0)
          (point_coord_one : basis.coord 0 point = 1) : point = basis 0 := by
        change basis.coord 1 point = 0 at point_height_zero
        have coord_sum : basis.coord 0 point + basis.coord 1 point + basis.coord 2 point = 1 := by
          simpa only [Fin.sum_univ_three] using basis.sum_coord_apply_eq_one point
        have coord_two : basis.coord 2 point = 0 := by linarith
        have reconstruction := basis.linear_combination_coord_eq_self point
        simp only [Fin.sum_univ_three, point_coord_one, point_height_zero, coord_two,
          zero_smul, one_smul, add_zero] at reconstruction
        exact reconstruction.symm
      have zeroPoint_eq : AffineMap.lineMap (rotated (finRotate (n + 2) edge))
          (rotated edge) zeroParameter = basis 2 :=
        eq_basis_two_of_height_coord_zero _ (path_height_zero _) zeroCoord
      have onePoint_eq : AffineMap.lineMap (rotated (finRotate (n + 2) edge))
          (rotated edge) oneParameter = basis 0 :=
        eq_basis_zero_of_height_coord_one _ (path_height_zero _) oneCoord
      have zero_vertex_mem_edge : rotated 0 ∈ rotated.edgeSet ℝ edge := by
        rw [Polygon.edgeSet, affineSegment_eq_segment, segment_symm ℝ,
          segment_eq_image_lineMap]
        exact ⟨zeroParameter, zeroParameter_mem, zeroPoint_eq.trans basis_two⟩
      have penultimate_vertex_mem_edge : rotated penultimate ∈ rotated.edgeSet ℝ edge := by
        rw [Polygon.edgeSet, affineSegment_eq_segment, segment_symm ℝ,
          segment_eq_image_lineMap]
        exact ⟨oneParameter, oneParameter_mem, onePoint_eq.trans basis_zero⟩
      have zero_incidence := ((simple.rotate shift).vertex_mem_edgeSet_iff 0 edge).mp
        zero_vertex_mem_edge
      have penultimate_incidence :=
        ((simple.rotate shift).vertex_mem_edgeSet_iff penultimate edge).mp
          penultimate_vertex_mem_edge
      rcases zero_incidence with zero_eq_edge | rotate_edge_eq_zero <;>
        rcases penultimate_incidence with penultimate_eq_edge | rotate_edge_eq_penultimate
      · have values_eq := congrArg Fin.val (penultimate_eq_edge.trans zero_eq_edge.symm)
        simp only [penultimate, Fin.val_last, Fin.val_castSucc, Fin.val_zero] at values_eq
        omega
      · subst edge
        have rotate_zero : finRotate (n + 2) (0 : Fin (n + 2)) =
            (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : Fin (n + 2)) :=
          finRotate_of_lt (Nat.zero_lt_succ n)
        rw [rotate_zero] at rotate_edge_eq_penultimate
        have values_eq := congrArg Fin.val rotate_edge_eq_penultimate
        simp only [penultimate, Fin.val_last, Fin.val_castSucc] at values_eq
        omega
      · subst edge
        rw [finRotate_penultimate] at rotate_edge_eq_zero
        have values_eq := congrArg Fin.val rotate_edge_eq_zero
        simp only [Fin.val_last, Fin.val_zero] at values_eq
        omega
      · have indices_eq := rotate_edge_eq_zero.symm.trans rotate_edge_eq_penultimate
        have values_eq := congrArg Fin.val indices_eq
        simp only [penultimate, Fin.val_last, Fin.val_castSucc, Fin.val_zero] at values_eq
        omega
    · have start_term_ge : 1 ≤
          (1 - edgeParameter) * basis.coord 0 (rotated edge) + edgeParameter := by
        nlinarith [mul_nonneg (sub_nonneg.mpr edgeParameter_mem.2.le)
          (sub_nonneg.mpr start_coord_high)]
      have finish_term_ge : edgeParameter ≤ edgeParameter *
          basis.coord 0 (rotated (finRotate (n + 2) edge)) := by
        nlinarith [mul_nonneg edgeParameter_mem.1.le
          (sub_nonneg.mpr finish_coord_high)]
      linarith [diagonalPoint_coord_mem.2]

theorem RemovedTriangleHighestVertexData.exists_visibleZeroHeightBlocker_of_vertex_mem_openDiagonal
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (height_eq_zero :
      candidate.removedHeight (rotatePolygon polygon shift highest.index) = 0)
    {index : Fin (n + 2)}
    (index_mem_diagonal : rotatePolygon polygon shift index ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0)) :
    ∃ blocker : RemovedTriangleHighestVertexData candidate,
      rotatePolygon polygon shift blocker.index ∈ openSegment ℝ
          (rotatePolygon polygon shift (Fin.last n).castSucc)
          (rotatePolygon polygon shift 0) ∧
        candidate.removedHeight (rotatePolygon polygon shift blocker.index) = 0 ∧
          Disjoint
            (openSegment ℝ
              (rotatePolygon polygon shift (Fin.last (n + 1)))
              (rotatePolygon polygon shift blocker.index))
            ((rotatePolygon polygon shift).boundary ℝ) := by
  let rotated := rotatePolygon polygon shift
  let basis := candidate.removedTriangleBasis
  have index_height_zero : candidate.removedHeight (rotated index) = 0 := by
    apply candidate.removedHeight_eq_zero_of_mem_diagonal
    rw [affineSegment_eq_segment]
    exact openSegment_subset_segment ℝ _ _ index_mem_diagonal
  have index_ne_last : index ≠ Fin.last (n + 1) := by
    intro index_eq_last
    subst index
    rw [candidate.removedHeight_last] at index_height_zero
    norm_num at index_height_zero
  have index_mem_closed : rotated index ∈ candidate.removedTriangle.closedInterior := by
    apply (planarTriangle_closedInterior_isConvex candidate.removedTriangle).segment_subset
        (candidate.removedTriangle.point_mem_closedInterior 0)
        (candidate.removedTriangle.point_mem_closedInterior 2)
    change rotated index ∈ segment ℝ (rotated (Fin.last n).castSucc) (rotated 0)
    exact openSegment_subset_segment ℝ _ _ index_mem_diagonal
  let blocker : RemovedTriangleHighestVertexData candidate := {
    index := index
    index_ne_last := index_ne_last
    index_mem := index_mem_closed
    height_nonneg := index_height_zero.ge
    height_lt_one := by rw [index_height_zero]; norm_num
    maximal := fun other other_ne_last other_mem ↦ by
      have other_height_le := highest.maximal other other_ne_last other_mem
      rw [height_eq_zero] at other_height_le
      change candidate.removedHeight (rotated other) ≤
        candidate.removedHeight (rotated index)
      rw [index_height_zero]
      exact other_height_le }
  have blocker_index : blocker.index = index := rfl
  have segment_subset :
      openSegment ℝ (rotated (Fin.last (n + 1))) (rotated blocker.index) ⊆
        interior candidate.removedTriangle.closedInterior := by
    rw [blocker_index]
    rw [openSegment_eq_image_lineMap] at index_mem_diagonal
    obtain ⟨diagonalParameter, diagonalParameter_mem, index_eq⟩ := index_mem_diagonal
    have basis_coord_zero_two : basis.coord 0 (basis 2) = 0 :=
      basis.coord_apply_ne (i := 0) (j := 2) (by omega)
    have basis_coord_one_zero : basis.coord 1 (basis 0) = 0 :=
      basis.coord_apply_ne (i := 1) (j := 0) (by omega)
    have basis_coord_one_two : basis.coord 1 (basis 2) = 0 :=
      basis.coord_apply_ne (i := 1) (j := 2) (by omega)
    have basis_coord_two_zero : basis.coord 2 (basis 0) = 0 :=
      basis.coord_apply_ne (i := 2) (j := 0) (by omega)
    have index_coord_zero : basis.coord 0 (rotated index) = 1 - diagonalParameter := by
      rw [← index_eq]
      change basis.coord 0 (AffineMap.lineMap (basis 0) (basis 2) diagonalParameter) = _
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        basis.coord_apply_eq, basis_coord_zero_two]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
    have index_coord_one : basis.coord 1 (rotated index) = 0 := by
      rw [← index_eq]
      change basis.coord 1 (AffineMap.lineMap (basis 0) (basis 2) diagonalParameter) = _
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        basis_coord_one_zero, basis_coord_one_two]
      simp only [smul_eq_mul, mul_zero, add_zero]
    have index_coord_two : basis.coord 2 (rotated index) = diagonalParameter := by
      rw [← index_eq]
      change basis.coord 2 (AffineMap.lineMap (basis 0) (basis 2) diagonalParameter) = _
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        basis_coord_two_zero, basis.coord_apply_eq]
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
    intro point point_mem_segment
    rw [openSegment_eq_image_lineMap] at point_mem_segment
    obtain ⟨segmentParameter, segmentParameter_mem, point_eq⟩ := point_mem_segment
    rw [← candidate.removedTriangle.convexHull_eq_closedInterior]
    change point ∈ interior (convexHull ℝ (Set.range basis))
    rw [basis.interior_convexHull]
    intro coordinate
    rw [← point_eq]
    fin_cases coordinate
    · change 0 < basis.coord 0
        (AffineMap.lineMap (basis 1) (rotated index) segmentParameter)
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        basis.coord_apply_ne (i := 0) (j := 1) (by omega), index_coord_zero]
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact mul_pos segmentParameter_mem.1
        (sub_pos.mpr diagonalParameter_mem.2)
    · change 0 < basis.coord 1
        (AffineMap.lineMap (basis 1) (rotated index) segmentParameter)
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        basis.coord_apply_eq, index_coord_one]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
      exact sub_pos.mpr segmentParameter_mem.2
    · change 0 < basis.coord 2
        (AffineMap.lineMap (basis 1) (rotated index) segmentParameter)
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        basis.coord_apply_ne (i := 2) (j := 1) (by omega), index_coord_two]
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact mul_pos segmentParameter_mem.1 diagonalParameter_mem.1
  refine ⟨blocker, ?_, ?_, ?_⟩
  · simpa only [blocker_index] using index_mem_diagonal
  · simpa only [blocker_index] using index_height_zero
  · exact blocker.openSegment_disjoint_boundary_of_subset_triangleInterior
      simple segment_subset

theorem RemovedTriangleHighestVertexData.openDiagonal_disjoint_boundary_or_exists_visibleZeroHeightBlocker
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (highest : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (two_le : 2 ≤ n)
    (height_eq_zero :
      candidate.removedHeight (rotatePolygon polygon shift highest.index) = 0) :
    Disjoint
        (openSegment ℝ
          (rotatePolygon polygon shift (Fin.last n).castSucc)
          (rotatePolygon polygon shift 0))
        ((rotatePolygon polygon shift).boundary ℝ) ∨
      ∃ blocker : RemovedTriangleHighestVertexData candidate,
        rotatePolygon polygon shift blocker.index ∈ openSegment ℝ
            (rotatePolygon polygon shift (Fin.last n).castSucc)
            (rotatePolygon polygon shift 0) ∧
          candidate.removedHeight (rotatePolygon polygon shift blocker.index) = 0 ∧
            Disjoint
              (openSegment ℝ
                (rotatePolygon polygon shift (Fin.last (n + 1)))
                (rotatePolygon polygon shift blocker.index))
              ((rotatePolygon polygon shift).boundary ℝ) := by
  by_cases diagonal_disjoint : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last n).castSucc)
        (rotatePolygon polygon shift 0))
      ((rotatePolygon polygon shift).boundary ℝ)
  · exact Or.inl diagonal_disjoint
  · obtain ⟨diagonalPoint, diagonalPoint_mem, diagonalPoint_mem_boundary⟩ :=
      Set.not_disjoint_iff.mp diagonal_disjoint
    obtain ⟨index, index_mem_diagonal⟩ :=
      highest.exists_vertex_mem_openDiagonal_of_mem_boundary simple two_le height_eq_zero
        diagonalPoint_mem diagonalPoint_mem_boundary
    exact Or.inr
      (highest.exists_visibleZeroHeightBlocker_of_vertex_mem_openDiagonal
        simple height_eq_zero index_mem_diagonal)

theorem RotatedExtremeVertexData.openDiagonal_disjoint_boundary_or_exists_visibleBlocker
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon)
    (two_le : 2 ≤ n) :
    Disjoint
        (openSegment ℝ
          (rotatePolygon polygon shift (Fin.last n).castSucc)
          (rotatePolygon polygon shift 0))
        ((rotatePolygon polygon shift).boundary ℝ) ∨
      ∃ blocker : RemovedTriangleHighestVertexData candidate,
        Disjoint
          (openSegment ℝ
            (rotatePolygon polygon shift (Fin.last (n + 1)))
            (rotatePolygon polygon shift blocker.index))
          ((rotatePolygon polygon shift).boundary ℝ) := by
  obtain ⟨highest⟩ := candidate.exists_removedTriangleHighestVertexData simple
  by_cases height_eq_zero :
      candidate.removedHeight (rotatePolygon polygon shift highest.index) = 0
  · rcases highest.openDiagonal_disjoint_boundary_or_exists_visibleZeroHeightBlocker
      simple two_le height_eq_zero with diagonal_disjoint | ⟨blocker, _, _, blocker_visible⟩
    · exact Or.inl diagonal_disjoint
    · exact Or.inr ⟨blocker, blocker_visible⟩
  · have height_pos :
        0 < candidate.removedHeight (rotatePolygon polygon shift highest.index) :=
      lt_of_le_of_ne highest.height_nonneg (Ne.symm height_eq_zero)
    exact Or.inr ⟨highest, highest.openSegment_disjoint_boundary simple height_pos⟩

theorem RotatedExtremeVertexData.dropLastDiagonalData_or_exists_visibleBlocker
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon)
    (two_le : 2 ≤ n) :
    Nonempty (DropLastDiagonalData (rotatePolygon polygon shift)) ∨
      ∃ blocker : RemovedTriangleHighestVertexData candidate,
        Disjoint
          (openSegment ℝ
            (rotatePolygon polygon shift (Fin.last (n + 1)))
            (rotatePolygon polygon shift blocker.index))
          ((rotatePolygon polygon shift).boundary ℝ) := by
  rcases candidate.openDiagonal_disjoint_boundary_or_exists_visibleBlocker
      simple two_le with diagonal_disjoint | ⟨blocker, blocker_visible⟩
  · exact Or.inl ⟨(simple.rotate shift)
      |>.dropLastDiagonalData_of_openSegment_disjoint_boundary two_le diagonal_disjoint⟩
  · exact Or.inr ⟨blocker, blocker_visible⟩

theorem RotatedExtremeVertexData.emptyInteriorVertices_or_exists_visibleBlocker {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon) :
    Disjoint (Set.range (rotatePolygon polygon shift))
        (interior candidate.removedTriangle.closedInterior) ∨
      ∃ highest : RemovedTriangleHighestVertexData candidate,
        0 < candidate.removedHeight (rotatePolygon polygon shift highest.index) ∧
          Disjoint
            (openSegment ℝ
              (rotatePolygon polygon shift (Fin.last (n + 1)))
              (rotatePolygon polygon shift highest.index))
            ((rotatePolygon polygon shift).boundary ℝ) := by
  obtain ⟨highest⟩ := candidate.exists_removedTriangleHighestVertexData simple
  by_cases height_eq_zero :
      candidate.removedHeight (rotatePolygon polygon shift highest.index) = 0
  · exact Or.inl
      (highest.vertexRange_disjoint_triangleInterior_of_height_eq_zero height_eq_zero)
  · have height_pos :
        0 < candidate.removedHeight (rotatePolygon polygon shift highest.index) :=
      lt_of_le_of_ne highest.height_nonneg (Ne.symm height_eq_zero)
    exact Or.inr ⟨highest, height_pos,
      highest.openSegment_disjoint_boundary simple height_pos⟩

theorem RotatedExtremeVertexData.emptyInteriorBoundary_or_exists_visibleBlocker {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon) :
    (Disjoint (Set.range (rotatePolygon polygon shift))
        (interior candidate.removedTriangle.closedInterior) ∧
      Disjoint (interior candidate.removedTriangle.closedInterior)
        ((rotatePolygon polygon shift).boundary ℝ)) ∨
      ∃ highest : RemovedTriangleHighestVertexData candidate,
        0 < candidate.removedHeight (rotatePolygon polygon shift highest.index) ∧
          Disjoint
            (openSegment ℝ
              (rotatePolygon polygon shift (Fin.last (n + 1)))
              (rotatePolygon polygon shift highest.index))
            ((rotatePolygon polygon shift).boundary ℝ) := by
  obtain ⟨highest⟩ := candidate.exists_removedTriangleHighestVertexData simple
  by_cases height_eq_zero :
      candidate.removedHeight (rotatePolygon polygon shift highest.index) = 0
  · exact Or.inl ⟨
      highest.vertexRange_disjoint_triangleInterior_of_height_eq_zero height_eq_zero,
      highest.triangleInterior_disjoint_boundary_of_height_eq_zero simple height_eq_zero⟩
  · have height_pos :
        0 < candidate.removedHeight (rotatePolygon polygon shift highest.index) :=
      lt_of_le_of_ne highest.height_nonneg (Ne.symm height_eq_zero)
    exact Or.inr ⟨highest, height_pos,
      highest.openSegment_disjoint_boundary simple height_pos⟩

structure StrictSupportingCapData {n : ℕ} (polygon : Polygon Plane (n + 2))
    (shift : Fin (n + 2)) where
  support : Plane →L[ℝ] ℝ
  threshold : ℝ
  other_below : ∀ index : Fin (n + 2), index ≠ Fin.last (n + 1) →
    support (rotatePolygon polygon shift index) < threshold
  last_above :
    threshold < support (rotatePolygon polygon shift (Fin.last (n + 1)))

def StrictSupportingCapData.upperCap {n : ℕ} {polygon : Polygon Plane (n + 2)}
    {shift : Fin (n + 2)} (cap : StrictSupportingCapData polygon shift) : Set Plane :=
  {point | cap.threshold < cap.support point}

theorem StrictSupportingCapData.upperCap_isOpen {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) : IsOpen cap.upperCap := by
  exact isOpen_lt continuous_const cap.support.continuous

theorem StrictSupportingCapData.upperCap_isConvex {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) : Convex ℝ cap.upperCap := by
  exact convex_halfSpace_gt cap.support.toLinearMap.isLinear cap.threshold

theorem StrictSupportingCapData.last_mem_upperCap {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    rotatePolygon polygon shift (Fin.last (n + 1)) ∈ cap.upperCap :=
  cap.last_above

theorem RotatedExtremeVertexData.exists_strictSupportingCapData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon) :
    Nonempty (StrictSupportingCapData polygon shift) := by
  let rotated := rotatePolygon polygon shift
  let last := Fin.last (n + 1)
  let vertices := Set.range rotated
  let otherVertices := vertices \ {rotated last}
  have last_not_convexHull_otherVertices :
      rotated last ∉ convexHull ℝ otherVertices := by
    have last_not_convexHull_hull_remove :
        rotated last ∉ convexHull ℝ (convexHull ℝ vertices \ {rotated last}) :=
      ((convex_convexHull ℝ vertices).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp
        candidate.last_extreme).2
    intro last_mem
    apply last_not_convexHull_hull_remove
    apply convexHull_mono (𝕜 := ℝ) _ last_mem
    rintro point ⟨point_mem_vertices, point_ne_last⟩
    exact ⟨subset_convexHull ℝ vertices point_mem_vertices, point_ne_last⟩
  have otherVertices_finite : otherVertices.Finite :=
    (Set.finite_range rotated).sdiff
  have otherHull_closed : IsClosed (convexHull ℝ otherVertices) :=
    (otherVertices_finite.isCompact_convexHull ℝ).isClosed
  obtain ⟨support, threshold, other_below, last_above⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ otherVertices)
      otherHull_closed last_not_convexHull_otherVertices
  refine ⟨{
    support := support
    threshold := threshold
    other_below := fun index index_ne_last => ?_
    last_above := last_above }⟩
  have rotated_simple : SimplePolygonData rotated := simple.rotate shift
  have vertex_ne_last : rotated index ≠ rotated last :=
    rotated_simple.vertices_injective.ne index_ne_last
  have vertex_mem_otherVertices : rotated index ∈ otherVertices :=
    ⟨⟨index, rfl⟩, by simpa only [Set.mem_singleton_iff]⟩
  exact other_below _ (subset_convexHull ℝ otherVertices vertex_mem_otherVertices)

theorem RotatedExtremeVertexData.exists_strictSupportingFunctional {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon) :
    ∃ support : Plane →L[ℝ] ℝ, ∀ index : Fin (n + 2), index ≠ Fin.last (n + 1) →
      support (rotatePolygon polygon shift index) <
        support (rotatePolygon polygon shift (Fin.last (n + 1))) := by
  obtain ⟨cap⟩ := candidate.exists_strictSupportingCapData simple
  exact ⟨cap.support, fun index index_ne_last =>
    (cap.other_below index index_ne_last).trans cap.last_above⟩

theorem StrictSupportingCapData.upperCap_inter_boundary {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    cap.upperCap ∩ (rotatePolygon polygon shift).boundary ℝ =
      cap.upperCap ∩
        ((rotatePolygon polygon shift).edgeSet ℝ (Fin.last n).castSucc ∪
          (rotatePolygon polygon shift).edgeSet ℝ (Fin.last (n + 1))) := by
  let rotated := rotatePolygon polygon shift
  let penultimate : Fin (n + 2) := (Fin.last n).castSucc
  let last : Fin (n + 2) := Fin.last (n + 1)
  apply Set.Subset.antisymm
  · rintro point ⟨point_mem_cap, point_mem_boundary⟩
    rw [Polygon.boundary, Set.mem_iUnion] at point_mem_boundary
    obtain ⟨edge, point_mem_edge⟩ := point_mem_boundary
    refine ⟨point_mem_cap, ?_⟩
    by_cases edge_penultimate : edge = penultimate
    · subst edge
      exact Or.inl (by simpa only [penultimate] using point_mem_edge)
    by_cases edge_last : edge = last
    · subst edge
      exact Or.inr (by simpa only [last] using point_mem_edge)
    exfalso
    have rotate_edge_ne_last : finRotate (n + 2) edge ≠ last := by
      intro rotate_edge_eq
      apply edge_penultimate
      exact (finRotate (n + 2)).injective
        (rotate_edge_eq.trans finRotate_penultimate.symm)
    have edge_start_below : cap.support (rotated edge) < cap.threshold :=
      cap.other_below edge edge_last
    have edge_finish_below :
        cap.support (rotated (finRotate (n + 2) edge)) < cap.threshold :=
      cap.other_below (finRotate (n + 2) edge) rotate_edge_ne_last
    have point_mem_segment :
        point ∈ segment ℝ (rotated edge) (rotated (finRotate (n + 2) edge)) := by
      simpa only [Polygon.edgeSet, affineSegment_eq_segment] using point_mem_edge
    have point_below : cap.support point < cap.threshold :=
      (convex_halfSpace_lt cap.support.toLinearMap.isLinear cap.threshold).segment_subset
        edge_start_below edge_finish_below point_mem_segment
    exact (not_lt_of_ge point_mem_cap.le) point_below
  · rintro point ⟨point_mem_cap, point_mem_incident⟩
    refine ⟨point_mem_cap, ?_⟩
    rw [Polygon.boundary]
    rcases point_mem_incident with point_mem_incoming | point_mem_outgoing
    · exact Set.mem_iUnion_of_mem (Fin.last n).castSucc point_mem_incoming
    · exact Set.mem_iUnion_of_mem (Fin.last (n + 1)) point_mem_outgoing

theorem StrictSupportingCapData.upperCap_disjoint_diagonal {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    Disjoint cap.upperCap
      (affineSegment ℝ
        (rotatePolygon polygon shift (Fin.last n).castSucc)
        (rotatePolygon polygon shift 0)) := by
  rw [Set.disjoint_left]
  intro point point_mem_cap point_mem_diagonal
  have penultimate_ne_last :
      (Fin.last n).castSucc ≠ (Fin.last (n + 1) : Fin (n + 2)) :=
    Fin.castSucc_ne_last (Fin.last n)
  have zero_ne_last :
      (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    simp
  have penultimate_below := cap.other_below (Fin.last n).castSucc penultimate_ne_last
  have zero_below := cap.other_below 0 zero_ne_last
  have point_mem_segment :
      point ∈ segment ℝ
        (rotatePolygon polygon shift (Fin.last n).castSucc)
        (rotatePolygon polygon shift 0) := by
    rwa [affineSegment_eq_segment] at point_mem_diagonal
  have point_below : cap.support point < cap.threshold :=
    (convex_halfSpace_lt cap.support.toLinearMap.isLinear cap.threshold).segment_subset
      penultimate_below zero_below point_mem_segment
  exact (not_lt_of_ge point_mem_cap.le) point_below

theorem StrictSupportingCapData.upperCap_inter_removedBoundary {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    cap.upperCap ∩
        (removedLastTriangle (rotatePolygon polygon shift)).boundary ℝ =
      cap.upperCap ∩
        ((rotatePolygon polygon shift).edgeSet ℝ (Fin.last n).castSucc ∪
          (rotatePolygon polygon shift).edgeSet ℝ (Fin.last (n + 1))) := by
  let rotated := rotatePolygon polygon shift
  apply Set.Subset.antisymm
  · rintro point ⟨point_mem_cap, point_mem_boundary⟩
    rw [Polygon.boundary, Set.mem_iUnion] at point_mem_boundary
    obtain ⟨edge, point_mem_edge⟩ := point_mem_boundary
    refine ⟨point_mem_cap, ?_⟩
    fin_cases edge
    · exact Or.inl (by simpa using point_mem_edge)
    · exact Or.inr (by simpa using point_mem_edge)
    · exfalso
      apply Set.disjoint_left.mp cap.upperCap_disjoint_diagonal point_mem_cap
      simpa [dropLast_edgeSet_last] using point_mem_edge
  · rintro point ⟨point_mem_cap, point_mem_incident⟩
    refine ⟨point_mem_cap, ?_⟩
    rw [Polygon.boundary]
    rcases point_mem_incident with point_mem_incoming | point_mem_outgoing
    · exact Set.mem_iUnion_of_mem (0 : Fin 3) (by simpa using point_mem_incoming)
    · exact Set.mem_iUnion_of_mem (1 : Fin 3) (by simpa using point_mem_outgoing)

theorem StrictSupportingCapData.upperCap_inter_boundary_eq_removedBoundary {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    cap.upperCap ∩ (rotatePolygon polygon shift).boundary ℝ =
      cap.upperCap ∩
        (removedLastTriangle (rotatePolygon polygon shift)).boundary ℝ := by
  rw [cap.upperCap_inter_boundary, cap.upperCap_inter_removedBoundary]

noncomputable def RotatedExtremeVertexData.removedTriangleJordanData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    PolygonJordanData (removedLastTriangle (rotatePolygon polygon shift)) := by
  let removed := removedLastTriangle (rotatePolygon polygon shift)
  let triangle := removed.toTriangle ℝ candidate.removed_nondegenerate
  have triangle_polygon : triangle.toPolygon = removed :=
    Polygon.toTriangle_toPolygon removed candidate.removed_nondegenerate
  change PolygonJordanData removed
  rw [← triangle_polygon]
  exact planarTrianglePolygonJordanData triangle

theorem RotatedExtremeVertexData.frontier_removedInside_eq_boundary {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    frontier (polygonInside (removedLastTriangle (rotatePolygon polygon shift))) =
      (removedLastTriangle (rotatePolygon polygon shift)).boundary ℝ := by
  change frontier candidate.removedTriangleJordanData.inside = _
  exact candidate.removedTriangleJordanData.frontier_inside

theorem RotatedExtremeVertexData.removedInside_isConvex {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    Convex ℝ (polygonInside (removedLastTriangle (rotatePolygon polygon shift))) := by
  let removed := removedLastTriangle (rotatePolygon polygon shift)
  let triangle := removed.toTriangle ℝ candidate.removed_nondegenerate
  have triangle_polygon : triangle.toPolygon = removed :=
    Polygon.toTriangle_toPolygon removed candidate.removed_nondegenerate
  change Convex ℝ (polygonInside removed)
  rw [← triangle_polygon, planarTriangle_polygonInside_eq_interior]
  exact (planarTriangle_closedInterior_isConvex triangle).interior

def StrictSupportingCapData.removedInsideSector {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) : Set Plane :=
  cap.upperCap ∩ polygonInside (removedLastTriangle (rotatePolygon polygon shift))

theorem StrictSupportingCapData.removedInsideSector_isOpen {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    IsOpen cap.removedInsideSector := by
  exact cap.upperCap_isOpen.inter (polygonInside_isOpen _)

theorem StrictSupportingCapData.removedInsideSector_isConvex {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift)
    (candidate : RotatedExtremeVertexData polygon shift) :
    Convex ℝ cap.removedInsideSector := by
  exact cap.upperCap_isConvex.inter candidate.removedInside_isConvex

theorem StrictSupportingCapData.removedInsideSector_nonempty {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift)
    (candidate : RotatedExtremeVertexData polygon shift) :
    cap.removedInsideSector.Nonempty := by
  let rotated := rotatePolygon polygon shift
  let last : Fin (n + 2) := Fin.last (n + 1)
  have last_mem_removed_boundary :
      rotated last ∈ (removedLastTriangle rotated).boundary ℝ := by
    rw [Polygon.boundary]
    apply Set.mem_iUnion_of_mem (1 : Fin 3)
    rw [removedLastTriangle_edgeSet_one]
    exact left_mem_affineSegment ℝ _ _
  have last_mem_inside_frontier :
      rotated last ∈ frontier (polygonInside (removedLastTriangle rotated)) := by
    rw [candidate.frontier_removedInside_eq_boundary]
    exact last_mem_removed_boundary
  have last_mem_inside_closure :
      rotated last ∈ closure (polygonInside (removedLastTriangle rotated)) :=
    frontier_subset_closure last_mem_inside_frontier
  exact mem_closure_iff.mp last_mem_inside_closure cap.upperCap cap.upperCap_isOpen
    cap.last_mem_upperCap

theorem StrictSupportingCapData.removedInsideSector_isConnected {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift)
    (candidate : RotatedExtremeVertexData polygon shift) :
    IsConnected cap.removedInsideSector :=
  (cap.removedInsideSector_isConvex candidate).isConnected
    (cap.removedInsideSector_nonempty candidate)

theorem StrictSupportingCapData.removedInsideSector_isBounded {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    Bornology.IsBounded cap.removedInsideSector :=
  (polygonInside_isBounded (removedLastTriangle (rotatePolygon polygon shift))).subset
    Set.inter_subset_right

theorem StrictSupportingCapData.removedInsideSector_disjoint_boundary {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    Disjoint cap.removedInsideSector ((rotatePolygon polygon shift).boundary ℝ) := by
  rw [Set.disjoint_left]
  rintro point ⟨point_mem_cap, point_mem_removedInside⟩ point_mem_boundary
  have point_mem_removedBoundary :
      point ∈ (removedLastTriangle (rotatePolygon polygon shift)).boundary ℝ := by
    have point_mem_cap_boundary :
        point ∈ cap.upperCap ∩ (rotatePolygon polygon shift).boundary ℝ :=
      ⟨point_mem_cap, point_mem_boundary⟩
    rw [cap.upperCap_inter_boundary_eq_removedBoundary] at point_mem_cap_boundary
    exact point_mem_cap_boundary.2
  exact point_mem_removedInside.1 point_mem_removedBoundary

theorem StrictSupportingCapData.removedInsideSector_parityDichotomy {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift)
    (candidate : RotatedExtremeVertexData polygon shift) :
    cap.removedInsideSector ⊆ polygonInside (rotatePolygon polygon shift) ∨
      cap.removedInsideSector ⊆ polygonOutside (rotatePolygon polygon shift) := by
  let rotated := rotatePolygon polygon shift
  have sector_cover :
      cap.removedInsideSector ⊆ polygonInside rotated ∪ polygonOutside rotated := by
    intro point point_mem_sector
    rw [polygonInside_union_polygonOutside]
    exact Set.disjoint_left.mp cap.removedInsideSector_disjoint_boundary
      point_mem_sector
  obtain ⟨point, point_mem_sector⟩ := cap.removedInsideSector_nonempty candidate
  rcases sector_cover point_mem_sector with point_mem_inside | point_mem_outside
  · exact Or.inl <|
      (cap.removedInsideSector_isConnected candidate).isPreconnected
        |>.subset_left_of_subset_union (polygonInside_isOpen rotated)
          (polygonOutside_isOpen rotated) (polygonInside_disjoint_polygonOutside rotated)
          sector_cover ⟨point, point_mem_sector, point_mem_inside⟩
  · exact Or.inr <|
      (cap.removedInsideSector_isConnected candidate).isPreconnected
        |>.subset_right_of_subset_union (polygonInside_isOpen rotated)
          (polygonOutside_isOpen rotated) (polygonInside_disjoint_polygonOutside rotated)
          sector_cover ⟨point, point_mem_sector, point_mem_outside⟩

theorem StrictSupportingCapData.upperCap_not_isBounded {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    ¬Bornology.IsBounded cap.upperCap := by
  intro cap_bounded
  have image_bddAbove : BddAbove (cap.support '' cap.upperCap) :=
    (cap_bounded.image cap.support).bddAbove
  apply not_bddAbove_Ioi cap.threshold
  apply image_bddAbove.mono
  intro value value_gt
  let lastPoint := rotatePolygon polygon shift (Fin.last (n + 1))
  let previousPoint := rotatePolygon polygon shift (Fin.last n).castSucc
  let direction := lastPoint - previousPoint
  let increase := cap.support direction
  have previous_ne_last :
      (Fin.last n).castSucc ≠ (Fin.last (n + 1) : Fin (n + 2)) :=
    Fin.castSucc_ne_last (Fin.last n)
  have increase_pos : 0 < increase := by
    have previous_lt_last :=
      (cap.other_below (Fin.last n).castSucc previous_ne_last).trans cap.last_above
    dsimp [increase, direction, lastPoint, previousPoint]
    rw [map_sub]
    exact sub_pos.mpr previous_lt_last
  let point : Plane := (value / increase) • direction
  have support_point : cap.support point = value := by
    dsimp [point]
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ value increase_pos.ne']
  exact ⟨point, by simpa [StrictSupportingCapData.upperCap, support_point], support_point⟩

theorem StrictSupportingCapData.upperCap_disjoint_dropLastBoundary {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    Disjoint cap.upperCap
      ((dropLastPolygon (rotatePolygon polygon shift)).boundary ℝ) := by
  rw [Set.disjoint_left]
  intro point point_mem_cap point_mem_boundary
  rw [Polygon.boundary, Set.mem_iUnion] at point_mem_boundary
  obtain ⟨edge, point_mem_edge⟩ := point_mem_boundary
  have start_ne_last : edge.castSucc ≠ (Fin.last (n + 1) : Fin (n + 2)) :=
    Fin.castSucc_ne_last edge
  have finish_ne_last :
      (finRotate (n + 1) edge).castSucc ≠ (Fin.last (n + 1) : Fin (n + 2)) :=
    Fin.castSucc_ne_last _
  have point_mem_segment :
      point ∈ segment ℝ
        (rotatePolygon polygon shift edge.castSucc)
        (rotatePolygon polygon shift (finRotate (n + 1) edge).castSucc) := by
    simpa only [Polygon.edgeSet, dropLast_apply, affineSegment_eq_segment]
      using point_mem_edge
  have point_below : cap.support point < cap.threshold :=
    (convex_halfSpace_lt cap.support.toLinearMap.isLinear cap.threshold).segment_subset
      (cap.other_below edge.castSucc start_ne_last)
      (cap.other_below (finRotate (n + 1) edge).castSucc finish_ne_last)
      point_mem_segment
  exact (not_lt_of_ge point_mem_cap.le) point_below

theorem StrictSupportingCapData.upperCap_subset_dropLastOutside {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    cap.upperCap ⊆ polygonOutside (dropLastPolygon (rotatePolygon polygon shift)) := by
  let reduced := dropLastPolygon (rotatePolygon polygon shift)
  have cap_cover : cap.upperCap ⊆ polygonInside reduced ∪ polygonOutside reduced := by
    intro point point_mem
    rw [polygonInside_union_polygonOutside]
    exact Set.disjoint_left.mp cap.upperCap_disjoint_dropLastBoundary point_mem
  have cap_connected : IsConnected cap.upperCap :=
    cap.upperCap_isConvex.isConnected ⟨_, cap.last_mem_upperCap⟩
  obtain ⟨point, point_mem⟩ := cap_connected.nonempty
  rcases cap_cover point_mem with point_inside | point_outside
  · have cap_subset_inside := cap_connected.isPreconnected.subset_left_of_subset_union
      (polygonInside_isOpen reduced) (polygonOutside_isOpen reduced)
      (polygonInside_disjoint_polygonOutside reduced) cap_cover
      ⟨point, point_mem, point_inside⟩
    exact (cap.upperCap_not_isBounded
      ((polygonInside_isBounded reduced).subset cap_subset_inside)).elim
  · exact cap_connected.isPreconnected.subset_right_of_subset_union
      (polygonInside_isOpen reduced) (polygonOutside_isOpen reduced)
      (polygonInside_disjoint_polygonOutside reduced) cap_cover
      ⟨point, point_mem, point_outside⟩

theorem StrictSupportingCapData.removedInsideSector_subset_inside {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    cap.removedInsideSector ⊆ polygonInside (rotatePolygon polygon shift) := by
  intro point point_mem_sector
  let rotated := rotatePolygon polygon shift
  have point_not_boundary : point ∉ rotated.boundary ℝ :=
    Set.disjoint_left.mp cap.removedInsideSector_disjoint_boundary point_mem_sector
  have point_not_dropBoundary :
      point ∉ (dropLastPolygon rotated).boundary ℝ :=
    Set.disjoint_left.mp cap.upperCap_disjoint_dropLastBoundary point_mem_sector.1
  apply (mem_polygonInside_iff_xor_dropLast_removedLastTriangle rotated
    point_not_boundary point_not_dropBoundary).mpr
  exact Or.inr ⟨point_mem_sector.2, fun point_mem_dropInside =>
    (polygonInside_disjoint_polygonOutside (dropLastPolygon rotated)).le_bot
      ⟨point_mem_dropInside, cap.upperCap_subset_dropLastOutside point_mem_sector.1⟩⟩

theorem StrictSupportingCapData.upperCap_inter_inside_eq_removedInsideSector {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    cap.upperCap ∩ polygonInside (rotatePolygon polygon shift) =
      cap.removedInsideSector := by
  let rotated := rotatePolygon polygon shift
  apply Set.Subset.antisymm
  · rintro point ⟨point_mem_cap, point_mem_inside⟩
    have point_not_boundary : point ∉ rotated.boundary ℝ := point_mem_inside.1
    have point_not_dropBoundary :
        point ∉ (dropLastPolygon rotated).boundary ℝ :=
      Set.disjoint_left.mp cap.upperCap_disjoint_dropLastBoundary point_mem_cap
    rcases (mem_polygonInside_iff_xor_dropLast_removedLastTriangle rotated
      point_not_boundary point_not_dropBoundary).mp point_mem_inside with
      ⟨point_mem_dropInside, _⟩ | ⟨point_mem_removedInside, _⟩
    · exact ((polygonInside_disjoint_polygonOutside (dropLastPolygon rotated)).le_bot
        ⟨point_mem_dropInside, cap.upperCap_subset_dropLastOutside point_mem_cap⟩).elim
    · exact ⟨point_mem_cap, point_mem_removedInside⟩
  · intro point point_mem_sector
    exact ⟨point_mem_sector.1, cap.removedInsideSector_subset_inside point_mem_sector⟩

theorem StrictSupportingCapData.upperCap_inter_outside_eq_removedOutside {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift) :
    cap.upperCap ∩ polygonOutside (rotatePolygon polygon shift) =
      cap.upperCap ∩ polygonOutside
        (removedLastTriangle (rotatePolygon polygon shift)) := by
  let rotated := rotatePolygon polygon shift
  let removed := removedLastTriangle rotated
  apply Set.Subset.antisymm
  · rintro point ⟨point_mem_cap, point_mem_outside⟩
    have point_not_removedBoundary : point ∉ removed.boundary ℝ := by
      intro point_mem_removedBoundary
      have point_mem_originalBoundary : point ∈ rotated.boundary ℝ := by
        have point_mem_inter : point ∈ cap.upperCap ∩ removed.boundary ℝ :=
          ⟨point_mem_cap, point_mem_removedBoundary⟩
        rw [← cap.upperCap_inter_boundary_eq_removedBoundary] at point_mem_inter
        exact point_mem_inter.2
      exact point_mem_outside.1 point_mem_originalBoundary
    have point_not_removedInside : point ∉ polygonInside removed := by
      intro point_mem_removedInside
      have point_mem_originalInside : point ∈ polygonInside rotated :=
        cap.removedInsideSector_subset_inside ⟨point_mem_cap, point_mem_removedInside⟩
      exact (polygonInside_disjoint_polygonOutside rotated).le_bot
        ⟨point_mem_originalInside, point_mem_outside⟩
    refine ⟨point_mem_cap, ?_⟩
    have point_mem_cover :
        point ∈ polygonInside removed ∪ polygonOutside removed := by
      rw [polygonInside_union_polygonOutside]
      exact point_not_removedBoundary
    exact point_mem_cover.resolve_left point_not_removedInside
  · rintro point ⟨point_mem_cap, point_mem_removedOutside⟩
    have point_not_originalBoundary : point ∉ rotated.boundary ℝ := by
      intro point_mem_originalBoundary
      have point_mem_removedBoundary : point ∈ removed.boundary ℝ := by
        have point_mem_inter : point ∈ cap.upperCap ∩ rotated.boundary ℝ :=
          ⟨point_mem_cap, point_mem_originalBoundary⟩
        rw [cap.upperCap_inter_boundary_eq_removedBoundary] at point_mem_inter
        exact point_mem_inter.2
      exact point_mem_removedOutside.1 point_mem_removedBoundary
    have point_not_originalInside : point ∉ polygonInside rotated := by
      intro point_mem_originalInside
      have point_mem_sector : point ∈ cap.removedInsideSector := by
        have point_mem_inter : point ∈ cap.upperCap ∩ polygonInside rotated :=
          ⟨point_mem_cap, point_mem_originalInside⟩
        rw [cap.upperCap_inter_inside_eq_removedInsideSector] at point_mem_inter
        exact point_mem_inter
      exact (polygonInside_disjoint_polygonOutside removed).le_bot
        ⟨point_mem_sector.2, point_mem_removedOutside⟩
    refine ⟨point_mem_cap, ?_⟩
    have point_mem_cover :
        point ∈ polygonInside rotated ∪ polygonOutside rotated := by
      rw [polygonInside_union_polygonOutside]
      exact point_not_originalBoundary
    exact point_mem_cover.resolve_left point_not_originalInside

theorem RotatedExtremeVertexData.incident_nonhorizontal {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    planeY (rotatePolygon polygon shift (Fin.last n).castSucc) ≠
        planeY (rotatePolygon polygon shift (Fin.last (n + 1))) ∨
      planeY (rotatePolygon polygon shift (Fin.last (n + 1))) ≠
        planeY (rotatePolygon polygon shift 0) := by
  by_contra both_horizontal
  push Not at both_horizontal
  have removed_independent :
      AffineIndependent ℝ
        ![rotatePolygon polygon shift (Fin.last n).castSucc,
          rotatePolygon polygon shift (Fin.last (n + 1)),
          rotatePolygon polygon shift 0] := by
    simpa using candidate.removed_nondegenerate 0
  have orientation_ne := orientation_ne_zero_of_affineIndependent removed_independent
  apply orientation_ne
  unfold orientation
  rw [both_horizontal.1, both_horizontal.2]
  ring

theorem StrictSupportingCapData.exists_mem_parityFrontiers {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift)
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon) :
    ∃ point ∈ cap.upperCap,
      point ∈ frontier (polygonInside (rotatePolygon polygon shift)) ∩
        frontier (polygonOutside (rotatePolygon polygon shift)) := by
  let rotated := rotatePolygon polygon shift
  let penultimate : Fin (n + 2) := (Fin.last n).castSucc
  let last : Fin (n + 2) := Fin.last (n + 1)
  have rotated_simple : SimplePolygonData rotated := simple.rotate shift
  rcases candidate.incident_nonhorizontal with incoming_nonhorizontal |
      outgoing_nonhorizontal
  · have last_mem_closure :
        rotated last ∈ closure (openSegment ℝ (rotated penultimate) (rotated last)) := by
      rw [closure_openSegment]
      exact right_mem_segment ℝ _ _
    obtain ⟨point, point_mem_cap, point_mem_openSegment⟩ :=
      mem_closure_iff.mp last_mem_closure cap.upperCap cap.upperCap_isOpen
        cap.last_mem_upperCap
    refine ⟨point, point_mem_cap, ?_⟩
    apply rotated_simple.mem_frontier_inside_inter_frontier_outside_of_nonhorizontal
      (edge := penultimate)
    · simpa only [penultimate, finRotate_penultimate] using point_mem_openSegment
    · simpa only [penultimate, finRotate_penultimate] using incoming_nonhorizontal
  · have last_mem_closure :
        rotated last ∈ closure (openSegment ℝ (rotated last) (rotated 0)) := by
      rw [closure_openSegment]
      exact left_mem_segment ℝ _ _
    obtain ⟨point, point_mem_cap, point_mem_openSegment⟩ :=
      mem_closure_iff.mp last_mem_closure cap.upperCap cap.upperCap_isOpen
        cap.last_mem_upperCap
    refine ⟨point, point_mem_cap, ?_⟩
    apply rotated_simple.mem_frontier_inside_inter_frontier_outside_of_nonhorizontal
      (edge := last)
    · simpa only [last, finRotate_last] using point_mem_openSegment
    · simpa only [last, finRotate_last] using outgoing_nonhorizontal

theorem StrictSupportingCapData.upperCap_meets_parityRegions {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (cap : StrictSupportingCapData polygon shift)
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon) :
    (cap.upperCap ∩ polygonInside (rotatePolygon polygon shift)).Nonempty ∧
      (cap.upperCap ∩ polygonOutside (rotatePolygon polygon shift)).Nonempty := by
  obtain ⟨point, point_mem_cap, point_mem_inside_frontier,
      point_mem_outside_frontier⟩ := cap.exists_mem_parityFrontiers candidate simple
  have point_mem_inside_closure :
      point ∈ closure (polygonInside (rotatePolygon polygon shift)) :=
    frontier_subset_closure point_mem_inside_frontier
  have point_mem_outside_closure :
      point ∈ closure (polygonOutside (rotatePolygon polygon shift)) :=
    frontier_subset_closure point_mem_outside_frontier
  exact ⟨
    mem_closure_iff.mp point_mem_inside_closure cap.upperCap cap.upperCap_isOpen point_mem_cap,
    mem_closure_iff.mp point_mem_outside_closure cap.upperCap cap.upperCap_isOpen point_mem_cap⟩

theorem SimplePolygonData.exists_rotatedStrictlyExposedVertex {n : ℕ}
    {polygon : Polygon Plane (n + 2)} (simple : SimplePolygonData polygon) :
    ∃ shift : Fin (n + 2),
      RotatedExtremeVertexData polygon shift ∧
        ∃ support : Plane →L[ℝ] ℝ,
          ∀ index : Fin (n + 2), index ≠ Fin.last (n + 1) →
            support (rotatePolygon polygon shift index) <
              support (rotatePolygon polygon shift (Fin.last (n + 1))) := by
  obtain ⟨shift, candidate⟩ := simple.exists_rotatedExtremeVertexData
  exact ⟨shift, candidate, candidate.exists_strictSupportingFunctional simple⟩

theorem RotatedExtremeVertexData.mem_openDiagonal_iff_coords {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) {point : Plane} :
    point ∈ openSegment ℝ
        (rotatePolygon polygon shift (Fin.last n).castSucc)
        (rotatePolygon polygon shift 0) ↔
      0 < candidate.removedTriangleBasis.coord 0 point ∧
        candidate.removedHeight point = 0 ∧
          0 < candidate.removedTriangleBasis.coord 2 point := by
  let basis := candidate.removedTriangleBasis
  have basis_zero : basis 0 =
      rotatePolygon polygon shift (Fin.last n).castSucc := by
    simp only [basis, candidate.removedTriangleBasis_apply,
      removedLastTriangle_zero]
  have basis_two : basis 2 = rotatePolygon polygon shift 0 := by
    simp only [basis, candidate.removedTriangleBasis_apply,
      removedLastTriangle_two]
  rw [← basis_zero, ← basis_two, openSegment_eq_image_lineMap]
  constructor
  · rintro ⟨parameter, parameter_mem, rfl⟩
    have coord_zero_two : basis.coord 0 (basis 2) = 0 :=
      basis.coord_apply_ne (by omega)
    have coord_one_zero : basis.coord 1 (basis 0) = 0 :=
      basis.coord_apply_ne (by omega)
    have coord_one_two : basis.coord 1 (basis 2) = 0 :=
      basis.coord_apply_ne (by omega)
    have coord_two_zero : basis.coord 2 (basis 0) = 0 :=
      basis.coord_apply_ne (by omega)
    constructor
    · change 0 < basis.coord 0 (AffineMap.lineMap (basis 0) (basis 2) parameter)
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        basis.coord_apply_eq, coord_zero_two]
      simpa only [smul_eq_mul, mul_one, mul_zero, add_zero] using
        sub_pos.mpr parameter_mem.2
    constructor
    · change basis.coord 1 (AffineMap.lineMap (basis 0) (basis 2) parameter) = 0
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        coord_one_zero, coord_one_two]
      simp only [smul_eq_mul, mul_zero, add_zero]
    · change 0 < basis.coord 2 (AffineMap.lineMap (basis 0) (basis 2) parameter)
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        coord_two_zero, basis.coord_apply_eq]
      simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using parameter_mem.1
  · rintro ⟨coord_zero_pos, height_zero, coord_two_pos⟩
    let parameter := basis.coord 2 point
    have coord_sum : basis.coord 0 point + basis.coord 1 point + basis.coord 2 point = 1 := by
      simpa only [Fin.sum_univ_three] using basis.sum_coord_apply_eq_one point
    have parameter_mem : parameter ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨coord_two_pos, ?_⟩
      change basis.coord 1 point = 0 at height_zero
      change basis.coord 2 point < 1
      linarith
    refine ⟨parameter, parameter_mem, ?_⟩
    have reconstruction := basis.linear_combination_coord_eq_self point
    simp only [Fin.sum_univ_three] at reconstruction
    change basis.coord 1 point = 0 at height_zero
    have coord_zero_eq : 1 - basis.coord 2 point = basis.coord 0 point := by
      linarith
    rw [AffineMap.lineMap_apply_module]
    change (1 - basis.coord 2 point) • basis 0 + basis.coord 2 point • basis 2 = point
    rw [coord_zero_eq]
    simpa only [height_zero, zero_smul, add_zero] using reconstruction

structure DropLastOrientedData {n : ℕ} (polygon : Polygon Plane (n + 2))
    extends DropLastDiagonalData polygon where
  two_le : 2 ≤ n
  removed_nondegenerate :
    (removedLastTriangle polygon).HasNondegenerateVertices ℝ
  drop_inside_subset :
    polygonInside (dropLastPolygon polygon) ⊆ polygonInside polygon
  removed_inside_subset :
    polygonInside (removedLastTriangle polygon) ⊆ polygonInside polygon
  diagonal_interior_subset :
    openSegment ℝ (polygon (Fin.last n).castSucc) (polygon 0) ⊆ polygonInside polygon

theorem RotatedExtremeVertexData.dropLastOrientedData_of_emptyInteriorBoundary
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon)
    (two_le : 2 ≤ n)
    (diagonal_disjoint :
      Disjoint
        (openSegment ℝ
          (rotatePolygon polygon shift (Fin.last n).castSucc)
          (rotatePolygon polygon shift 0))
        ((rotatePolygon polygon shift).boundary ℝ))
    (triangleInterior_disjoint_boundary :
      Disjoint (interior candidate.removedTriangle.closedInterior)
        ((rotatePolygon polygon shift).boundary ℝ)) :
    DropLastOrientedData (rotatePolygon polygon shift) := by
  let rotated := rotatePolygon polygon shift
  let reduced := dropLastPolygon rotated
  let removed := removedLastTriangle rotated
  obtain ⟨cap⟩ := candidate.exists_strictSupportingCapData simple
  have removed_inside_eq : polygonInside removed =
      interior candidate.removedTriangle.closedInterior := by
    change polygonInside (removedLastTriangle (rotatePolygon polygon shift)) = _
    rw [← candidate.removedTriangle_toPolygon,
      planarTriangle_polygonInside_eq_interior]
  have removed_inside_disjoint_boundary :
      Disjoint (polygonInside removed) (rotated.boundary ℝ) := by
    rw [removed_inside_eq]
    exact triangleInterior_disjoint_boundary
  have removed_inside_nonempty : (polygonInside removed).Nonempty := by
    obtain ⟨point, _, point_mem_removed⟩ :=
      cap.removedInsideSector_nonempty candidate
    exact ⟨point, point_mem_removed⟩
  have removed_inside_connected : IsConnected (polygonInside removed) :=
    candidate.removedInside_isConvex.isConnected removed_inside_nonempty
  have removed_inside_subset_original :
      polygonInside removed ⊆ polygonInside rotated := by
    have removed_cover : polygonInside removed ⊆
        polygonInside rotated ∪ polygonOutside rotated := by
      intro point point_mem_removed
      rw [polygonInside_union_polygonOutside]
      exact Set.disjoint_left.mp removed_inside_disjoint_boundary point_mem_removed
    obtain ⟨point, point_mem_sector⟩ :=
      cap.removedInsideSector_nonempty candidate
    exact removed_inside_connected.isPreconnected.subset_left_of_subset_union
      (polygonInside_isOpen rotated) (polygonOutside_isOpen rotated)
      (polygonInside_disjoint_polygonOutside rotated) removed_cover
      ⟨point, point_mem_sector.2,
        cap.removedInsideSector_subset_inside point_mem_sector⟩
  have removed_inside_disjoint_reduced_boundary :
      Disjoint (polygonInside removed) (reduced.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro point point_mem_removed point_mem_reduced_boundary
    have point_mem_boundary_or_diagonal :
        point ∈ rotated.boundary ℝ ∨
          point ∈ reduced.edgeSet ℝ (Fin.last n) := by
      rw [Polygon.boundary] at point_mem_reduced_boundary
      obtain ⟨edge, point_mem_edge⟩ := Set.mem_iUnion.mp point_mem_reduced_boundary
      by_cases edge_last : edge = Fin.last n
      · exact Or.inr (edge_last ▸ point_mem_edge)
      · left
        rw [dropLast_edgeSet_of_ne_last rotated edge_last] at point_mem_edge
        rw [Polygon.boundary]
        exact Set.mem_iUnion.mpr ⟨edge.castSucc, point_mem_edge⟩
    rcases point_mem_boundary_or_diagonal with point_mem_boundary | point_mem_diagonal
    · exact Set.disjoint_left.mp removed_inside_disjoint_boundary
        point_mem_removed point_mem_boundary
    · apply point_mem_removed.1
      rw [Polygon.boundary]
      exact Set.mem_iUnion_of_mem (2 : Fin 3) (by
        simpa only [removed, reduced, removedLastTriangle_edgeSet_two,
          dropLast_edgeSet_last]
          using point_mem_diagonal)
  have removed_inside_subset_reduced_outside :
      polygonInside removed ⊆ polygonOutside reduced := by
    have removed_cover : polygonInside removed ⊆
        polygonInside reduced ∪ polygonOutside reduced := by
      intro point point_mem_removed
      rw [polygonInside_union_polygonOutside]
      exact Set.disjoint_left.mp removed_inside_disjoint_reduced_boundary
        point_mem_removed
    obtain ⟨point, point_mem_sector⟩ :=
      cap.removedInsideSector_nonempty candidate
    exact removed_inside_connected.isPreconnected.subset_right_of_subset_union
      (polygonInside_isOpen reduced) (polygonOutside_isOpen reduced)
      (polygonInside_disjoint_polygonOutside reduced) removed_cover
      ⟨point, point_mem_sector.2,
        cap.upperCap_subset_dropLastOutside point_mem_sector.1⟩
  have drop_inside_disjoint_removed_inside :
      Disjoint (polygonInside reduced) (polygonInside removed) := by
    rw [Set.disjoint_left]
    intro point point_mem_reduced point_mem_removed
    exact Set.disjoint_left.mp (polygonInside_disjoint_polygonOutside reduced)
      point_mem_reduced (removed_inside_subset_reduced_outside point_mem_removed)
  have drop_inside_disjoint_boundary :
      Disjoint (polygonInside reduced) (rotated.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro point point_mem_reduced point_mem_boundary
    have point_not_reduced_boundary : point ∉ reduced.boundary ℝ := point_mem_reduced.1
    have point_mem_removed_boundary : point ∈ removed.boundary ℝ := by
      have point_mem_union : point ∈ rotated.boundary ℝ ∪ reduced.boundary ℝ :=
        Or.inl point_mem_boundary
      rw [polygonBoundary_union_dropLast_eq_dropLast_union_removedLastTriangle]
        at point_mem_union
      exact point_mem_union.resolve_left point_not_reduced_boundary
    have point_mem_removed_closure : point ∈ closure (polygonInside removed) := by
      apply frontier_subset_closure
      rw [candidate.frontier_removedInside_eq_boundary]
      exact point_mem_removed_boundary
    obtain ⟨nearby, nearby_mem_reduced, nearby_mem_removed⟩ :=
      mem_closure_iff.mp point_mem_removed_closure (polygonInside reduced)
        (polygonInside_isOpen reduced) point_mem_reduced
    exact Set.disjoint_left.mp drop_inside_disjoint_removed_inside
      nearby_mem_reduced nearby_mem_removed
  have drop_inside_subset_original :
      polygonInside reduced ⊆ polygonInside rotated := by
    intro point point_mem_reduced
    have point_not_boundary : point ∉ rotated.boundary ℝ :=
      Set.disjoint_left.mp drop_inside_disjoint_boundary point_mem_reduced
    have point_not_removed : point ∉ polygonInside removed := fun point_mem_removed =>
      Set.disjoint_left.mp drop_inside_disjoint_removed_inside
        point_mem_reduced point_mem_removed
    apply (mem_polygonInside_iff_xor_dropLast_removedLastTriangle rotated
      point_not_boundary point_mem_reduced.1).mpr
    exact Or.inl ⟨point_mem_reduced, point_not_removed⟩
  have diagonal_subset_original :
      openSegment ℝ (rotated (Fin.last n).castSucc) (rotated 0) ⊆
        polygonInside rotated := by
    intro point point_mem_diagonal
    have point_not_boundary : point ∉ rotated.boundary ℝ :=
      Set.disjoint_left.mp diagonal_disjoint point_mem_diagonal
    have point_mem_removed_boundary : point ∈ removed.boundary ℝ := by
      rw [Polygon.boundary]
      apply Set.mem_iUnion_of_mem (2 : Fin 3)
      have point_mem_affineSegment : point ∈ affineSegment ℝ
          (rotated (Fin.last n).castSucc) (rotated 0) := by
        rw [affineSegment_eq_segment]
        exact openSegment_subset_segment ℝ _ _ point_mem_diagonal
      simpa only [removed, removedLastTriangle_edgeSet_two, dropLast_edgeSet_last]
        using point_mem_affineSegment
    have point_mem_removed_closure : point ∈ closure (polygonInside removed) := by
      apply frontier_subset_closure
      rw [candidate.frontier_removedInside_eq_boundary]
      exact point_mem_removed_boundary
    have point_mem_original_closure : point ∈ closure (polygonInside rotated) :=
      closure_mono removed_inside_subset_original point_mem_removed_closure
    have point_mem_cover : point ∈
        polygonInside rotated ∪ polygonOutside rotated := by
      rw [polygonInside_union_polygonOutside]
      exact point_not_boundary
    rcases point_mem_cover with point_mem_inside | point_mem_outside
    · exact point_mem_inside
    · obtain ⟨nearby, nearby_mem_outside, nearby_mem_inside⟩ :=
        mem_closure_iff.mp point_mem_original_closure (polygonOutside rotated)
          (polygonOutside_isOpen rotated) point_mem_outside
      exact (Set.disjoint_left.mp (polygonInside_disjoint_polygonOutside rotated)
        nearby_mem_inside nearby_mem_outside).elim
  exact {
    toDropLastDiagonalData :=
      (simple.rotate shift).dropLastDiagonalData_of_openSegment_disjoint_boundary
        two_le diagonal_disjoint
    two_le := two_le
    removed_nondegenerate := candidate.removed_nondegenerate
    drop_inside_subset := drop_inside_subset_original
    removed_inside_subset := removed_inside_subset_original
    diagonal_interior_subset := diagonal_subset_original }

structure DropLastEarData {n : ℕ} (polygon : Polygon Plane (n + 2))
    extends DropLastOrientedData polygon where
  collar : Set Plane
  collar_isOpen : IsOpen collar
  collar_isSimplyConnected : IsSimplyConnected collar
  collar_subset_inside : collar ⊆ polygonInside polygon
  diagonal_subset_collar :
    openSegment ℝ (polygon (Fin.last n).castSucc) (polygon 0) ⊆ collar
  drop_collar_inter_isPathConnected :
    IsPathConnected (polygonInside (dropLastPolygon polygon) ∩ collar)
  removed_collar_inter_isPathConnected :
    IsPathConnected (polygonInside (removedLastTriangle polygon) ∩ collar)

theorem dropLast_boundary_subset_boundary_union_diagonal {n : ℕ}
    (polygon : Polygon Plane (n + 2)) :
    (dropLastPolygon polygon).boundary ℝ ⊆
      polygon.boundary ℝ ∪
        (dropLastPolygon polygon).edgeSet ℝ (Fin.last n) := by
  intro point point_mem
  rw [Polygon.boundary] at point_mem
  obtain ⟨edge, point_mem_edge⟩ := Set.mem_iUnion.mp point_mem
  by_cases edge_last : edge = Fin.last n
  · exact Or.inr (edge_last ▸ point_mem_edge)
  · left
    rw [dropLast_edgeSet_of_ne_last polygon edge_last] at point_mem_edge
    rw [Polygon.boundary]
    exact Set.mem_iUnion.mpr ⟨edge.castSucc, point_mem_edge⟩

theorem mem_open_dropLastDiagonal_of_mem_dropLast_boundary_of_not_mem_boundary
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {point : Plane}
    (point_mem_drop_boundary : point ∈ (dropLastPolygon polygon).boundary ℝ)
    (point_not_boundary : point ∉ polygon.boundary ℝ) :
    point ∈ openSegment ℝ (polygon (Fin.last n).castSucc) (polygon 0) := by
  have point_mem_diagonal :
      point ∈ (dropLastPolygon polygon).edgeSet ℝ (Fin.last n) :=
    (dropLast_boundary_subset_boundary_union_diagonal polygon point_mem_drop_boundary).resolve_left
      point_not_boundary
  rw [dropLast_edgeSet_last, affineSegment_eq_segment] at point_mem_diagonal
  apply mem_openSegment_of_ne_left_right
  · intro endpoint_eq
    apply point_not_boundary
    rw [← endpoint_eq, Polygon.boundary]
    exact Set.mem_iUnion.mpr
      ⟨(Fin.last n).castSucc, by
        rw [Polygon.edgeSet]
        exact left_mem_affineSegment ℝ _ _⟩
  · intro endpoint_eq
    apply point_not_boundary
    rw [← endpoint_eq, Polygon.boundary]
    exact Set.mem_iUnion.mpr
      ⟨0, by
        rw [Polygon.edgeSet]
        exact left_mem_affineSegment ℝ _ _⟩
  · exact point_mem_diagonal

noncomputable def RotatedExtremeVertexData.diagonalMidpoint {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (_candidate : RotatedExtremeVertexData polygon shift) : Plane :=
  midpoint ℝ
    (rotatePolygon polygon shift (Fin.last n).castSucc)
    (rotatePolygon polygon shift 0)

theorem RotatedExtremeVertexData.diagonalMidpoint_mem_openDiagonal {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift) :
    candidate.diagonalMidpoint ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0) := by
  exact midpoint_mem_openSegment _ _

structure DiagonalLocalCollarData {n : ℕ} {polygon : Polygon Plane (n + 2)}
    {shift : Fin (n + 2)} (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift))
    (point : {point // point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0)}) where
  carrier : Set Plane
  carrier_isOpen : IsOpen carrier
  carrier_isConvex : Convex ℝ carrier
  joiningSegment_subset :
    segment ℝ candidate.diagonalMidpoint point.1 ⊆ carrier
  carrier_subset_wedge : carrier ⊆
    polygonInside (rotatePolygon polygon shift) ∩
      {point | 0 < candidate.removedTriangleBasis.coord 0 point} ∩
        {point | 0 < candidate.removedTriangleBasis.coord 2 point}

theorem RotatedExtremeVertexData.exists_diagonalLocalCollarData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift))
    (point : {point // point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0)}) :
    Nonempty (DiagonalLocalCollarData candidate oriented point) := by
  let rotated := rotatePolygon polygon shift
  let joiningSegment := segment ℝ candidate.diagonalMidpoint point.1
  let wedge : Set Plane :=
    polygonInside rotated ∩
      {point | 0 < candidate.removedTriangleBasis.coord 0 point} ∩
        {point | 0 < candidate.removedTriangleBasis.coord 2 point}
  have joiningSegment_subset_diagonal : joiningSegment ⊆
      openSegment ℝ (rotated (Fin.last n).castSucc) (rotated 0) := by
    exact (convex_openSegment _ _).segment_subset
      candidate.diagonalMidpoint_mem_openDiagonal point.property
  have joiningSegment_subset_wedge : joiningSegment ⊆ wedge := by
    intro member member_mem
    have member_mem_diagonal := joiningSegment_subset_diagonal member_mem
    have member_coords := candidate.mem_openDiagonal_iff_coords.mp member_mem_diagonal
    exact ⟨⟨oriented.diagonal_interior_subset member_mem_diagonal,
      member_coords.1⟩, member_coords.2.2⟩
  have wedge_isOpen : IsOpen wedge := by
    exact ((polygonInside_isOpen rotated).inter
      (isOpen_lt continuous_const
        (continuous_barycentric_coord candidate.removedTriangleBasis 0))).inter
      (isOpen_lt continuous_const
        (continuous_barycentric_coord candidate.removedTriangleBasis 2))
  have joiningSegment_isCompact : IsCompact joiningSegment := by
    dsimp only [joiningSegment]
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨vertices, joiningSegment_subset_interior, hull_subset_wedge⟩ :=
    (convex_segment candidate.diagonalMidpoint point.1)
      |>.exists_subset_interior_convexHull_finset_of_isCompact
        joiningSegment_isCompact
        (wedge_isOpen.mem_nhdsSet.mpr joiningSegment_subset_wedge)
  refine ⟨{
    carrier := interior (convexHull ℝ (vertices : Set Plane))
    carrier_isOpen := isOpen_interior
    carrier_isConvex := (convex_convexHull ℝ _).interior
    joiningSegment_subset := joiningSegment_subset_interior
    carrier_subset_wedge := interior_subset.trans hull_subset_wedge }⟩

noncomputable def RotatedExtremeVertexData.diagonalLocalCollarData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift))
    (point : {point // point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0)}) :
    DiagonalLocalCollarData candidate oriented point :=
  Classical.choice (candidate.exists_diagonalLocalCollarData oriented point)

noncomputable def RotatedExtremeVertexData.diagonalCollar {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift)) : Set Plane :=
  ⋃ point, (candidate.diagonalLocalCollarData oriented point).carrier

theorem RotatedExtremeVertexData.diagonalCollar_isOpen {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift)) :
    IsOpen (candidate.diagonalCollar oriented) := by
  exact isOpen_iUnion fun point ↦
    (candidate.diagonalLocalCollarData oriented point).carrier_isOpen

theorem RotatedExtremeVertexData.diagonalCollar_subset_inside {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift)) :
    candidate.diagonalCollar oriented ⊆
      polygonInside (rotatePolygon polygon shift) := by
  intro point point_mem
  rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion] at point_mem
  obtain ⟨index, point_mem_local⟩ := point_mem
  exact (candidate.diagonalLocalCollarData oriented index).carrier_subset_wedge
    point_mem_local |>.1.1

theorem RotatedExtremeVertexData.openDiagonal_subset_diagonalCollar {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift)) :
    openSegment ℝ
        (rotatePolygon polygon shift (Fin.last n).castSucc)
        (rotatePolygon polygon shift 0) ⊆
      candidate.diagonalCollar oriented := by
  intro point point_mem
  let index : {point // point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0)} := ⟨point, point_mem⟩
  rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion]
  refine ⟨index, (candidate.diagonalLocalCollarData oriented index)
    |>.joiningSegment_subset ?_⟩
  exact right_mem_segment ℝ _ _

theorem RotatedExtremeVertexData.diagonalCollar_starConvex {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift)) :
    StarConvex ℝ candidate.diagonalMidpoint
      (candidate.diagonalCollar oriented) := by
  rw [starConvex_iff_segment_subset]
  intro point point_mem
  rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion] at point_mem
  obtain ⟨index, point_mem_local⟩ := point_mem
  intro member member_mem
  rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion]
  exact ⟨index, (candidate.diagonalLocalCollarData oriented index).carrier_isConvex
    |>.segment_subset
      ((candidate.diagonalLocalCollarData oriented index).joiningSegment_subset
        (left_mem_segment ℝ _ _)) point_mem_local member_mem⟩

theorem RotatedExtremeVertexData.diagonalCollar_isSimplyConnected {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift)) :
    IsSimplyConnected (candidate.diagonalCollar oriented) := by
  have midpoint_mem : candidate.diagonalMidpoint ∈
      candidate.diagonalCollar oriented :=
    candidate.openDiagonal_subset_diagonalCollar oriented
      candidate.diagonalMidpoint_mem_openDiagonal
  letI : ContractibleSpace (candidate.diagonalCollar oriented) :=
    (candidate.diagonalCollar_starConvex oriented).contractibleSpace
      ⟨candidate.diagonalMidpoint, midpoint_mem⟩
  change SimplyConnectedSpace (candidate.diagonalCollar oriented)
  infer_instance

theorem DropLastOrientedData.drop_inside_disjoint_removed_inside {n : ℕ}
    {polygon : Polygon Plane (n + 2)} (oriented : DropLastOrientedData polygon) :
    Disjoint (polygonInside (dropLastPolygon polygon))
      (polygonInside (removedLastTriangle polygon)) := by
  rw [Set.disjoint_left]
  intro point point_mem_drop point_mem_removed
  have point_mem_polygon : point ∈ polygonInside polygon :=
    oriented.drop_inside_subset point_mem_drop
  have parity_xor :=
    (mem_polygonInside_iff_xor_dropLast_removedLastTriangle polygon
      point_mem_polygon.1 point_mem_drop.1).mp point_mem_polygon
  rcases parity_xor with ⟨_, point_not_removed⟩ | ⟨_, point_not_drop⟩
  · exact point_not_removed point_mem_removed
  · exact point_not_drop point_mem_drop

theorem DiagonalLocalCollarData.mem_removed_iff_height_pos {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    {oriented : DropLastOrientedData (rotatePolygon polygon shift)}
    {index : {point // point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0)}}
    (neighborhood : DiagonalLocalCollarData candidate oriented index)
    {point : Plane} (point_mem_local : point ∈ neighborhood.carrier) :
    point ∈ polygonInside
        (removedLastTriangle (rotatePolygon polygon shift)) ↔
      0 < candidate.removedHeight point := by
  have point_mem_wedge := neighborhood.carrier_subset_wedge point_mem_local
  constructor
  · intro point_mem_removed
    have point_mem_interior :
        point ∈ interior candidate.removedTriangle.closedInterior := by
      rw [← candidate.removedTriangle_toPolygon,
        planarTriangle_polygonInside_eq_interior] at point_mem_removed
      exact point_mem_removed
    have min_coord_pos :=
      (candidate.mem_removedTriangle_interior_iff_minCoord_pos point).mp
        point_mem_interior
    exact min_coord_pos.trans_le <|
      (min_le_right _ _).trans (min_le_left _ _)
  · intro height_pos
    rw [← candidate.removedTriangle_toPolygon,
      planarTriangle_polygonInside_eq_interior]
    apply (candidate.mem_removedTriangle_interior_iff_minCoord_pos point).mpr
    change 0 < min (candidate.removedTriangleBasis.coord 0 point)
      (min (candidate.removedHeight point)
        (candidate.removedTriangleBasis.coord 2 point))
    rw [lt_min_iff, lt_min_iff]
    exact ⟨point_mem_wedge.1.2, height_pos, point_mem_wedge.2⟩

theorem DiagonalLocalCollarData.mem_drop_iff_height_neg {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    {oriented : DropLastOrientedData (rotatePolygon polygon shift)}
    {index : {point // point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last n).castSucc)
      (rotatePolygon polygon shift 0)}}
    (neighborhood : DiagonalLocalCollarData candidate oriented index)
    {point : Plane} (point_mem_local : point ∈ neighborhood.carrier) :
    point ∈ polygonInside
        (dropLastPolygon (rotatePolygon polygon shift)) ↔
      candidate.removedHeight point < 0 := by
  let rotated := rotatePolygon polygon shift
  let reduced := dropLastPolygon rotated
  have point_mem_wedge := neighborhood.carrier_subset_wedge point_mem_local
  constructor
  · intro point_mem_drop
    have height_not_pos : ¬0 < candidate.removedHeight point := by
      intro height_pos
      have point_mem_removed :=
        (neighborhood.mem_removed_iff_height_pos point_mem_local).mpr height_pos
      exact Set.disjoint_left.mp oriented.drop_inside_disjoint_removed_inside
        point_mem_drop point_mem_removed
    have height_ne_zero : candidate.removedHeight point ≠ 0 := by
      intro height_zero
      have point_mem_diagonal : point ∈ openSegment ℝ
          (rotated (Fin.last n).castSucc) (rotated 0) := by
        apply candidate.mem_openDiagonal_iff_coords.mpr
        exact ⟨point_mem_wedge.1.2, height_zero, point_mem_wedge.2⟩
      apply point_mem_drop.1
      rw [Polygon.boundary]
      apply Set.mem_iUnion_of_mem (Fin.last n)
      rw [dropLast_edgeSet_last, affineSegment_eq_segment]
      exact openSegment_subset_segment ℝ _ _ point_mem_diagonal
    exact lt_of_le_of_ne (le_of_not_gt height_not_pos) height_ne_zero
  · intro height_neg
    have point_mem_original : point ∈ polygonInside rotated := point_mem_wedge.1.1
    have point_not_reduced_boundary : point ∉ reduced.boundary ℝ := by
      intro point_mem_reduced_boundary
      rcases dropLast_boundary_subset_boundary_union_diagonal rotated
          point_mem_reduced_boundary with point_mem_boundary | point_mem_diagonal
      · exact point_mem_original.1 point_mem_boundary
      · have height_zero : candidate.removedHeight point = 0 := by
          apply candidate.removedHeight_eq_zero_of_mem_diagonal
          simpa only [reduced, dropLast_edgeSet_last] using point_mem_diagonal
        linarith
    have point_not_removed : point ∉ polygonInside (removedLastTriangle rotated) := by
      intro point_mem_removed
      have height_pos :=
        (neighborhood.mem_removed_iff_height_pos point_mem_local).mp point_mem_removed
      linarith
    have parity_xor :=
      (mem_polygonInside_iff_xor_dropLast_removedLastTriangle rotated
        point_mem_original.1 point_not_reduced_boundary).mp point_mem_original
    rcases parity_xor with ⟨point_mem_drop, _⟩ | ⟨point_mem_removed, _⟩
    · exact point_mem_drop
    · exact (point_not_removed point_mem_removed).elim

theorem RotatedExtremeVertexData.exists_height_pos_neg_of_isOpen_mem_midpoint
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    {region : Set Plane} (region_isOpen : IsOpen region)
    (midpoint_mem : candidate.diagonalMidpoint ∈ region) :
    (∃ point ∈ region, 0 < candidate.removedHeight point) ∧
      ∃ point ∈ region, candidate.removedHeight point < 0 := by
  let lastPoint := rotatePolygon polygon shift (Fin.last (n + 1))
  let parameterPath : ℝ → Plane :=
    AffineMap.lineMap candidate.diagonalMidpoint lastPoint
  have midpoint_height : candidate.removedHeight candidate.diagonalMidpoint = 0 :=
    (candidate.mem_openDiagonal_iff_coords.mp
      candidate.diagonalMidpoint_mem_openDiagonal).2.1
  have parameterPath_height (parameter : ℝ) :
      candidate.removedHeight (parameterPath parameter) = parameter := by
    change candidate.removedTriangleBasis.coord 1
      (AffineMap.lineMap candidate.diagonalMidpoint lastPoint parameter) = parameter
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    change (1 - parameter) * candidate.removedHeight candidate.diagonalMidpoint +
      parameter * candidate.removedHeight lastPoint = parameter
    rw [midpoint_height]
    change (1 - parameter) * 0 + parameter *
      candidate.removedHeight
        (rotatePolygon polygon shift (Fin.last (n + 1))) = parameter
    rw [candidate.removedHeight_last]
    ring
  have preimage_isOpen : IsOpen (parameterPath ⁻¹' region) :=
    region_isOpen.preimage AffineMap.lineMap_continuous
  have zero_mem_preimage : (0 : ℝ) ∈ parameterPath ⁻¹' region := by
    simpa only [parameterPath, Set.mem_preimage, AffineMap.lineMap_apply_zero]
      using midpoint_mem
  obtain ⟨lower, upper, zero_mem_interval, interval_subset⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp
      (preimage_isOpen.mem_nhds zero_mem_preimage)
  have positive_parameter_mem : upper / 2 ∈ Set.Ioo lower upper := by
    constructor <;> linarith [zero_mem_interval.1, zero_mem_interval.2]
  have negative_parameter_mem : lower / 2 ∈ Set.Ioo lower upper := by
    constructor <;> linarith [zero_mem_interval.1, zero_mem_interval.2]
  refine ⟨⟨parameterPath (upper / 2),
    interval_subset positive_parameter_mem, ?_⟩,
    ⟨parameterPath (lower / 2), interval_subset negative_parameter_mem, ?_⟩⟩
  · rw [parameterPath_height]
    linarith [zero_mem_interval.2]
  · rw [parameterPath_height]
    linarith [zero_mem_interval.1]

theorem RotatedExtremeVertexData.removedInside_inter_diagonalCollar_isPathConnected
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift)) :
    IsPathConnected
      (polygonInside (removedLastTriangle (rotatePolygon polygon shift)) ∩
        candidate.diagonalCollar oriented) := by
  let diagonal := openSegment ℝ
    (rotatePolygon polygon shift (Fin.last n).castSucc)
    (rotatePolygon polygon shift 0)
  let midpointIndex : {point // point ∈ diagonal} :=
    ⟨candidate.diagonalMidpoint,
      candidate.diagonalMidpoint_mem_openDiagonal⟩
  let baseNeighborhood := candidate.diagonalLocalCollarData oriented midpointIndex
  have midpoint_mem_base : candidate.diagonalMidpoint ∈ baseNeighborhood.carrier :=
    baseNeighborhood.joiningSegment_subset (left_mem_segment ℝ _ _)
  obtain ⟨basePoint, basePoint_mem_base, basePoint_height_pos⟩ :=
    (candidate.exists_height_pos_neg_of_isOpen_mem_midpoint
      baseNeighborhood.carrier_isOpen midpoint_mem_base).1
  have basePoint_mem_removed : basePoint ∈
      polygonInside (removedLastTriangle (rotatePolygon polygon shift)) :=
    (baseNeighborhood.mem_removed_iff_height_pos basePoint_mem_base).mpr
      basePoint_height_pos
  have basePoint_mem_collar : basePoint ∈ candidate.diagonalCollar oriented := by
    rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion]
    exact ⟨midpointIndex, basePoint_mem_base⟩
  refine ⟨basePoint, ⟨basePoint_mem_removed, basePoint_mem_collar⟩, ?_⟩
  intro point point_mem
  have point_mem_collar := point_mem.2
  rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion] at point_mem_collar
  obtain ⟨index, point_mem_neighborhood⟩ := point_mem_collar
  let neighborhood := candidate.diagonalLocalCollarData oriented index
  have point_height_pos : 0 < candidate.removedHeight point :=
    (neighborhood.mem_removed_iff_height_pos point_mem_neighborhood).mp point_mem.1
  have midpoint_mem_neighborhood :
      candidate.diagonalMidpoint ∈ neighborhood.carrier :=
    neighborhood.joiningSegment_subset (left_mem_segment ℝ _ _)
  have midpoint_mem_intersection : candidate.diagonalMidpoint ∈
      neighborhood.carrier ∩ baseNeighborhood.carrier :=
    ⟨midpoint_mem_neighborhood, midpoint_mem_base⟩
  obtain ⟨bridge, bridge_mem_intersection, bridge_height_pos⟩ :=
    (candidate.exists_height_pos_neg_of_isOpen_mem_midpoint
      (neighborhood.carrier_isOpen.inter baseNeighborhood.carrier_isOpen)
      midpoint_mem_intersection).1
  have neighborhood_positive_isConvex : Convex ℝ
      (neighborhood.carrier ∩ {point | 0 < candidate.removedHeight point}) := by
    exact neighborhood.carrier_isConvex.inter <|
      (convex_Ioi (0 : ℝ)).affine_preimage
        (candidate.removedTriangleBasis.coord 1)
  have base_positive_isConvex : Convex ℝ
      (baseNeighborhood.carrier ∩ {point | 0 < candidate.removedHeight point}) := by
    exact baseNeighborhood.carrier_isConvex.inter <|
      (convex_Ioi (0 : ℝ)).affine_preimage
        (candidate.removedTriangleBasis.coord 1)
  have neighborhood_positive_subset :
      neighborhood.carrier ∩ {point | 0 < candidate.removedHeight point} ⊆
        polygonInside (removedLastTriangle (rotatePolygon polygon shift)) ∩
          candidate.diagonalCollar oriented := by
    intro member member_mem
    refine ⟨(neighborhood.mem_removed_iff_height_pos member_mem.1).mpr member_mem.2, ?_⟩
    rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion]
    exact ⟨index, member_mem.1⟩
  have base_positive_subset :
      baseNeighborhood.carrier ∩ {point | 0 < candidate.removedHeight point} ⊆
        polygonInside (removedLastTriangle (rotatePolygon polygon shift)) ∩
          candidate.diagonalCollar oriented := by
    intro member member_mem
    refine ⟨(baseNeighborhood.mem_removed_iff_height_pos member_mem.1).mpr member_mem.2,
      ?_⟩
    rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion]
    exact ⟨midpointIndex, member_mem.1⟩
  have base_to_bridge : JoinedIn
      (polygonInside (removedLastTriangle (rotatePolygon polygon shift)) ∩
        candidate.diagonalCollar oriented) basePoint bridge :=
    JoinedIn.of_segment_subset <|
      (base_positive_isConvex.segment_subset
        ⟨basePoint_mem_base, basePoint_height_pos⟩
        ⟨bridge_mem_intersection.2, bridge_height_pos⟩).trans
          base_positive_subset
  have point_to_bridge : JoinedIn
      (polygonInside (removedLastTriangle (rotatePolygon polygon shift)) ∩
        candidate.diagonalCollar oriented) point bridge :=
    JoinedIn.of_segment_subset <|
      (neighborhood_positive_isConvex.segment_subset
        ⟨point_mem_neighborhood, point_height_pos⟩
        ⟨bridge_mem_intersection.1, bridge_height_pos⟩).trans
          neighborhood_positive_subset
  exact base_to_bridge.trans point_to_bridge.symm

theorem RotatedExtremeVertexData.dropInside_inter_diagonalCollar_isPathConnected
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift)) :
    IsPathConnected
      (polygonInside (dropLastPolygon (rotatePolygon polygon shift)) ∩
        candidate.diagonalCollar oriented) := by
  let diagonal := openSegment ℝ
    (rotatePolygon polygon shift (Fin.last n).castSucc)
    (rotatePolygon polygon shift 0)
  let midpointIndex : {point // point ∈ diagonal} :=
    ⟨candidate.diagonalMidpoint,
      candidate.diagonalMidpoint_mem_openDiagonal⟩
  let baseNeighborhood := candidate.diagonalLocalCollarData oriented midpointIndex
  have midpoint_mem_base : candidate.diagonalMidpoint ∈ baseNeighborhood.carrier :=
    baseNeighborhood.joiningSegment_subset (left_mem_segment ℝ _ _)
  obtain ⟨basePoint, basePoint_mem_base, basePoint_height_neg⟩ :=
    (candidate.exists_height_pos_neg_of_isOpen_mem_midpoint
      baseNeighborhood.carrier_isOpen midpoint_mem_base).2
  have basePoint_mem_drop : basePoint ∈
      polygonInside (dropLastPolygon (rotatePolygon polygon shift)) :=
    (baseNeighborhood.mem_drop_iff_height_neg basePoint_mem_base).mpr
      basePoint_height_neg
  have basePoint_mem_collar : basePoint ∈ candidate.diagonalCollar oriented := by
    rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion]
    exact ⟨midpointIndex, basePoint_mem_base⟩
  refine ⟨basePoint, ⟨basePoint_mem_drop, basePoint_mem_collar⟩, ?_⟩
  intro point point_mem
  have point_mem_collar := point_mem.2
  rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion] at point_mem_collar
  obtain ⟨index, point_mem_neighborhood⟩ := point_mem_collar
  let neighborhood := candidate.diagonalLocalCollarData oriented index
  have point_height_neg : candidate.removedHeight point < 0 :=
    (neighborhood.mem_drop_iff_height_neg point_mem_neighborhood).mp point_mem.1
  have midpoint_mem_neighborhood :
      candidate.diagonalMidpoint ∈ neighborhood.carrier :=
    neighborhood.joiningSegment_subset (left_mem_segment ℝ _ _)
  have midpoint_mem_intersection : candidate.diagonalMidpoint ∈
      neighborhood.carrier ∩ baseNeighborhood.carrier :=
    ⟨midpoint_mem_neighborhood, midpoint_mem_base⟩
  obtain ⟨bridge, bridge_mem_intersection, bridge_height_neg⟩ :=
    (candidate.exists_height_pos_neg_of_isOpen_mem_midpoint
      (neighborhood.carrier_isOpen.inter baseNeighborhood.carrier_isOpen)
      midpoint_mem_intersection).2
  have neighborhood_negative_isConvex : Convex ℝ
      (neighborhood.carrier ∩ {point | candidate.removedHeight point < 0}) := by
    exact neighborhood.carrier_isConvex.inter <|
      (convex_Iio (0 : ℝ)).affine_preimage
        (candidate.removedTriangleBasis.coord 1)
  have base_negative_isConvex : Convex ℝ
      (baseNeighborhood.carrier ∩ {point | candidate.removedHeight point < 0}) := by
    exact baseNeighborhood.carrier_isConvex.inter <|
      (convex_Iio (0 : ℝ)).affine_preimage
        (candidate.removedTriangleBasis.coord 1)
  have neighborhood_negative_subset :
      neighborhood.carrier ∩ {point | candidate.removedHeight point < 0} ⊆
        polygonInside (dropLastPolygon (rotatePolygon polygon shift)) ∩
          candidate.diagonalCollar oriented := by
    intro member member_mem
    refine ⟨(neighborhood.mem_drop_iff_height_neg member_mem.1).mpr member_mem.2, ?_⟩
    rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion]
    exact ⟨index, member_mem.1⟩
  have base_negative_subset :
      baseNeighborhood.carrier ∩ {point | candidate.removedHeight point < 0} ⊆
        polygonInside (dropLastPolygon (rotatePolygon polygon shift)) ∩
          candidate.diagonalCollar oriented := by
    intro member member_mem
    refine ⟨(baseNeighborhood.mem_drop_iff_height_neg member_mem.1).mpr member_mem.2,
      ?_⟩
    rw [RotatedExtremeVertexData.diagonalCollar, Set.mem_iUnion]
    exact ⟨midpointIndex, member_mem.1⟩
  have base_to_bridge : JoinedIn
      (polygonInside (dropLastPolygon (rotatePolygon polygon shift)) ∩
        candidate.diagonalCollar oriented) basePoint bridge :=
    JoinedIn.of_segment_subset <|
      (base_negative_isConvex.segment_subset
        ⟨basePoint_mem_base, basePoint_height_neg⟩
        ⟨bridge_mem_intersection.2, bridge_height_neg⟩).trans
          base_negative_subset
  have point_to_bridge : JoinedIn
      (polygonInside (dropLastPolygon (rotatePolygon polygon shift)) ∩
        candidate.diagonalCollar oriented) point bridge :=
    JoinedIn.of_segment_subset <|
      (neighborhood_negative_isConvex.segment_subset
        ⟨point_mem_neighborhood, point_height_neg⟩
        ⟨bridge_mem_intersection.1, bridge_height_neg⟩).trans
          neighborhood_negative_subset
  exact base_to_bridge.trans point_to_bridge.symm

noncomputable def RotatedExtremeVertexData.dropLastEarData_of_oriented {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (oriented : DropLastOrientedData (rotatePolygon polygon shift)) :
    DropLastEarData (rotatePolygon polygon shift) := {
  toDropLastOrientedData := oriented
  collar := candidate.diagonalCollar oriented
  collar_isOpen := candidate.diagonalCollar_isOpen oriented
  collar_isSimplyConnected := candidate.diagonalCollar_isSimplyConnected oriented
  collar_subset_inside := candidate.diagonalCollar_subset_inside oriented
  diagonal_subset_collar := candidate.openDiagonal_subset_diagonalCollar oriented
  drop_collar_inter_isPathConnected :=
    candidate.dropInside_inter_diagonalCollar_isPathConnected oriented
  removed_collar_inter_isPathConnected :=
    candidate.removedInside_inter_diagonalCollar_isPathConnected oriented }

noncomputable def RotatedExtremeVertexData.dropLastEarData_of_emptyInteriorBoundary
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon)
    (two_le : 2 ≤ n)
    (diagonal_disjoint :
      Disjoint
        (openSegment ℝ
          (rotatePolygon polygon shift (Fin.last n).castSucc)
          (rotatePolygon polygon shift 0))
        ((rotatePolygon polygon shift).boundary ℝ))
    (triangleInterior_disjoint_boundary :
      Disjoint (interior candidate.removedTriangle.closedInterior)
        ((rotatePolygon polygon shift).boundary ℝ)) :
    DropLastEarData (rotatePolygon polygon shift) :=
  candidate.dropLastEarData_of_oriented <|
    candidate.dropLastOrientedData_of_emptyInteriorBoundary simple two_le
      diagonal_disjoint triangleInterior_disjoint_boundary

theorem RotatedExtremeVertexData.dropLastEarData_or_exists_visibleBlocker
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    (candidate : RotatedExtremeVertexData polygon shift)
    (simple : SimplePolygonData polygon)
    (two_le : 2 ≤ n) :
    Nonempty (DropLastEarData (rotatePolygon polygon shift)) ∨
      ∃ blocker : RemovedTriangleHighestVertexData candidate,
        Disjoint
          (openSegment ℝ
            (rotatePolygon polygon shift (Fin.last (n + 1)))
            (rotatePolygon polygon shift blocker.index))
          ((rotatePolygon polygon shift).boundary ℝ) := by
  rcases candidate.openDiagonal_disjoint_boundary_or_exists_visibleBlocker
      simple two_le with diagonal_disjoint | ⟨blocker, blocker_visible⟩
  · rcases candidate.emptyInteriorBoundary_or_exists_visibleBlocker simple with
      ⟨_, triangleInterior_disjoint_boundary⟩ |
        ⟨blocker, _, blocker_visible⟩
    · exact Or.inl ⟨candidate.dropLastEarData_of_emptyInteriorBoundary
        simple two_le diagonal_disjoint triangleInterior_disjoint_boundary⟩
    · exact Or.inr ⟨blocker, blocker_visible⟩
  · exact Or.inr ⟨blocker, blocker_visible⟩

theorem DropLastEarData.dropLast_simple {n : ℕ}
    {polygon : Polygon Plane (n + 2)} (ear : DropLastEarData polygon)
    (simple : SimplePolygonData polygon) :
    SimplePolygonData (dropLastPolygon polygon) :=
  simple.dropLast ear.two_le ear.toDropLastOrientedData.toDropLastDiagonalData

theorem DropLastEarData.removed_simple {n : ℕ}
    {polygon : Polygon Plane (n + 2)} (ear : DropLastEarData polygon) :
    SimplePolygonData (removedLastTriangle polygon) :=
  simplePolygonData_three_of_hasNondegenerateVertices ear.removed_nondegenerate

noncomputable def DropLastEarData.removedTriangleJordanData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} (ear : DropLastEarData polygon) :
    PolygonJordanData (removedLastTriangle polygon) := by
  let triangle :=
    (removedLastTriangle polygon).toTriangle ℝ ear.removed_nondegenerate
  have triangle_polygon : triangle.toPolygon = removedLastTriangle polygon :=
    Polygon.toTriangle_toPolygon _ ear.removed_nondegenerate
  rw [← triangle_polygon]
  exact planarTrianglePolygonJordanData triangle

theorem DropLastEarData.drop_inside_disjoint_removed_inside {n : ℕ}
    {polygon : Polygon Plane (n + 2)} (ear : DropLastEarData polygon) :
    Disjoint (polygonInside (dropLastPolygon polygon))
      (polygonInside (removedLastTriangle polygon)) := by
  rw [Set.disjoint_left]
  intro point point_mem_drop point_mem_removed
  have point_mem_polygon : point ∈ polygonInside polygon :=
    ear.drop_inside_subset point_mem_drop
  have point_not_boundary : point ∉ polygon.boundary ℝ := point_mem_polygon.1
  have point_not_drop_boundary :
      point ∉ (dropLastPolygon polygon).boundary ℝ := point_mem_drop.1
  have parity_xor :=
    (mem_polygonInside_iff_xor_dropLast_removedLastTriangle polygon
      point_not_boundary point_not_drop_boundary).mp point_mem_polygon
  rcases parity_xor with ⟨_, point_not_removed⟩ | ⟨_, point_not_drop⟩
  · exact point_not_removed point_mem_removed
  · exact point_not_drop point_mem_drop

theorem DropLastEarData.polygonInside_eq {n : ℕ}
    {polygon : Polygon Plane (n + 2)} (ear : DropLastEarData polygon) :
    polygonInside polygon =
      polygonInside (dropLastPolygon polygon) ∪
        polygonInside (removedLastTriangle polygon) ∪
          openSegment ℝ (polygon (Fin.last n).castSucc) (polygon 0) := by
  ext point
  constructor
  · intro point_mem_polygon
    have point_not_boundary : point ∉ polygon.boundary ℝ := point_mem_polygon.1
    by_cases point_mem_drop_boundary :
        point ∈ (dropLastPolygon polygon).boundary ℝ
    · exact Or.inr
        (mem_open_dropLastDiagonal_of_mem_dropLast_boundary_of_not_mem_boundary
          point_mem_drop_boundary point_not_boundary)
    · have parity_xor :=
        (mem_polygonInside_iff_xor_dropLast_removedLastTriangle polygon
          point_not_boundary point_mem_drop_boundary).mp point_mem_polygon
      rcases parity_xor with ⟨point_mem_drop, _⟩ | ⟨point_mem_removed, _⟩
      · exact Or.inl (Or.inl point_mem_drop)
      · exact Or.inl (Or.inr point_mem_removed)
  · rintro ((point_mem_drop | point_mem_removed) | point_mem_diagonal)
    · exact ear.drop_inside_subset point_mem_drop
    · exact ear.removed_inside_subset point_mem_removed
    · exact ear.diagonal_interior_subset point_mem_diagonal

theorem DropLastEarData.polygonInside_isSimplyConnected {n : ℕ}
    {polygon : Polygon Plane (n + 2)} (ear : DropLastEarData polygon)
    (drop_isSimplyConnected :
      IsSimplyConnected (polygonInside (dropLastPolygon polygon))) :
    IsSimplyConnected (polygonInside polygon) := by
  let dropSide := polygonInside (dropLastPolygon polygon) ∪ ear.collar
  let removedSide := polygonInside (removedLastTriangle polygon) ∪ ear.collar
  have dropSide_isSimplyConnected : IsSimplyConnected dropSide := by
    exact isSimplyConnected_union_of_isOpen
      (polygonInside_isOpen _ ) ear.collar_isOpen drop_isSimplyConnected
      ear.collar_isSimplyConnected ear.drop_collar_inter_isPathConnected
  have removedSide_isSimplyConnected : IsSimplyConnected removedSide := by
    exact isSimplyConnected_union_of_isOpen
      (polygonInside_isOpen _) ear.collar_isOpen
      ear.removedTriangleJordanData.inside_isSimplyConnected
      ear.collar_isSimplyConnected ear.removed_collar_inter_isPathConnected
  have sides_inter : dropSide ∩ removedSide = ear.collar := by
    rw [Set.ext_iff]
    intro point
    constructor
    · rintro ⟨point_mem_drop | point_mem_collar,
          point_mem_removed | point_mem_collar'⟩
      · exact (Set.disjoint_left.mp ear.drop_inside_disjoint_removed_inside
          point_mem_drop point_mem_removed).elim
      · exact point_mem_collar'
      · exact point_mem_collar
      · exact point_mem_collar
    · intro point_mem_collar
      exact ⟨Or.inr point_mem_collar, Or.inr point_mem_collar⟩
  have sides_cover : polygonInside polygon = dropSide ∪ removedSide := by
    rw [Set.ext_iff]
    intro point
    constructor
    · intro point_mem
      rw [ear.polygonInside_eq] at point_mem
      rcases point_mem with ((point_mem_drop | point_mem_removed) | point_mem_diagonal)
      · exact Or.inl (Or.inl point_mem_drop)
      · exact Or.inr (Or.inl point_mem_removed)
      · exact Or.inl (Or.inr (ear.diagonal_subset_collar point_mem_diagonal))
    · intro point_mem
      simp only [dropSide, removedSide, Set.mem_union] at point_mem
      rcases point_mem with ((point_mem_drop | point_mem_collar) |
        (point_mem_removed | point_mem_collar))
      · exact ear.drop_inside_subset point_mem_drop
      · exact ear.collar_subset_inside point_mem_collar
      · exact ear.removed_inside_subset point_mem_removed
      · exact ear.collar_subset_inside point_mem_collar
  rw [sides_cover]
  exact isSimplyConnected_union_of_isOpen
    ((polygonInside_isOpen _).union ear.collar_isOpen)
    ((polygonInside_isOpen _).union ear.collar_isOpen)
    dropSide_isSimplyConnected removedSide_isSimplyConnected
    (sides_inter ▸ ear.collar_isSimplyConnected.isPathConnected)

structure VisibleDiagonalChainData {vertexCount chainDegree : ℕ}
    (polygon : Polygon Plane vertexCount) where
  index : Fin (chainDegree + 1) → Fin vertexCount
  two_le : 2 ≤ chainDegree
  index_injective : Function.Injective index
  rotate_index : ∀ edge : Fin (chainDegree + 1), edge ≠ Fin.last chainDegree →
    index (finRotate (chainDegree + 1) edge) = finRotate vertexCount (index edge)
  diagonal_disjoint :
    Disjoint
      (openSegment ℝ
        (polygon (index (Fin.last chainDegree)))
        (polygon (index 0)))
      (polygon.boundary ℝ)

theorem SimplePolygonData.polygonInside_nonempty {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon) :
    (polygonInside polygon).Nonempty := by
  have three_le : 3 ≤ vertexCount := simple.three_le
  obtain ⟨n, vertexCount_eq⟩ : ∃ n, vertexCount = n + 2 := by
    exact ⟨vertexCount - 2, by omega⟩
  subst vertexCount
  obtain ⟨shift, candidate⟩ := simple.exists_rotatedExtremeVertexData
  obtain ⟨cap⟩ := candidate.exists_strictSupportingCapData simple
  have cap_inside_nonempty :=
    (cap.upperCap_meets_parityRegions candidate simple).1
  rw [rotatePolygon_polygonInside] at cap_inside_nonempty
  exact cap_inside_nonempty.mono Set.inter_subset_right

theorem SimplePolygonData.polygonRegions_isConnected {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon) :
    IsConnected (polygonInside polygon) ∧ IsConnected (polygonOutside polygon) := by
  exact isConnected_both_of_open_partition_of_component_card_eq_two
    (polygonInside_isOpen polygon) (polygonOutside_isOpen polygon)
    (polygonInside_union_polygonOutside polygon).symm
    (polygonInside_disjoint_polygonOutside polygon)
    simple.polygonInside_nonempty (polygonOutside_nonempty polygon)
    simple.polygonBoundary_component_card_eq_two

theorem mem_polygonOutside_of_bound_le_planeY {vertexCount : ℕ}
    (polygon : Polygon Plane vertexCount) {point : Plane}
    (point_above : polygonCoordinateBound polygon ≤ planeY point) :
    point ∈ polygonOutside polygon := by
  refine ⟨?_, not_polygonParity_of_bound_le_planeY polygon point_above⟩
  intro point_mem_boundary
  have point_below :=
    (polygonBoundary_subset_coordinateBox polygon point_mem_boundary).2.2.2
  exact (not_lt_of_ge point_above point_below).elim

theorem SimplePolygonData.polygonOutside_eq_normalizedPolygonOutside
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    polygonOutside polygon = normalizedPolygonOutside polygon := by
  let sheared := shearPolygon (polygonShearSlope polygon) polygon
  let height := max (polygonCoordinateBound polygon)
    (polygonCoordinateBound sheared)
  let point : Plane := EuclideanSpace.single (1 : Fin 2) height
  have point_planeX : planeX point = 0 := by
    simp [point, planeX]
  have point_planeY : planeY point = height := by
    simp [point, planeY]
  have point_mem_original : point ∈ polygonOutside polygon := by
    apply mem_polygonOutside_of_bound_le_planeY
    rw [point_planeY]
    exact le_max_left _ _
  have point_mem_normalized : point ∈ normalizedPolygonOutside polygon := by
    change planeShear (polygonShearSlope polygon) point ∈ polygonOutside sheared
    apply mem_polygonOutside_of_bound_le_planeY
    rw [planeShear_planeY, point_planeX, mul_zero, add_zero, point_planeY]
    exact le_max_right _ _
  have original_subset_complement :
      polygonOutside polygon ⊆ (polygon.boundary ℝ)ᶜ := fun _ point_mem =>
    point_mem.1
  have normalized_subset_complement :
      normalizedPolygonOutside polygon ⊆ (polygon.boundary ℝ)ᶜ := by
    intro candidate candidate_mem
    rw [normalizedPolygon_complement_eq polygon]
    exact Or.inr candidate_mem
  apply Set.Subset.antisymm
  · exact simple.polygonRegions_isConnected.2.isPreconnected.subset_right_of_subset_union
      (normalizedPolygonInside_isOpen polygon)
      (normalizedPolygonOutside_isOpen polygon)
      (normalizedPolygonInside_disjoint_outside polygon)
      (by
        intro candidate candidate_mem
        rw [← normalizedPolygon_complement_eq polygon]
        exact original_subset_complement candidate_mem)
      ⟨point, point_mem_original, point_mem_normalized⟩
  · exact simple.normalizedRegions_isConnected.2.isPreconnected.subset_right_of_subset_union
      (polygonInside_isOpen polygon) (polygonOutside_isOpen polygon)
      (polygonInside_disjoint_polygonOutside polygon)
      (by
        intro candidate candidate_mem
        rw [polygonInside_union_polygonOutside polygon]
        exact normalized_subset_complement candidate_mem)
      ⟨point, point_mem_normalized, point_mem_original⟩

theorem SimplePolygonData.frontier_polygonOutside_eq_boundary
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    frontier (polygonOutside polygon) = polygon.boundary ℝ := by
  rw [simple.polygonOutside_eq_normalizedPolygonOutside,
    simple.frontier_normalizedOutside_eq_boundary]
theorem SimplePolygonData.polygonInside_eq_normalizedPolygonInside
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    polygonInside polygon = normalizedPolygonInside polygon := by
  apply Set.Subset.antisymm
  · intro point point_mem
    have point_mem_complement : point ∈ (polygon.boundary ℝ)ᶜ := point_mem.1
    rw [normalizedPolygon_complement_eq polygon] at point_mem_complement
    rcases point_mem_complement with point_mem_normalized | point_mem_normalized_outside
    · exact point_mem_normalized
    · have point_mem_outside : point ∈ polygonOutside polygon := by
        rw [simple.polygonOutside_eq_normalizedPolygonOutside]
        exact point_mem_normalized_outside
      exact (Set.disjoint_left.mp (polygonInside_disjoint_polygonOutside polygon)
        point_mem point_mem_outside).elim
  · intro point point_mem
    have point_mem_complement : point ∈ (polygon.boundary ℝ)ᶜ := by
      rw [normalizedPolygon_complement_eq polygon]
      exact Or.inl point_mem
    rw [← polygonInside_union_polygonOutside polygon] at point_mem_complement
    rcases point_mem_complement with point_mem_inside | point_mem_outside
    · exact point_mem_inside
    · have point_mem_normalized_outside : point ∈ normalizedPolygonOutside polygon := by
        rw [← simple.polygonOutside_eq_normalizedPolygonOutside]
        exact point_mem_outside
      exact (Set.disjoint_left.mp (normalizedPolygonInside_disjoint_outside polygon)
        point_mem point_mem_normalized_outside).elim

theorem SimplePolygonData.frontier_polygonInside_eq_boundary
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    frontier (polygonInside polygon) = polygon.boundary ℝ := by
  rw [simple.polygonInside_eq_normalizedPolygonInside,
    simple.frontier_normalizedInside_eq_boundary]


def VisibleDiagonalChainData.toPolygon {vertexCount chainDegree : ℕ}
    {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon) :
    Polygon Plane (chainDegree + 1) :=
  ⟨fun index ↦ polygon (chain.index index)⟩

@[simp] theorem VisibleDiagonalChainData.toPolygon_apply {vertexCount chainDegree : ℕ}
    {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon)
    (index : Fin (chainDegree + 1)) :
    chain.toPolygon index = polygon (chain.index index) :=
  rfl

theorem VisibleDiagonalChainData.edgeSet_of_ne_last {vertexCount chainDegree : ℕ}
    {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon)
    {edge : Fin (chainDegree + 1)} (edge_ne_last : edge ≠ Fin.last chainDegree) :
    chain.toPolygon.edgeSet ℝ edge = polygon.edgeSet ℝ (chain.index edge) := by
  rw [Polygon.edgeSet, Polygon.edgeSet, chain.toPolygon_apply,
    chain.toPolygon_apply, chain.rotate_index edge edge_ne_last]

theorem VisibleDiagonalChainData.edgeSet_last {vertexCount chainDegree : ℕ}
    {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon) :
    chain.toPolygon.edgeSet ℝ (Fin.last chainDegree) =
      affineSegment ℝ
        (polygon (chain.index (Fin.last chainDegree)))
        (polygon (chain.index 0)) := by
  rw [Polygon.edgeSet, chain.toPolygon_apply, finRotate_last,
    chain.toPolygon_apply]

@[simp] theorem VisibleDiagonalChainData.edgeCrossesHalfOpen_of_ne_last
    {vertexCount chainDegree : ℕ} {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon)
    (point : Plane) {edge : Fin (chainDegree + 1)}
    (edge_ne_last : edge ≠ Fin.last chainDegree) :
    edgeCrossesHalfOpen chain.toPolygon point edge ↔
      edgeCrossesHalfOpen polygon point (chain.index edge) := by
  rw [edgeCrossesHalfOpen, edgeCrossesHalfOpen, chain.toPolygon_apply,
    chain.toPolygon_apply, chain.rotate_index edge edge_ne_last]

@[simp] theorem VisibleDiagonalChainData.edgeCrossesHalfOpen_last
    {vertexCount chainDegree : ℕ} {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon)
    (point : Plane) :
    edgeCrossesHalfOpen chain.toPolygon point (Fin.last chainDegree) ↔
      halfOpenSegmentCrosses
        (polygon (chain.index (Fin.last chainDegree)))
        (polygon (chain.index 0)) point := by
  rw [edgeCrossesHalfOpen, chain.toPolygon_apply, finRotate_last,
    chain.toPolygon_apply]

private theorem fin_sum_split_before_last {M : Type} [AddCommMonoid M]
    {n : ℕ} (f : Fin (n + 2) → M) (split : Fin (n + 2)) :
    (∑ index, f index) =
      f (Fin.last (n + 1)) +
        (∑ index : Fin split.val, f ⟨index.val, by omega⟩) +
        ∑ index : Fin (n + 1 - split.val),
          f ⟨split.val + index.val, by omega⟩ := by
  let g : ℕ → M := fun index =>
    if index_lt : index < n + 2 then f ⟨index, index_lt⟩ else 0
  have first_eq :
      (∑ index : Fin (n + 1), f index.castSucc) =
        ∑ index ∈ Finset.range (n + 1), g index := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro index _
    rw [show g index.val = f ⟨index.val, by omega⟩ by
      dsimp [g]
      rw [dif_pos (by omega)]]
    congr 1
  have lower_eq :
      (∑ index : Fin split.val, f ⟨index.val, by omega⟩) =
        ∑ index ∈ Finset.range split.val, g index := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro index _
    simp only [g, show index.val < n + 2 by omega, ↓reduceDIte]
  have upper_eq :
      (∑ index : Fin (n + 1 - split.val),
          f ⟨split.val + index.val, by omega⟩) =
        ∑ index ∈ Finset.range (n + 1 - split.val),
          g (split.val + index) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro index _
    simp only [g, show split.val + index.val < n + 2 by omega, ↓reduceDIte]
  rw [Fin.sum_univ_castSucc, first_eq, lower_eq, upper_eq]
  have range_split :
      (∑ index ∈ Finset.range (n + 1), g index) =
        (∑ index ∈ Finset.range split.val, g index) +
          ∑ index ∈ Finset.range (n + 1 - split.val),
            g (split.val + index) := by
    have split_sum :=
      Finset.sum_range_add g split.val (n + 1 - split.val)
    rw [show split.val + (n + 1 - split.val) = n + 1 by omega] at split_sum
    exact split_sum
  rw [range_split]
  ac_rfl

theorem VisibleDiagonalChainData.edgeSet_inter_diagonal {vertexCount chainDegree : ℕ}
    {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon)
    (simple : SimplePolygonData polygon) {edge : Fin (chainDegree + 1)}
    (edge_ne_last : edge ≠ Fin.last chainDegree) :
    polygon.edgeSet ℝ (chain.index edge) ∩
        affineSegment ℝ
          (polygon (chain.index (Fin.last chainDegree)))
          (polygon (chain.index 0)) =
      if finRotate (chainDegree + 1) edge = Fin.last chainDegree then
        {polygon (chain.index (Fin.last chainDegree))}
      else if finRotate (chainDegree + 1) (Fin.last chainDegree) = edge then
        {polygon (chain.index edge)}
      else ∅ := by
  let last := Fin.last chainDegree
  have two_le : 2 ≤ chainDegree := chain.two_le
  have chainDegree_pos : 0 < chainDegree := by omega
  have rotate_zero : finRotate (chainDegree + 1) (0 : Fin (chainDegree + 1)) =
      (⟨1, by omega⟩ : Fin (chainDegree + 1)) :=
    finRotate_of_lt chainDegree_pos
  have rotate_zero_ne_last :
      finRotate (chainDegree + 1) (0 : Fin (chainDegree + 1)) ≠ last := by
    rw [rotate_zero]
    intro indices_eq
    have values_eq := congrArg Fin.val indices_eq
    simp only [last, Fin.val_last] at values_eq
    omega
  have last_mem_edge_iff :
      polygon (chain.index last) ∈ polygon.edgeSet ℝ (chain.index edge) ↔
        finRotate (chainDegree + 1) edge = last := by
    rw [simple.vertex_mem_edgeSet_iff]
    constructor
    · rintro (last_eq_edge | rotate_edge_eq_last)
      · exact (edge_ne_last (chain.index_injective last_eq_edge.symm)).elim
      · apply chain.index_injective
        rw [chain.rotate_index edge edge_ne_last]
        exact rotate_edge_eq_last
    · intro rotate_edge_eq_last
      exact Or.inr (by
        rw [← chain.rotate_index edge edge_ne_last, rotate_edge_eq_last])
  have zero_mem_edge_iff :
      polygon (chain.index 0) ∈ polygon.edgeSet ℝ (chain.index edge) ↔ edge = 0 := by
    rw [simple.vertex_mem_edgeSet_iff]
    constructor
    · rintro (zero_eq_edge | rotate_edge_eq_zero)
      · exact chain.index_injective zero_eq_edge.symm
      · have rotate_local_eq_zero : finRotate (chainDegree + 1) edge = 0 := by
          apply chain.index_injective
          rw [chain.rotate_index edge edge_ne_last]
          exact rotate_edge_eq_zero
        have edge_eq_last : edge = last := by
          apply (finRotate (chainDegree + 1)).injective
          rw [rotate_local_eq_zero, finRotate_last]
        exact (edge_ne_last edge_eq_last).elim
    · rintro rfl
      exact Or.inl rfl
  have intersection_subset_endpoints :
      polygon.edgeSet ℝ (chain.index edge) ∩
          affineSegment ℝ (polygon (chain.index last)) (polygon (chain.index 0)) ⊆
        {polygon (chain.index last), polygon (chain.index 0)} := by
    rintro point ⟨point_mem_edge, point_mem_diagonal⟩
    by_cases point_eq_last : point = polygon (chain.index last)
    · exact Set.mem_insert_iff.mpr (Or.inl point_eq_last)
    by_cases point_eq_zero : point = polygon (chain.index 0)
    · exact Set.mem_insert_iff.mpr
        (Or.inr (Set.mem_singleton_iff.mpr point_eq_zero))
    exfalso
    have point_mem_openDiagonal : point ∈ openSegment ℝ
        (polygon (chain.index last)) (polygon (chain.index 0)) := by
      apply mem_openSegment_of_ne_left_right
        (Ne.symm point_eq_last) (Ne.symm point_eq_zero)
      rwa [affineSegment_eq_segment] at point_mem_diagonal
    apply Set.disjoint_left.mp chain.diagonal_disjoint point_mem_openDiagonal
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem (chain.index edge) point_mem_edge
  by_cases incoming : finRotate (chainDegree + 1) edge = last
  · rw [if_pos incoming]
    apply Set.Subset.antisymm
    · intro point point_mem
      rcases Set.mem_insert_iff.mp (intersection_subset_endpoints point_mem) with
        point_eq_last | point_eq_zero
      · exact Set.mem_singleton_iff.mpr point_eq_last
      · have point_eq_zero' := Set.mem_singleton_iff.mp point_eq_zero
        have edge_eq_zero : edge = 0 :=
          zero_mem_edge_iff.mp (point_eq_zero' ▸ point_mem.1)
        subst edge
        exact (rotate_zero_ne_last incoming).elim
    · rintro point point_eq
      have point_eq_last := Set.mem_singleton_iff.mp point_eq
      subst point
      refine ⟨last_mem_edge_iff.mpr incoming, ?_⟩
      rw [affineSegment_eq_segment]
      exact left_mem_segment ℝ _ _
  · rw [if_neg incoming]
    by_cases outgoing : finRotate (chainDegree + 1) last = edge
    · rw [if_pos outgoing]
      have edge_eq_zero : edge = 0 := by
        simpa only [last, finRotate_last] using outgoing.symm
      apply Set.Subset.antisymm
      · intro point point_mem
        rcases Set.mem_insert_iff.mp (intersection_subset_endpoints point_mem) with
          point_eq_last | point_eq_zero
        · have last_mem := point_eq_last ▸ point_mem.1
          exact (incoming (last_mem_edge_iff.mp last_mem)).elim
        · have point_eq_zero' := Set.mem_singleton_iff.mp point_eq_zero
          exact Set.mem_singleton_iff.mpr (by
            simpa only [edge_eq_zero] using point_eq_zero')
      · intro point point_mem
        have point_eq_zero : point = polygon (chain.index 0) := by
          rw [Set.mem_singleton_iff] at point_mem
          simpa only [edge_eq_zero] using point_mem
        rw [point_eq_zero]
        refine ⟨zero_mem_edge_iff.mpr edge_eq_zero, ?_⟩
        rw [affineSegment_eq_segment]
        exact right_mem_segment ℝ _ _
    · rw [if_neg outgoing]
      apply Set.Subset.antisymm
      · intro point point_mem
        rcases Set.mem_insert_iff.mp (intersection_subset_endpoints point_mem) with
          point_eq_last | point_eq_zero
        · have last_mem := point_eq_last ▸ point_mem.1
          exact (incoming (last_mem_edge_iff.mp last_mem)).elim
        · have point_eq_zero' := Set.mem_singleton_iff.mp point_eq_zero
          have edge_eq_zero : edge = 0 :=
            zero_mem_edge_iff.mp (point_eq_zero' ▸ point_mem.1)
          apply outgoing
          simp only [last, finRotate_last, edge_eq_zero]
      · exact Set.empty_subset _

theorem VisibleDiagonalChainData.simple {vertexCount chainDegree : ℕ}
    {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon)
    (simple : SimplePolygonData polygon) :
    SimplePolygonData chain.toPolygon := by
  have two_le : 2 ≤ chainDegree := chain.two_le
  have chainDegree_pos : 0 < chainDegree := by omega
  have chain_vertices_injective : Function.Injective chain.toPolygon :=
    simple.vertices_injective.comp chain.index_injective
  refine {
    three_le := by omega
    vertices_injective := chain_vertices_injective
    edges_nondegenerate := ?_
    edge_intersection := ?_ }
  · intro edge vertices_eq
    have indices_eq := chain_vertices_injective vertices_eq
    by_cases edge_last : edge = Fin.last chainDegree
    · subst edge
      rw [finRotate_last] at indices_eq
      have values_eq := congrArg Fin.val indices_eq
      simp only [Fin.val_last, Fin.val_zero] at values_eq
      omega
    · exact ((lt_finRotate_iff_ne_last edge).mpr edge_last).ne indices_eq
  · intro first second
    by_cases first_last : first = Fin.last chainDegree
    · subst first
      by_cases second_last : second = Fin.last chainDegree
      · subst second
        simp
      · rw [chain.edgeSet_last, chain.edgeSet_of_ne_last second_last,
          Set.inter_comm, chain.edgeSet_inter_diagonal simple second_last]
        rw [if_neg (Ne.symm second_last), finRotate_last]
        by_cases second_zero : second = 0
        · subst second
          have rotate_zero_ne_last :
              finRotate (chainDegree + 1) (0 : Fin (chainDegree + 1)) ≠
                Fin.last chainDegree := by
            have rotate_zero :
                finRotate (chainDegree + 1) (0 : Fin (chainDegree + 1)) =
                  (⟨1, by omega⟩ : Fin (chainDegree + 1)) :=
              finRotate_of_lt chainDegree_pos
            rw [rotate_zero]
            intro indices_eq
            have values_eq := congrArg Fin.val indices_eq
            simp only [Fin.val_last] at values_eq
            omega
          rw [if_neg rotate_zero_ne_last, if_pos rfl, if_pos rfl]
          rfl
        · rw [if_neg (Ne.symm second_zero), if_neg (Ne.symm second_zero)]
          rfl
    · by_cases second_last : second = Fin.last chainDegree
      · subst second
        rw [chain.edgeSet_of_ne_last first_last, chain.edgeSet_last,
          chain.edgeSet_inter_diagonal simple first_last]
        simp [first_last]
      · rw [chain.edgeSet_of_ne_last first_last,
          chain.edgeSet_of_ne_last second_last, simple.edge_intersection]
        rw [← chain.rotate_index first first_last,
          ← chain.rotate_index second second_last]
        simp only [chain.toPolygon_apply, chain.index_injective.eq_iff]

theorem VisibleDiagonalChainData.boundary_subset_boundary_union_diagonal
    {vertexCount chainDegree : ℕ} {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon) :
    chain.toPolygon.boundary ℝ ⊆
      polygon.boundary ℝ ∪
        affineSegment ℝ
          (polygon (chain.index (Fin.last chainDegree)))
          (polygon (chain.index 0)) := by
  intro point point_mem
  rw [Polygon.boundary] at point_mem
  obtain ⟨edge, point_mem_edge⟩ := Set.mem_iUnion.mp point_mem
  by_cases edge_last : edge = Fin.last chainDegree
  · right
    rw [edge_last, chain.edgeSet_last] at point_mem_edge
    exact point_mem_edge
  · left
    rw [chain.edgeSet_of_ne_last edge_last] at point_mem_edge
    rw [Polygon.boundary]
    exact Set.mem_iUnion_of_mem (chain.index edge) point_mem_edge

theorem VisibleDiagonalChainData.polygonOutside_disjoint_boundary
    {vertexCount chainDegree : ℕ} {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon)
    (diagonal_subset_inside :
      openSegment ℝ
          (polygon (chain.index (Fin.last chainDegree)))
          (polygon (chain.index 0)) ⊆
        polygonInside polygon) :
    Disjoint (polygonOutside polygon) (chain.toPolygon.boundary ℝ) := by
  rw [Set.disjoint_left]
  intro point point_mem_outside point_mem_boundary
  rcases chain.boundary_subset_boundary_union_diagonal point_mem_boundary with
    point_mem_original | point_mem_diagonal
  · exact point_mem_outside.1 point_mem_original
  · rw [affineSegment_eq_segment, ← insert_endpoints_openSegment] at point_mem_diagonal
    rcases point_mem_diagonal with point_eq_last | point_eq_zero | point_mem_open
    · subst point
      apply point_mem_outside.1
      rw [Polygon.boundary]
      exact Set.mem_iUnion_of_mem (chain.index (Fin.last chainDegree))
        (left_mem_affineSegment ℝ _ _)
    · subst point
      apply point_mem_outside.1
      rw [Polygon.boundary]
      exact Set.mem_iUnion_of_mem (chain.index 0)
        (left_mem_affineSegment ℝ _ _)
    · exact Set.disjoint_left.mp (polygonInside_disjoint_polygonOutside polygon)
        (diagonal_subset_inside point_mem_open) point_mem_outside

theorem VisibleDiagonalChainData.polygonUpperPoint_mem_toPolygonOutside
    {vertexCount chainDegree : ℕ} {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon)
    (diagonal_subset_inside :
      openSegment ℝ
          (polygon (chain.index (Fin.last chainDegree)))
          (polygon (chain.index 0)) ⊆
        polygonInside polygon) :
    polygonUpperPoint polygon ∈ polygonOutside chain.toPolygon := by
  have point_mem_original := polygonUpperPoint_mem_polygonOutside polygon
  refine ⟨Set.disjoint_left.mp
    (chain.polygonOutside_disjoint_boundary diagonal_subset_inside)
    point_mem_original, ?_⟩
  change ¬polygonParity chain.toPolygon (polygonUpperPoint polygon)
  rw [polygonParity_iff_crossingBitSum_eq_one]
  have no_crossing : ∀ edge,
      ¬edgeCrossesHalfOpen chain.toPolygon (polygonUpperPoint polygon) edge := by
    intro edge
    rw [edgeCrossesHalfOpen, chain.toPolygon_apply, chain.toPolygon_apply]
    apply not_halfOpenSegmentCrosses_of_point_above
    · simpa only [polygonUpperPoint_planeY] using
        (polygon_vertex_planeY_mem_Ioo polygon (chain.index edge)).2
    · simpa only [polygonUpperPoint_planeY] using
        (polygon_vertex_planeY_mem_Ioo polygon
          (chain.index (finRotate (chainDegree + 1) edge))).2
  simp [parityBit, no_crossing]

theorem VisibleDiagonalChainData.polygonOutside_subset_toPolygonOutside
    {vertexCount chainDegree : ℕ} {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon)
    (simple : SimplePolygonData polygon)
    (diagonal_subset_inside :
      openSegment ℝ
          (polygon (chain.index (Fin.last chainDegree)))
          (polygon (chain.index 0)) ⊆
        polygonInside polygon) :
    polygonOutside polygon ⊆ polygonOutside chain.toPolygon := by
  have outside_disjoint_boundary :=
    chain.polygonOutside_disjoint_boundary diagonal_subset_inside
  have outside_cover : polygonOutside polygon ⊆
      polygonInside chain.toPolygon ∪ polygonOutside chain.toPolygon := by
    intro point point_mem
    rw [polygonInside_union_polygonOutside]
    exact Set.disjoint_left.mp outside_disjoint_boundary point_mem
  exact simple.polygonRegions_isConnected.2.isPreconnected.subset_right_of_subset_union
    (polygonInside_isOpen chain.toPolygon) (polygonOutside_isOpen chain.toPolygon)
    (polygonInside_disjoint_polygonOutside chain.toPolygon) outside_cover
    ⟨polygonUpperPoint polygon, polygonUpperPoint_mem_polygonOutside polygon,
      chain.polygonUpperPoint_mem_toPolygonOutside diagonal_subset_inside⟩

theorem VisibleDiagonalChainData.toPolygonInside_subset_polygonInside
    {vertexCount chainDegree : ℕ} {polygon : Polygon Plane vertexCount}
    (chain : VisibleDiagonalChainData (chainDegree := chainDegree) polygon)
    (simple : SimplePolygonData polygon)
    (diagonal_subset_inside :
      openSegment ℝ
          (polygon (chain.index (Fin.last chainDegree)))
          (polygon (chain.index 0)) ⊆
        polygonInside polygon) :
    polygonInside chain.toPolygon ⊆ polygonInside polygon := by
  have original_outside_subset :=
    chain.polygonOutside_subset_toPolygonOutside simple diagonal_subset_inside
  have chain_inside_disjoint_original_boundary :
      Disjoint (polygonInside chain.toPolygon) (polygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro point point_mem_chain point_mem_boundary
    have point_mem_closure : point ∈ closure (polygonOutside polygon) := by
      rw [← simple.frontier_polygonOutside_eq_boundary] at point_mem_boundary
      exact frontier_subset_closure point_mem_boundary
    obtain ⟨nearby, nearby_mem_chain, nearby_mem_original_outside⟩ :=
      mem_closure_iff.mp point_mem_closure (polygonInside chain.toPolygon)
        (polygonInside_isOpen chain.toPolygon) point_mem_chain
    exact Set.disjoint_left.mp
      (polygonInside_disjoint_polygonOutside chain.toPolygon)
      nearby_mem_chain (original_outside_subset nearby_mem_original_outside)
  intro point point_mem_chain
  have point_not_boundary := Set.disjoint_left.mp
    chain_inside_disjoint_original_boundary point_mem_chain
  have point_mem_cover : point ∈ polygonInside polygon ∪ polygonOutside polygon := by
    rw [polygonInside_union_polygonOutside]
    exact point_not_boundary
  rcases point_mem_cover with point_mem_inside | point_mem_outside
  · exact point_mem_inside
  · exact (Set.disjoint_left.mp
      (polygonInside_disjoint_polygonOutside chain.toPolygon)
      point_mem_chain (original_outside_subset point_mem_outside)).elim

theorem RemovedTriangleHighestVertexData.index_ne_zero_of_visible {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    blocker.index ≠ 0 := by
  intro index_eq
  let rotated := rotatePolygon polygon shift
  let point := midpoint ℝ
    (rotated (Fin.last (n + 1))) (rotated blocker.index)
  have point_mem_diagonal : point ∈ openSegment ℝ
      (rotated (Fin.last (n + 1))) (rotated blocker.index) :=
    midpoint_mem_openSegment _ _
  apply Set.disjoint_left.mp visible point_mem_diagonal
  rw [Polygon.boundary]
  apply Set.mem_iUnion_of_mem (Fin.last (n + 1))
  rw [Polygon.edgeSet, finRotate_last, affineSegment_eq_segment]
  rw [index_eq] at point_mem_diagonal
  exact openSegment_subset_segment ℝ _ _ point_mem_diagonal

theorem RemovedTriangleHighestVertexData.index_ne_penultimate_of_visible {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    blocker.index ≠ (Fin.last n).castSucc := by
  intro index_eq
  let rotated := rotatePolygon polygon shift
  let point := midpoint ℝ
    (rotated (Fin.last (n + 1))) (rotated blocker.index)
  have point_mem_diagonal : point ∈ openSegment ℝ
      (rotated (Fin.last (n + 1))) (rotated blocker.index) :=
    midpoint_mem_openSegment _ _
  apply Set.disjoint_left.mp visible point_mem_diagonal
  rw [Polygon.boundary]
  apply Set.mem_iUnion_of_mem (Fin.last n).castSucc
  rw [Polygon.edgeSet, finRotate_penultimate, affineSegment_eq_segment,
    segment_symm ℝ]
  rw [index_eq] at point_mem_diagonal
  exact openSegment_subset_segment ℝ _ _ point_mem_diagonal

theorem RemovedTriangleHighestVertexData.endpointCoords_pos_of_visible {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    0 < candidate.removedTriangleBasis.coord 0
        (rotatePolygon polygon shift blocker.index) ∧
      0 < candidate.removedTriangleBasis.coord 2
        (rotatePolygon polygon shift blocker.index) := by
  let rotated := rotatePolygon polygon shift
  let basis := candidate.removedTriangleBasis
  let point := rotated blocker.index
  have coord_zero_nonneg : 0 ≤ basis.coord 0 point :=
    candidate.removedTriangleCoord_nonneg_of_mem blocker.index_mem 0
  have coord_one_nonneg : 0 ≤ basis.coord 1 point :=
    candidate.removedTriangleCoord_nonneg_of_mem blocker.index_mem 1
  have coord_two_nonneg : 0 ≤ basis.coord 2 point :=
    candidate.removedTriangleCoord_nonneg_of_mem blocker.index_mem 2
  have coord_sum : basis.coord 0 point + basis.coord 1 point + basis.coord 2 point = 1 := by
    simpa only [Fin.sum_univ_three] using basis.sum_coord_apply_eq_one point
  have index_ne_zero := blocker.index_ne_zero_of_visible visible
  have index_ne_penultimate := blocker.index_ne_penultimate_of_visible visible
  have coord_zero_pos : 0 < basis.coord 0 point := by
    apply lt_of_le_of_ne coord_zero_nonneg
    intro coord_zero_eq
    have coord_zero_eq_zero : basis.coord 0 point = 0 := coord_zero_eq.symm
    have coord_one_add_two : basis.coord 1 point + basis.coord 2 point = 1 := by
      linarith
    have reconstruction := basis.linear_combination_coord_eq_self point
    simp only [Fin.sum_univ_three, coord_zero_eq_zero, zero_smul, zero_add]
      at reconstruction
    have point_mem_edge : point ∈ rotated.edgeSet ℝ (Fin.last (n + 1)) := by
      rw [Polygon.edgeSet, finRotate_last, affineSegment_eq_segment]
      change point ∈ segment ℝ (basis 1) (basis 2)
      exact ⟨basis.coord 1 point, basis.coord 2 point,
        coord_one_nonneg, coord_two_nonneg, coord_one_add_two, reconstruction⟩
    rcases ((simple.rotate shift).vertex_mem_edgeSet_iff
      blocker.index (Fin.last (n + 1))).mp point_mem_edge with
      index_eq_last | index_eq_zero
    · exact blocker.index_ne_last index_eq_last
    · exact index_ne_zero (by simpa only [finRotate_last] using index_eq_zero.symm)
  have coord_two_pos : 0 < basis.coord 2 point := by
    apply lt_of_le_of_ne coord_two_nonneg
    intro coord_two_eq
    have coord_two_eq_zero : basis.coord 2 point = 0 := coord_two_eq.symm
    have coord_zero_add_one : basis.coord 0 point + basis.coord 1 point = 1 := by
      linarith
    have reconstruction := basis.linear_combination_coord_eq_self point
    simp only [Fin.sum_univ_three, coord_two_eq_zero, zero_smul, add_zero]
      at reconstruction
    have point_mem_edge : point ∈ rotated.edgeSet ℝ (Fin.last n).castSucc := by
      rw [Polygon.edgeSet, finRotate_penultimate, affineSegment_eq_segment]
      change point ∈ segment ℝ (basis 0) (basis 1)
      exact ⟨basis.coord 0 point, basis.coord 1 point,
        coord_zero_nonneg, coord_one_nonneg, coord_zero_add_one, reconstruction⟩
    rcases ((simple.rotate shift).vertex_mem_edgeSet_iff
      blocker.index (Fin.last n).castSucc).mp point_mem_edge with
      index_eq_penultimate | index_eq_last
    · exact index_ne_penultimate index_eq_penultimate
    · exact blocker.index_ne_last (by
        simpa only [finRotate_penultimate] using index_eq_last.symm)
  exact ⟨coord_zero_pos, coord_two_pos⟩

theorem RemovedTriangleHighestVertexData.openSegment_subset_triangleInterior_of_visible
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index) ⊆
      interior candidate.removedTriangle.closedInterior := by
  let rotated := rotatePolygon polygon shift
  let basis := candidate.removedTriangleBasis
  have endpoint_coords_pos := blocker.endpointCoords_pos_of_visible simple visible
  intro point point_mem
  rw [openSegment_eq_image_lineMap] at point_mem
  obtain ⟨parameter, parameter_mem, point_eq⟩ := point_mem
  rw [← candidate.removedTriangle.convexHull_eq_closedInterior]
  change point ∈ interior (convexHull ℝ (Set.range basis))
  rw [basis.interior_convexHull]
  intro coordinate
  rw [← point_eq]
  fin_cases coordinate
  · change 0 < basis.coord 0
      (AffineMap.lineMap (basis 1) (rotated blocker.index) parameter)
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      basis.coord_apply_ne (i := 0) (j := 1) (by omega)]
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact mul_pos parameter_mem.1 endpoint_coords_pos.1
  · change 0 < basis.coord 1
      (AffineMap.lineMap (basis 1) (rotated blocker.index) parameter)
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      basis.coord_apply_eq]
    simp only [smul_eq_mul, mul_one]
    have first_pos : 0 < 1 - parameter := sub_pos.mpr parameter_mem.2
    have second_nonneg : 0 ≤ parameter * basis.coord 1 (rotated blocker.index) :=
      mul_nonneg parameter_mem.1.le blocker.height_nonneg
    linarith
  · change 0 < basis.coord 2
      (AffineMap.lineMap (basis 1) (rotated blocker.index) parameter)
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      basis.coord_apply_ne (i := 2) (j := 1) (by omega)]
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact mul_pos parameter_mem.1 endpoint_coords_pos.2

theorem RemovedTriangleHighestVertexData.openSegment_subset_polygonInside_of_visible
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index) ⊆
      polygonInside (rotatePolygon polygon shift) := by
  let rotated := rotatePolygon polygon shift
  let diagonal := openSegment ℝ
    (rotated (Fin.last (n + 1))) (rotated blocker.index)
  obtain ⟨cap⟩ := candidate.exists_strictSupportingCapData simple
  have last_mem_diagonal_closure :
      rotated (Fin.last (n + 1)) ∈ closure diagonal := by
    change rotated (Fin.last (n + 1)) ∈ closure
      (openSegment ℝ (rotated (Fin.last (n + 1))) (rotated blocker.index))
    rw [closure_openSegment]
    exact left_mem_segment ℝ _ _
  obtain ⟨anchor, anchor_mem_cap, anchor_mem_diagonal⟩ :=
    mem_closure_iff.mp last_mem_diagonal_closure cap.upperCap
      cap.upperCap_isOpen cap.last_mem_upperCap
  have anchor_mem_removed_inside : anchor ∈
      polygonInside (removedLastTriangle rotated) := by
    rw [← candidate.removedTriangle_toPolygon,
      planarTriangle_polygonInside_eq_interior]
    exact blocker.openSegment_subset_triangleInterior_of_visible simple visible
      anchor_mem_diagonal
  have anchor_mem_inside : anchor ∈ polygonInside rotated :=
    cap.removedInsideSector_subset_inside
      ⟨anchor_mem_cap, anchor_mem_removed_inside⟩
  have diagonal_cover : diagonal ⊆
      polygonInside rotated ∪ polygonOutside rotated := by
    intro point point_mem_diagonal
    rw [polygonInside_union_polygonOutside]
    exact Set.disjoint_left.mp visible point_mem_diagonal
  have diagonal_connected : IsConnected diagonal :=
    (convex_openSegment _ _).isConnected
      ⟨midpoint ℝ (rotated (Fin.last (n + 1))) (rotated blocker.index),
        midpoint_mem_openSegment _ _⟩
  exact diagonal_connected.isPreconnected.subset_left_of_subset_union
    (polygonInside_isOpen rotated) (polygonOutside_isOpen rotated)
    (polygonInside_disjoint_polygonOutside rotated) diagonal_cover
    ⟨anchor, anchor_mem_diagonal, anchor_mem_inside⟩

def RemovedTriangleHighestVertexData.lowerChainIndex {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) :
    Fin (blocker.index.val + 2) → Fin (n + 2) :=
  Fin.cases (Fin.last (n + 1)) fun index : Fin (blocker.index.val + 1) ↦
    ⟨index.val, lt_of_lt_of_le index.isLt (by omega)⟩

@[simp] theorem RemovedTriangleHighestVertexData.lowerChainIndex_zero {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) :
    blocker.lowerChainIndex 0 = Fin.last (n + 1) := by
  rfl

@[simp] theorem RemovedTriangleHighestVertexData.lowerChainIndex_succ {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (index : Fin (blocker.index.val + 1)) :
    blocker.lowerChainIndex index.succ =
      (⟨index.val, lt_of_lt_of_le index.isLt (by omega)⟩ : Fin (n + 2)) := by
  rfl

def RemovedTriangleHighestVertexData.upperChainIndex {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) :
    Fin ((n + 1 - blocker.index.val) + 1) → Fin (n + 2) := fun index ↦
  ⟨blocker.index.val + index.val, by omega⟩

@[simp] theorem RemovedTriangleHighestVertexData.upperChainIndex_val {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (index : Fin ((n + 1 - blocker.index.val) + 1)) :
    (blocker.upperChainIndex index).val = blocker.index.val + index.val :=
  rfl

def RemovedTriangleHighestVertexData.lowerChainData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    VisibleDiagonalChainData (chainDegree := blocker.index.val + 1)
      (rotatePolygon polygon shift) := by
  let rotated := rotatePolygon polygon shift
  have index_ne_zero := blocker.index_ne_zero_of_visible visible
  have index_val_ne_last : blocker.index.val ≠ n + 1 := by
    intro index_val_eq
    apply blocker.index_ne_last
    apply Fin.ext
    simpa only [Fin.val_last]
  have index_val_lt_last : blocker.index.val < n + 1 := by omega
  refine {
    index := blocker.lowerChainIndex
    two_le := by
      have index_val_pos : 0 < blocker.index.val := by
        exact Fin.pos_iff_ne_zero.mpr index_ne_zero
      omega
    index_injective := ?_
    rotate_index := ?_
    diagonal_disjoint := ?_ }
  · intro first second indices_eq
    cases first using Fin.cases with
    | zero =>
        cases second using Fin.cases with
        | zero => rfl
        | succ second =>
            exfalso
            have values_eq := congrArg Fin.val indices_eq
            simp only [blocker.lowerChainIndex_zero,
              blocker.lowerChainIndex_succ, Fin.val_last] at values_eq
            omega
    | succ first =>
        cases second using Fin.cases with
        | zero =>
            exfalso
            have values_eq := congrArg Fin.val indices_eq
            simp only [blocker.lowerChainIndex_zero,
              blocker.lowerChainIndex_succ, Fin.val_last] at values_eq
            omega
        | succ second =>
            apply Fin.ext
            have values_eq := congrArg Fin.val indices_eq
            simp only [Fin.val_succ]
            simp only [blocker.lowerChainIndex_succ] at values_eq
            omega
  · intro edge edge_ne_last
    cases edge using Fin.cases with
    | zero =>
        have rotate_zero :
            finRotate (blocker.index.val + 2)
                (0 : Fin (blocker.index.val + 2)) =
              (0 : Fin (blocker.index.val + 1)).succ := by
          apply Fin.ext
          rw [coe_finRotate_of_ne_last edge_ne_last]
          rfl
        rw [rotate_zero, blocker.lowerChainIndex_succ,
          blocker.lowerChainIndex_zero, finRotate_last]
        apply Fin.ext
        rfl
    | succ edge =>
        have edge_ne_last' : edge ≠ Fin.last blocker.index.val := by
          intro edge_eq
          apply edge_ne_last
          apply Fin.ext
          simp only [edge_eq, Fin.val_succ, Fin.val_last]
        have rotate_succ :
            finRotate (blocker.index.val + 2) edge.succ =
              (finRotate (blocker.index.val + 1) edge).succ := by
          apply Fin.ext
          simp only [Fin.val_succ]
          rw [coe_finRotate_of_ne_last edge_ne_last,
            coe_finRotate_of_ne_last edge_ne_last']
          simp only [Fin.val_succ]
        rw [rotate_succ, blocker.lowerChainIndex_succ,
          blocker.lowerChainIndex_succ]
        apply Fin.ext
        have original_index_ne_last :
            (⟨edge.val, lt_of_lt_of_le edge.isLt (by omega)⟩ : Fin (n + 2)) ≠
              Fin.last (n + 1) := by
          intro original_index_last
          have values_eq := congrArg Fin.val original_index_last
          simp only [Fin.val_last] at values_eq
          omega
        rw [coe_finRotate_of_ne_last edge_ne_last',
          coe_finRotate_of_ne_last original_index_ne_last]
  · have lower_last :
        blocker.lowerChainIndex (Fin.last (blocker.index.val + 1)) = blocker.index := by
      apply Fin.ext
      change (Fin.last blocker.index.val).val = blocker.index.val
      simp only [Fin.val_last]
    rw [lower_last, blocker.lowerChainIndex_zero, openSegment_symm]
    exact visible

def RemovedTriangleHighestVertexData.upperChainData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    VisibleDiagonalChainData
      (chainDegree := n + 1 - blocker.index.val)
      (rotatePolygon polygon shift) := by
  have index_ne_zero := blocker.index_ne_zero_of_visible visible
  have index_ne_penultimate := blocker.index_ne_penultimate_of_visible visible
  have index_val_ne_penultimate : blocker.index.val ≠ n := by
    intro index_val_eq
    apply index_ne_penultimate
    apply Fin.ext
    change blocker.index.val = n
    exact index_val_eq
  have index_val_ne_last : blocker.index.val ≠ n + 1 := by
    intro index_val_eq
    apply blocker.index_ne_last
    apply Fin.ext
    simpa only [Fin.val_last]
  have index_val_lt_penultimate : blocker.index.val < n := by
    have index_is_lt := blocker.index.isLt
    omega
  have index_val_pos : 0 < blocker.index.val :=
    Fin.pos_iff_ne_zero.mpr index_ne_zero
  refine {
    index := blocker.upperChainIndex
    two_le := by omega
    index_injective := ?_
    rotate_index := ?_
    diagonal_disjoint := ?_ }
  · intro first second indices_eq
    apply Fin.ext
    have values_eq := congrArg Fin.val indices_eq
    simp only [blocker.upperChainIndex_val] at values_eq
    omega
  · intro edge edge_ne_last
    have original_index_ne_last : blocker.upperChainIndex edge ≠ Fin.last (n + 1) := by
      intro original_index_last
      have values_eq := congrArg Fin.val original_index_last
      simp only [blocker.upperChainIndex_val, Fin.val_last] at values_eq
      have edge_lt_last : edge.val < n + 1 - blocker.index.val := by
        have edge_le_last := Fin.le_last edge
        have edge_ne_last_val : edge.val ≠ n + 1 - blocker.index.val := by
          intro edge_val_eq
          apply edge_ne_last
          apply Fin.ext
          simpa only [Fin.val_last]
        omega
      omega
    apply Fin.ext
    rw [blocker.upperChainIndex_val,
      coe_finRotate_of_ne_last edge_ne_last,
      coe_finRotate_of_ne_last original_index_ne_last,
      blocker.upperChainIndex_val]
    omega
  · have upper_zero : blocker.upperChainIndex
        (0 : Fin ((n + 1 - blocker.index.val) + 1)) = blocker.index := by
      apply Fin.ext
      simp only [blocker.upperChainIndex_val, Fin.val_zero, add_zero]
    have upper_last : blocker.upperChainIndex
        (Fin.last (n + 1 - blocker.index.val)) = Fin.last (n + 1) := by
      apply Fin.ext
      simp only [blocker.upperChainIndex_val, Fin.val_last]
      omega
    rw [upper_last, upper_zero]
    exact visible

theorem RemovedTriangleHighestVertexData.crossingBitSum_visibleBlockerSplit
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    (point : Plane) :
    (∑ edge, parityBit
      (edgeCrossesHalfOpen (rotatePolygon polygon shift) point edge)) =
      (∑ edge, parityBit
        (edgeCrossesHalfOpen (blocker.lowerChainData visible).toPolygon point edge)) +
      ∑ edge, parityBit
        (edgeCrossesHalfOpen (blocker.upperChainData visible).toPolygon point edge) := by
  classical
  let rotated := rotatePolygon polygon shift
  let lower := blocker.lowerChainData visible
  let upper := blocker.upperChainData visible
  let originalBit : Fin (n + 2) → ZMod 2 := fun edge =>
    parityBit (edgeCrossesHalfOpen rotated point edge)
  let diagonalBit : ZMod 2 := parityBit (halfOpenSegmentCrosses
    (rotated blocker.index) (rotated (Fin.last (n + 1))) point)
  have lower_last :
      blocker.lowerChainIndex (Fin.last (blocker.index.val + 1)) = blocker.index := by
    apply Fin.ext
    change (Fin.last blocker.index.val).val = blocker.index.val
    simp only [Fin.val_last]
  have upper_last : blocker.upperChainIndex
      (Fin.last (n + 1 - blocker.index.val)) = Fin.last (n + 1) := by
    apply Fin.ext
    simp only [blocker.upperChainIndex_val, Fin.val_last]
    omega
  have upper_zero : blocker.upperChainIndex
      (0 : Fin ((n + 1 - blocker.index.val) + 1)) = blocker.index := by
    apply Fin.ext
    simp only [blocker.upperChainIndex_val, Fin.val_zero, add_zero]
  have lower_index_zero :
      lower.index (0 : Fin (blocker.index.val + 2)) = Fin.last (n + 1) := by
    change blocker.lowerChainIndex 0 = Fin.last (n + 1)
    exact blocker.lowerChainIndex_zero
  have lower_index_last :
      lower.index (Fin.last (blocker.index.val + 1)) = blocker.index := by
    change blocker.lowerChainIndex (Fin.last (blocker.index.val + 1)) = blocker.index
    exact lower_last
  have lower_index_castSucc_zero :
      lower.index (0 : Fin (blocker.index.val + 1)).castSucc = Fin.last (n + 1) := by
    convert lower_index_zero
    apply Fin.ext
    rfl
  have lower_index_succ (edge : Fin blocker.index.val) :
      lower.index edge.succ.castSucc =
        (⟨edge.val, by omega⟩ : Fin (n + 2)) := by
    change blocker.lowerChainIndex edge.succ.castSucc = _
    rw [show edge.succ.castSucc = edge.castSucc.succ by
      apply Fin.ext
      rfl]
    rw [blocker.lowerChainIndex_succ]
    apply Fin.ext
    rfl
  have upper_index_castSucc
      (edge : Fin (n + 1 - blocker.index.val)) :
      upper.index edge.castSucc =
        (⟨blocker.index.val + edge.val, by omega⟩ : Fin (n + 2)) := by
    change blocker.upperChainIndex edge.castSucc = _
    apply Fin.ext
    simp only [blocker.upperChainIndex_val, Fin.val_castSucc]
  have upper_index_last :
      upper.index (Fin.last (n + 1 - blocker.index.val)) = Fin.last (n + 1) := by
    change blocker.upperChainIndex (Fin.last (n + 1 - blocker.index.val)) = _
    exact upper_last
  have upper_index_zero :
      upper.index 0 = blocker.index := by
    change blocker.upperChainIndex 0 = blocker.index
    exact upper_zero
  have lower_sum :
      (∑ edge, parityBit (edgeCrossesHalfOpen lower.toPolygon point edge)) =
        originalBit (Fin.last (n + 1)) +
          (∑ edge : Fin blocker.index.val,
            originalBit ⟨edge.val, by omega⟩) + diagonalBit := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have first_eq :
        parityBit (edgeCrossesHalfOpen lower.toPolygon point
          (0 : Fin (blocker.index.val + 1)).castSucc) =
          originalBit (Fin.last (n + 1)) := by
      rw [lower.edgeCrossesHalfOpen_of_ne_last point (Fin.castSucc_ne_last _),
        lower_index_castSucc_zero]
    have middle_eq :
        (∑ edge : Fin blocker.index.val,
          parityBit (edgeCrossesHalfOpen lower.toPolygon point
            edge.succ.castSucc)) =
          ∑ edge : Fin blocker.index.val,
            originalBit ⟨edge.val, by omega⟩ := by
      apply Finset.sum_congr rfl
      intro edge _
      rw [lower.edgeCrossesHalfOpen_of_ne_last point (Fin.castSucc_ne_last _),
        lower_index_succ edge]
    have last_eq :
        parityBit (edgeCrossesHalfOpen lower.toPolygon point
          (Fin.last (blocker.index.val + 1))) = diagonalBit := by
      rw [lower.edgeCrossesHalfOpen_last, lower_index_last, lower_index_zero]
    rw [first_eq, middle_eq, last_eq]
  have upper_sum :
      (∑ edge, parityBit (edgeCrossesHalfOpen upper.toPolygon point edge)) =
        (∑ edge : Fin (n + 1 - blocker.index.val),
          originalBit ⟨blocker.index.val + edge.val, by omega⟩) + diagonalBit := by
    rw [Fin.sum_univ_castSucc]
    have initial_eq :
        (∑ edge : Fin (n + 1 - blocker.index.val),
          parityBit (edgeCrossesHalfOpen upper.toPolygon point edge.castSucc)) =
          ∑ edge : Fin (n + 1 - blocker.index.val),
            originalBit ⟨blocker.index.val + edge.val, by omega⟩ := by
      apply Finset.sum_congr rfl
      intro edge _
      rw [upper.edgeCrossesHalfOpen_of_ne_last point (Fin.castSucc_ne_last _),
        upper_index_castSucc edge]
    have last_eq :
        parityBit (edgeCrossesHalfOpen upper.toPolygon point
          (Fin.last (n + 1 - blocker.index.val))) = diagonalBit := by
      rw [upper.edgeCrossesHalfOpen_last, upper_index_last, upper_index_zero]
      apply congrArg parityBit
      apply propext
      exact halfOpenSegmentCrosses_comm _ _ _
    rw [initial_eq, last_eq]
  have original_sum := fin_sum_split_before_last originalBit blocker.index
  change (∑ edge, originalBit edge) = _
  rw [lower_sum, upper_sum]
  rw [original_sum]
  ring_nf
  rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, mul_zero, add_zero]

theorem RemovedTriangleHighestVertexData.polygonParity_visibleBlockerSplit
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    (point : Plane) :
    polygonParity (rotatePolygon polygon shift) point ↔
      Xor
        (polygonParity (blocker.lowerChainData visible).toPolygon point)
        (polygonParity (blocker.upperChainData visible).toPolygon point) := by
  rw [← parityBit_eq_parityBit_iff, parityBit_polygonParity,
    parityBit_xor, parityBit_polygonParity, parityBit_polygonParity]
  exact blocker.crossingBitSum_visibleBlockerSplit visible point

theorem RemovedTriangleHighestVertexData.mem_polygonInside_iff_xor_visibleBlockerSplit
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {point : Plane}
    (point_not_boundary : point ∉ (rotatePolygon polygon shift).boundary ℝ)
    (point_not_lower_boundary :
      point ∉ (blocker.lowerChainData visible).toPolygon.boundary ℝ)
    (point_not_upper_boundary :
      point ∉ (blocker.upperChainData visible).toPolygon.boundary ℝ) :
    point ∈ polygonInside (rotatePolygon polygon shift) ↔
      Xor
        (point ∈ polygonInside (blocker.lowerChainData visible).toPolygon)
        (point ∈ polygonInside (blocker.upperChainData visible).toPolygon) := by
  constructor
  · intro point_mem_original
    have parity_xor :=
      (blocker.polygonParity_visibleBlockerSplit visible point).mp
        point_mem_original.2
    rcases parity_xor with ⟨lower_parity, upper_not_parity⟩ |
        ⟨upper_parity, lower_not_parity⟩
    · exact Or.inl
        ⟨⟨point_not_lower_boundary, lower_parity⟩,
          fun upper_mem => upper_not_parity upper_mem.2⟩
    · exact Or.inr
        ⟨⟨point_not_upper_boundary, upper_parity⟩,
          fun lower_mem => lower_not_parity lower_mem.2⟩
  · rintro (⟨point_mem_lower, point_not_upper⟩ |
      ⟨point_mem_upper, point_not_lower⟩)
    · refine ⟨point_not_boundary,
        (blocker.polygonParity_visibleBlockerSplit visible point).mpr ?_⟩
      exact Or.inl ⟨point_mem_lower.2, fun upper_parity =>
        point_not_upper ⟨point_not_upper_boundary, upper_parity⟩⟩
    · refine ⟨point_not_boundary,
        (blocker.polygonParity_visibleBlockerSplit visible point).mpr ?_⟩
      exact Or.inr ⟨point_mem_upper.2, fun lower_parity =>
        point_not_lower ⟨point_not_lower_boundary, lower_parity⟩⟩

structure VisibleBlockerOrientationData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) : Prop where
  lower_inside_subset :
    polygonInside (blocker.lowerChainData visible).toPolygon ⊆
      polygonInside (rotatePolygon polygon shift)
  upper_inside_subset :
    polygonInside (blocker.upperChainData visible).toPolygon ⊆
      polygonInside (rotatePolygon polygon shift)
  lower_upper_disjoint :
    Disjoint
      (polygonInside (blocker.lowerChainData visible).toPolygon)
      (polygonInside (blocker.upperChainData visible).toPolygon)
  diagonal_inside :
    openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index) ⊆
      polygonInside (rotatePolygon polygon shift)

structure VisibleBlockerSubpolygonsData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) where
  lowerDegree : ℕ
  upperDegree : ℕ
  lower : Polygon Plane (lowerDegree + 1)
  upper : Polygon Plane (upperDegree + 1)
  lower_simple : SimplePolygonData lower
  upper_simple : SimplePolygonData upper
  lower_smaller : lowerDegree + 1 < n + 2
  upper_smaller : upperDegree + 1 < n + 2

noncomputable def RemovedTriangleHighestVertexData.visibleBlockerSubpolygonsData
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    VisibleBlockerSubpolygonsData blocker := by
  have index_ne_zero := blocker.index_ne_zero_of_visible visible
  have index_ne_penultimate := blocker.index_ne_penultimate_of_visible visible
  have index_val_ne_penultimate : blocker.index.val ≠ n := by
    intro index_val_eq
    apply index_ne_penultimate
    apply Fin.ext
    change blocker.index.val = n
    exact index_val_eq
  have index_val_ne_last : blocker.index.val ≠ n + 1 := by
    intro index_val_eq
    apply blocker.index_ne_last
    apply Fin.ext
    simpa only [Fin.val_last]
  have index_val_lt_penultimate : blocker.index.val < n := by
    have index_is_lt := blocker.index.isLt
    omega
  have index_val_pos : 0 < blocker.index.val :=
    Fin.pos_iff_ne_zero.mpr index_ne_zero
  let lowerChain := blocker.lowerChainData visible
  let upperChain := blocker.upperChainData visible
  exact {
    lowerDegree := blocker.index.val + 1
    upperDegree := n + 1 - blocker.index.val
    lower := lowerChain.toPolygon
    upper := upperChain.toPolygon
    lower_simple := lowerChain.simple (simple.rotate shift)
    upper_simple := upperChain.simple (simple.rotate shift)
    lower_smaller := by omega
    upper_smaller := by omega }

theorem RemovedTriangleHighestVertexData.visibleBlockerOrientationData
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    VisibleBlockerOrientationData blocker visible := by
  let rotated := rotatePolygon polygon shift
  let lower := blocker.lowerChainData visible
  let upper := blocker.upperChainData visible
  have diagonal_inside :=
    blocker.openSegment_subset_polygonInside_of_visible simple visible
  have lower_index_zero :
      lower.index (0 : Fin (blocker.index.val + 2)) = Fin.last (n + 1) := by
    change blocker.lowerChainIndex 0 = Fin.last (n + 1)
    exact blocker.lowerChainIndex_zero
  have lower_index_last :
      lower.index (Fin.last (blocker.index.val + 1)) = blocker.index := by
    change blocker.lowerChainIndex (Fin.last (blocker.index.val + 1)) = blocker.index
    apply Fin.ext
    change (Fin.last blocker.index.val).val = blocker.index.val
    simp only [Fin.val_last]
  have upper_index_zero : upper.index 0 = blocker.index := by
    change blocker.upperChainIndex 0 = blocker.index
    apply Fin.ext
    simp only [blocker.upperChainIndex_val, Fin.val_zero, add_zero]
  have upper_index_last :
      upper.index (Fin.last (n + 1 - blocker.index.val)) = Fin.last (n + 1) := by
    change blocker.upperChainIndex (Fin.last (n + 1 - blocker.index.val)) = _
    apply Fin.ext
    simp only [blocker.upperChainIndex_val, Fin.val_last]
    omega
  have lower_diagonal_inside :
      openSegment ℝ
          (rotated (lower.index (Fin.last (blocker.index.val + 1))))
          (rotated (lower.index 0)) ⊆
        polygonInside rotated := by
    rw [lower_index_last, lower_index_zero, openSegment_symm]
    exact diagonal_inside
  have upper_diagonal_inside :
      openSegment ℝ
          (rotated (upper.index (Fin.last (n + 1 - blocker.index.val))))
          (rotated (upper.index 0)) ⊆
        polygonInside rotated := by
    rw [upper_index_last, upper_index_zero]
    exact diagonal_inside
  have lower_inside_subset : polygonInside lower.toPolygon ⊆
      polygonInside rotated :=
    lower.toPolygonInside_subset_polygonInside (simple.rotate shift)
      lower_diagonal_inside
  have upper_inside_subset : polygonInside upper.toPolygon ⊆
      polygonInside rotated :=
    upper.toPolygonInside_subset_polygonInside (simple.rotate shift)
      upper_diagonal_inside
  have lower_upper_disjoint :
      Disjoint (polygonInside lower.toPolygon) (polygonInside upper.toPolygon) := by
    rw [Set.disjoint_left]
    intro point point_mem_lower point_mem_upper
    have point_mem_original := lower_inside_subset point_mem_lower
    have parity_xor :=
      (blocker.polygonParity_visibleBlockerSplit visible point).mp
        point_mem_original.2
    rcases parity_xor with ⟨_, point_not_upper⟩ | ⟨_, point_not_lower⟩
    · exact point_not_upper point_mem_upper.2
    · exact point_not_lower point_mem_lower.2
  exact {
    lower_inside_subset := lower_inside_subset
    upper_inside_subset := upper_inside_subset
    lower_upper_disjoint := lower_upper_disjoint
    diagonal_inside := diagonal_inside }
noncomputable def RemovedTriangleHighestVertexData.diagonalHeightAffine {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) : Plane →ᵃ[ℝ] ℝ :=
  (candidate.removedTriangleBasis.coord 2
      (rotatePolygon polygon shift blocker.index)) •
      candidate.removedTriangleBasis.coord 0 -
    (candidate.removedTriangleBasis.coord 0
      (rotatePolygon polygon shift blocker.index)) •
      candidate.removedTriangleBasis.coord 2

noncomputable def RemovedTriangleHighestVertexData.diagonalHeight {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) (point : Plane) : ℝ :=
  blocker.diagonalHeightAffine point

@[simp] theorem RemovedTriangleHighestVertexData.diagonalHeight_last {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) :
    blocker.diagonalHeight
      (rotatePolygon polygon shift (Fin.last (n + 1))) = 0 := by
  change _ * candidate.removedTriangleBasis.coord 0
      (candidate.removedTriangleBasis 1) -
    _ * candidate.removedTriangleBasis.coord 2
      (candidate.removedTriangleBasis 1) = 0
  rw [candidate.removedTriangleBasis.coord_apply_ne (i := 0) (j := 1) (by omega),
    candidate.removedTriangleBasis.coord_apply_ne (i := 2) (j := 1) (by omega)]
  ring

@[simp] theorem RemovedTriangleHighestVertexData.diagonalHeight_index {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) :
    blocker.diagonalHeight
      (rotatePolygon polygon shift blocker.index) = 0 := by
  change candidate.removedTriangleBasis.coord 2
        (rotatePolygon polygon shift blocker.index) *
      candidate.removedTriangleBasis.coord 0
        (rotatePolygon polygon shift blocker.index) -
    candidate.removedTriangleBasis.coord 0
        (rotatePolygon polygon shift blocker.index) *
      candidate.removedTriangleBasis.coord 2
        (rotatePolygon polygon shift blocker.index) = 0
  ring

@[simp] theorem RemovedTriangleHighestVertexData.diagonalHeight_lineMap {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) (parameter : ℝ) :
    blocker.diagonalHeight (AffineMap.lineMap
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index) parameter) = 0 := by
  change blocker.diagonalHeightAffine (AffineMap.lineMap _ _ parameter) = 0
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  change (1 - parameter) * blocker.diagonalHeight
      (rotatePolygon polygon shift (Fin.last (n + 1))) +
    parameter * blocker.diagonalHeight
      (rotatePolygon polygon shift blocker.index) = 0
  rw [blocker.diagonalHeight_last, blocker.diagonalHeight_index]
  ring

theorem RemovedTriangleHighestVertexData.coord_zero_lineMap_diagonal {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) (parameter : ℝ) :
    candidate.removedTriangleBasis.coord 0 (AffineMap.lineMap
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index) parameter) =
      parameter * candidate.removedTriangleBasis.coord 0
        (rotatePolygon polygon shift blocker.index) := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  change (1 - parameter) * candidate.removedTriangleBasis.coord 0
      (candidate.removedTriangleBasis 1) +
    parameter * candidate.removedTriangleBasis.coord 0
      (rotatePolygon polygon shift blocker.index) = _
  rw [candidate.removedTriangleBasis.coord_apply_ne (i := 0) (j := 1) (by omega)]
  ring

theorem RemovedTriangleHighestVertexData.coord_two_lineMap_diagonal {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) (parameter : ℝ) :
    candidate.removedTriangleBasis.coord 2 (AffineMap.lineMap
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index) parameter) =
      parameter * candidate.removedTriangleBasis.coord 2
        (rotatePolygon polygon shift blocker.index) := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  change (1 - parameter) * candidate.removedTriangleBasis.coord 2
      (candidate.removedTriangleBasis 1) +
    parameter * candidate.removedTriangleBasis.coord 2
      (rotatePolygon polygon shift blocker.index) = _
  rw [candidate.removedTriangleBasis.coord_apply_ne (i := 2) (j := 1) (by omega)]
  ring

theorem RemovedTriangleHighestVertexData.mem_openDiagonal_of_height_zero
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    {point : Plane}
    (endpoint_coord_zero_pos : 0 < candidate.removedTriangleBasis.coord 0
      (rotatePolygon polygon shift blocker.index))
    (height_zero : blocker.diagonalHeight point = 0)
    (point_coord_zero_pos : 0 < candidate.removedTriangleBasis.coord 0 point)
    (point_coord_zero_lt : candidate.removedTriangleBasis.coord 0 point <
      candidate.removedTriangleBasis.coord 0
        (rotatePolygon polygon shift blocker.index)) :
    point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index) := by
  let basis := candidate.removedTriangleBasis
  let endpoint := rotatePolygon polygon shift blocker.index
  let parameter := basis.coord 0 point / basis.coord 0 endpoint
  have endpoint_coord_zero_pos' : 0 < basis.coord 0 endpoint := by
    exact endpoint_coord_zero_pos
  have parameter_pos : 0 < parameter :=
    div_pos point_coord_zero_pos endpoint_coord_zero_pos'
  have parameter_lt_one : parameter < 1 :=
    (div_lt_one endpoint_coord_zero_pos').mpr point_coord_zero_lt
  rw [openSegment_eq_image_lineMap]
  refine ⟨parameter, ⟨parameter_pos, parameter_lt_one⟩, ?_⟩
  apply basis.ext_elem
  intro coordinate
  have coord_zero_eq : basis.coord 0
      (AffineMap.lineMap (rotatePolygon polygon shift (Fin.last (n + 1)))
        endpoint parameter) = basis.coord 0 point := by
    rw [blocker.coord_zero_lineMap_diagonal]
    change (basis.coord 0 point / basis.coord 0 endpoint) *
      basis.coord 0 endpoint = basis.coord 0 point
    exact div_mul_cancel₀ _ endpoint_coord_zero_pos'.ne'
  have coord_two_eq : basis.coord 2
      (AffineMap.lineMap (rotatePolygon polygon shift (Fin.last (n + 1)))
        endpoint parameter) = basis.coord 2 point := by
    rw [blocker.coord_two_lineMap_diagonal]
    change basis.coord 2 endpoint * basis.coord 0 point -
      basis.coord 0 endpoint * basis.coord 2 point = 0 at height_zero
    change (basis.coord 0 point / basis.coord 0 endpoint) *
      basis.coord 2 endpoint = basis.coord 2 point
    calc
      (basis.coord 0 point / basis.coord 0 endpoint) * basis.coord 2 endpoint =
          (basis.coord 2 endpoint * basis.coord 0 point) /
            basis.coord 0 endpoint := by ring
      _ = basis.coord 2 point := by
        rw [div_eq_iff endpoint_coord_zero_pos'.ne']
        nlinarith
  fin_cases coordinate
  · exact coord_zero_eq
  · have line_sum := basis.sum_coord_apply_eq_one
        (AffineMap.lineMap
          (rotatePolygon polygon shift (Fin.last (n + 1))) endpoint parameter)
    have point_sum := basis.sum_coord_apply_eq_one point
    simp only [Fin.sum_univ_three] at line_sum point_sum
    change basis.coord 1
        (AffineMap.lineMap
          (rotatePolygon polygon shift (Fin.last (n + 1))) endpoint parameter) =
      basis.coord 1 point
    linarith
  · exact coord_two_eq

noncomputable def RemovedTriangleHighestVertexData.diagonalMidpoint {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) : Plane :=
  midpoint ℝ
    (rotatePolygon polygon shift (Fin.last (n + 1)))
    (rotatePolygon polygon shift blocker.index)

theorem RemovedTriangleHighestVertexData.diagonalMidpoint_mem_openDiagonal
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) :
    blocker.diagonalMidpoint ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index) := by
  exact midpoint_mem_openSegment _ _

theorem RemovedTriangleHighestVertexData.openDiagonal_coords
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {point : Plane}
    (point_mem : point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index)) :
    0 < candidate.removedTriangleBasis.coord 0 point ∧
      candidate.removedTriangleBasis.coord 0 point <
        candidate.removedTriangleBasis.coord 0
          (rotatePolygon polygon shift blocker.index) ∧
      0 < candidate.removedTriangleBasis.coord 2 point := by
  have endpoint_coords_pos := blocker.endpointCoords_pos_of_visible simple visible
  have point_mem_interior :=
    blocker.openSegment_subset_triangleInterior_of_visible simple visible point_mem
  have point_coords_pos : ∀ coordinate,
      0 < candidate.removedTriangleBasis.coord coordinate point := by
    rw [← candidate.removedTriangle.convexHull_eq_closedInterior] at point_mem_interior
    change point ∈ interior
      (convexHull ℝ (Set.range candidate.removedTriangleBasis)) at point_mem_interior
    rw [candidate.removedTriangleBasis.interior_convexHull] at point_mem_interior
    exact point_mem_interior
  have coord_zero_lt : candidate.removedTriangleBasis.coord 0 point <
      candidate.removedTriangleBasis.coord 0
        (rotatePolygon polygon shift blocker.index) := by
    rw [openSegment_eq_image_lineMap] at point_mem
    obtain ⟨parameter, parameter_mem, point_eq⟩ := point_mem
    rw [← point_eq, blocker.coord_zero_lineMap_diagonal]
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right parameter_mem.2 endpoint_coords_pos.1
  exact ⟨point_coords_pos 0, coord_zero_lt, point_coords_pos 2⟩

structure VisibleBlockerLocalCollarData {n : ℕ}
    {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    (point : {point // point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index)}) where
  carrier : Set Plane
  carrier_isOpen : IsOpen carrier
  carrier_isConvex : Convex ℝ carrier
  joiningSegment_subset :
    segment ℝ blocker.diagonalMidpoint point.1 ⊆ carrier
  carrier_subset_wedge : carrier ⊆
    polygonInside (rotatePolygon polygon shift) ∩
      {point | 0 < candidate.removedTriangleBasis.coord 0 point} ∩
        {point | candidate.removedTriangleBasis.coord 0 point <
          candidate.removedTriangleBasis.coord 0
            (rotatePolygon polygon shift blocker.index)} ∩
          {point | 0 < candidate.removedTriangleBasis.coord 2 point}

theorem RemovedTriangleHighestVertexData.exists_visibleBlockerLocalCollarData
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    (point : {point // point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index)}) :
    Nonempty (VisibleBlockerLocalCollarData blocker simple visible point) := by
  let rotated := rotatePolygon polygon shift
  let joiningSegment := segment ℝ blocker.diagonalMidpoint point.1
  let wedge : Set Plane :=
    polygonInside rotated ∩
      {point | 0 < candidate.removedTriangleBasis.coord 0 point} ∩
        {point | candidate.removedTriangleBasis.coord 0 point <
          candidate.removedTriangleBasis.coord 0 (rotated blocker.index)} ∩
          {point | 0 < candidate.removedTriangleBasis.coord 2 point}
  have joiningSegment_subset_diagonal : joiningSegment ⊆
      openSegment ℝ (rotated (Fin.last (n + 1))) (rotated blocker.index) := by
    exact (convex_openSegment _ _).segment_subset
      blocker.diagonalMidpoint_mem_openDiagonal point.property
  have joiningSegment_subset_wedge : joiningSegment ⊆ wedge := by
    intro member member_mem
    have member_mem_diagonal := joiningSegment_subset_diagonal member_mem
    have member_coords := blocker.openDiagonal_coords simple visible member_mem_diagonal
    exact ⟨⟨⟨blocker.openSegment_subset_polygonInside_of_visible simple visible
      member_mem_diagonal, member_coords.1⟩, member_coords.2.1⟩, member_coords.2.2⟩
  have wedge_isOpen : IsOpen wedge := by
    exact (((polygonInside_isOpen rotated).inter
      (isOpen_lt continuous_const
        (continuous_barycentric_coord candidate.removedTriangleBasis 0))).inter
      (isOpen_lt (continuous_barycentric_coord candidate.removedTriangleBasis 0)
        continuous_const)).inter
      (isOpen_lt continuous_const
        (continuous_barycentric_coord candidate.removedTriangleBasis 2))
  have joiningSegment_isCompact : IsCompact joiningSegment := by
    dsimp only [joiningSegment]
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨vertices, joiningSegment_subset_interior, hull_subset_wedge⟩ :=
    (convex_segment blocker.diagonalMidpoint point.1)
      |>.exists_subset_interior_convexHull_finset_of_isCompact
        joiningSegment_isCompact
        (wedge_isOpen.mem_nhdsSet.mpr joiningSegment_subset_wedge)
  exact ⟨{
    carrier := interior (convexHull ℝ (vertices : Set Plane))
    carrier_isOpen := isOpen_interior
    carrier_isConvex := (convex_convexHull ℝ _).interior
    joiningSegment_subset := joiningSegment_subset_interior
    carrier_subset_wedge := interior_subset.trans hull_subset_wedge }⟩

noncomputable def RemovedTriangleHighestVertexData.visibleBlockerLocalCollarData
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    (point : {point // point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index)}) :
    VisibleBlockerLocalCollarData blocker simple visible point :=
  Classical.choice (blocker.exists_visibleBlockerLocalCollarData simple visible point)

noncomputable def RemovedTriangleHighestVertexData.visibleBlockerCollar
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) : Set Plane :=
  ⋃ point, (blocker.visibleBlockerLocalCollarData simple visible point).carrier

theorem RemovedTriangleHighestVertexData.visibleBlockerCollar_isOpen
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    IsOpen (blocker.visibleBlockerCollar simple visible) := by
  exact isOpen_iUnion fun point =>
    (blocker.visibleBlockerLocalCollarData simple visible point).carrier_isOpen

theorem RemovedTriangleHighestVertexData.visibleBlockerCollar_subset_inside
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    blocker.visibleBlockerCollar simple visible ⊆
      polygonInside (rotatePolygon polygon shift) := by
  intro point point_mem
  rw [RemovedTriangleHighestVertexData.visibleBlockerCollar,
    Set.mem_iUnion] at point_mem
  obtain ⟨index, point_mem_local⟩ := point_mem
  exact (blocker.visibleBlockerLocalCollarData simple visible index)
    |>.carrier_subset_wedge point_mem_local |>.1.1.1

theorem RemovedTriangleHighestVertexData.openDiagonal_subset_visibleBlockerCollar
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index) ⊆
      blocker.visibleBlockerCollar simple visible := by
  intro point point_mem
  let index : {point // point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index)} := ⟨point, point_mem⟩
  rw [RemovedTriangleHighestVertexData.visibleBlockerCollar, Set.mem_iUnion]
  exact ⟨index, (blocker.visibleBlockerLocalCollarData simple visible index)
    |>.joiningSegment_subset (right_mem_segment ℝ _ _)⟩

theorem RemovedTriangleHighestVertexData.visibleBlockerCollar_starConvex
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    StarConvex ℝ blocker.diagonalMidpoint
      (blocker.visibleBlockerCollar simple visible) := by
  rw [starConvex_iff_segment_subset]
  intro point point_mem
  rw [RemovedTriangleHighestVertexData.visibleBlockerCollar,
    Set.mem_iUnion] at point_mem
  obtain ⟨index, point_mem_local⟩ := point_mem
  intro member member_mem
  rw [RemovedTriangleHighestVertexData.visibleBlockerCollar, Set.mem_iUnion]
  exact ⟨index,
    (blocker.visibleBlockerLocalCollarData simple visible index).carrier_isConvex
      |>.segment_subset
        ((blocker.visibleBlockerLocalCollarData simple visible index)
          |>.joiningSegment_subset (left_mem_segment ℝ _ _))
        point_mem_local member_mem⟩

theorem RemovedTriangleHighestVertexData.visibleBlockerCollar_isSimplyConnected
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    IsSimplyConnected (blocker.visibleBlockerCollar simple visible) := by
  have midpoint_mem := blocker.openDiagonal_subset_visibleBlockerCollar simple visible
    blocker.diagonalMidpoint_mem_openDiagonal
  letI : ContractibleSpace (blocker.visibleBlockerCollar simple visible) :=
    (blocker.visibleBlockerCollar_starConvex simple visible).contractibleSpace
      ⟨blocker.diagonalMidpoint, midpoint_mem⟩
  change SimplyConnectedSpace (blocker.visibleBlockerCollar simple visible)
  infer_instance

@[simp] theorem RemovedTriangleHighestVertexData.diagonalHeight_midpoint
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) :
    blocker.diagonalHeight blocker.diagonalMidpoint = 0 := by
  rw [show blocker.diagonalMidpoint = AffineMap.lineMap
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index) (1 / 2 : ℝ) by
    exact (lineMap_one_half _ _).symm]
  exact blocker.diagonalHeight_lineMap _

@[simp] theorem RemovedTriangleHighestVertexData.diagonalHeight_basis_zero
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) :
    blocker.diagonalHeight (candidate.removedTriangleBasis 0) =
      candidate.removedTriangleBasis.coord 2
        (rotatePolygon polygon shift blocker.index) := by
  change _ * candidate.removedTriangleBasis.coord 0
      (candidate.removedTriangleBasis 0) -
    _ * candidate.removedTriangleBasis.coord 2
      (candidate.removedTriangleBasis 0) = _
  rw [candidate.removedTriangleBasis.coord_apply_eq,
    candidate.removedTriangleBasis.coord_apply_ne (i := 2) (j := 0) (by omega)]
  ring

@[simp] theorem RemovedTriangleHighestVertexData.diagonalHeight_basis_two
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) :
    blocker.diagonalHeight (candidate.removedTriangleBasis 2) =
      -candidate.removedTriangleBasis.coord 0
        (rotatePolygon polygon shift blocker.index) := by
  change _ * candidate.removedTriangleBasis.coord 0
      (candidate.removedTriangleBasis 2) -
    _ * candidate.removedTriangleBasis.coord 2
      (candidate.removedTriangleBasis 2) = _
  rw [candidate.removedTriangleBasis.coord_apply_ne (i := 0) (j := 2) (by omega),
    candidate.removedTriangleBasis.coord_apply_eq]
  ring

theorem RemovedTriangleHighestVertexData.diagonalHeight_lineMap_midpoint_basis_zero
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) (parameter : ℝ) :
    blocker.diagonalHeight (AffineMap.lineMap blocker.diagonalMidpoint
      (candidate.removedTriangleBasis 0) parameter) =
      parameter * candidate.removedTriangleBasis.coord 2
        (rotatePolygon polygon shift blocker.index) := by
  change blocker.diagonalHeightAffine (AffineMap.lineMap _ _ parameter) = _
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  change (1 - parameter) * blocker.diagonalHeight blocker.diagonalMidpoint +
    parameter * blocker.diagonalHeight (candidate.removedTriangleBasis 0) = _
  rw [blocker.diagonalHeight_midpoint, blocker.diagonalHeight_basis_zero]
  ring

theorem RemovedTriangleHighestVertexData.diagonalHeight_lineMap_midpoint_basis_two
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) (parameter : ℝ) :
    blocker.diagonalHeight (AffineMap.lineMap blocker.diagonalMidpoint
      (candidate.removedTriangleBasis 2) parameter) =
      -(parameter * candidate.removedTriangleBasis.coord 0
        (rotatePolygon polygon shift blocker.index)) := by
  change blocker.diagonalHeightAffine (AffineMap.lineMap _ _ parameter) = _
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  change (1 - parameter) * blocker.diagonalHeight blocker.diagonalMidpoint +
    parameter * blocker.diagonalHeight (candidate.removedTriangleBasis 2) = _
  rw [blocker.diagonalHeight_midpoint, blocker.diagonalHeight_basis_two]
  ring

theorem RemovedTriangleHighestVertexData.exists_diagonalHeight_pos_neg_of_isOpen_mem_midpoint
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {region : Set Plane} (region_isOpen : IsOpen region)
    (midpoint_mem : blocker.diagonalMidpoint ∈ region) :
    (∃ point ∈ region, 0 < blocker.diagonalHeight point) ∧
      ∃ point ∈ region, blocker.diagonalHeight point < 0 := by
  let positivePath : ℝ → Plane :=
    AffineMap.lineMap blocker.diagonalMidpoint
      (candidate.removedTriangleBasis 0)
  let negativePath : ℝ → Plane :=
    AffineMap.lineMap blocker.diagonalMidpoint
      (candidate.removedTriangleBasis 2)
  have endpoint_coords_pos := blocker.endpointCoords_pos_of_visible simple visible
  have positive_preimage_isOpen : IsOpen (positivePath ⁻¹' region) :=
    region_isOpen.preimage AffineMap.lineMap_continuous
  have negative_preimage_isOpen : IsOpen (negativePath ⁻¹' region) :=
    region_isOpen.preimage AffineMap.lineMap_continuous
  have zero_mem_positive : (0 : ℝ) ∈ positivePath ⁻¹' region := by
    simpa only [positivePath, Set.mem_preimage, AffineMap.lineMap_apply_zero]
      using midpoint_mem
  have zero_mem_negative : (0 : ℝ) ∈ negativePath ⁻¹' region := by
    simpa only [negativePath, Set.mem_preimage, AffineMap.lineMap_apply_zero]
      using midpoint_mem
  obtain ⟨positiveLower, positiveUpper, positive_zero_mem, positive_subset⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp
      (positive_preimage_isOpen.mem_nhds zero_mem_positive)
  obtain ⟨negativeLower, negativeUpper, negative_zero_mem, negative_subset⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp
      (negative_preimage_isOpen.mem_nhds zero_mem_negative)
  have positive_parameter_mem : positiveUpper / 2 ∈
      Set.Ioo positiveLower positiveUpper := by
    constructor <;> linarith [positive_zero_mem.1, positive_zero_mem.2]
  have negative_parameter_mem : negativeUpper / 2 ∈
      Set.Ioo negativeLower negativeUpper := by
    constructor <;> linarith [negative_zero_mem.1, negative_zero_mem.2]
  refine ⟨⟨positivePath (positiveUpper / 2),
    positive_subset positive_parameter_mem, ?_⟩,
    ⟨negativePath (negativeUpper / 2),
      negative_subset negative_parameter_mem, ?_⟩⟩
  · rw [show blocker.diagonalHeight (positivePath (positiveUpper / 2)) =
        (positiveUpper / 2) * candidate.removedTriangleBasis.coord 2
          (rotatePolygon polygon shift blocker.index) by
      exact blocker.diagonalHeight_lineMap_midpoint_basis_zero _]
    exact mul_pos (half_pos positive_zero_mem.2) endpoint_coords_pos.2
  · rw [show blocker.diagonalHeight (negativePath (negativeUpper / 2)) =
        -((negativeUpper / 2) * candidate.removedTriangleBasis.coord 0
          (rotatePolygon polygon shift blocker.index)) by
      exact blocker.diagonalHeight_lineMap_midpoint_basis_two _]
    exact neg_neg_of_pos (mul_pos (half_pos negative_zero_mem.2) endpoint_coords_pos.1)

theorem RemovedTriangleHighestVertexData.positive_visibleBlockerCollar_isPathConnected
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    IsPathConnected
      (blocker.visibleBlockerCollar simple visible ∩
        {point | 0 < blocker.diagonalHeight point}) := by
  let diagonal := openSegment ℝ
    (rotatePolygon polygon shift (Fin.last (n + 1)))
    (rotatePolygon polygon shift blocker.index)
  let midpointIndex : {point // point ∈ diagonal} :=
    ⟨blocker.diagonalMidpoint, blocker.diagonalMidpoint_mem_openDiagonal⟩
  let baseNeighborhood :=
    blocker.visibleBlockerLocalCollarData simple visible midpointIndex
  have midpoint_mem_base : blocker.diagonalMidpoint ∈ baseNeighborhood.carrier :=
    baseNeighborhood.joiningSegment_subset (left_mem_segment ℝ _ _)
  obtain ⟨basePoint, basePoint_mem_base, basePoint_height_pos⟩ :=
    (blocker.exists_diagonalHeight_pos_neg_of_isOpen_mem_midpoint simple visible
      baseNeighborhood.carrier_isOpen midpoint_mem_base).1
  have basePoint_mem_collar : basePoint ∈
      blocker.visibleBlockerCollar simple visible := by
    rw [RemovedTriangleHighestVertexData.visibleBlockerCollar, Set.mem_iUnion]
    exact ⟨midpointIndex, basePoint_mem_base⟩
  refine ⟨basePoint, ⟨basePoint_mem_collar, basePoint_height_pos⟩, ?_⟩
  intro point point_mem
  have point_mem_collar := point_mem.1
  rw [RemovedTriangleHighestVertexData.visibleBlockerCollar,
    Set.mem_iUnion] at point_mem_collar
  obtain ⟨index, point_mem_neighborhood⟩ := point_mem_collar
  let neighborhood := blocker.visibleBlockerLocalCollarData simple visible index
  have midpoint_mem_neighborhood : blocker.diagonalMidpoint ∈ neighborhood.carrier :=
    neighborhood.joiningSegment_subset (left_mem_segment ℝ _ _)
  have midpoint_mem_intersection : blocker.diagonalMidpoint ∈
      neighborhood.carrier ∩ baseNeighborhood.carrier :=
    ⟨midpoint_mem_neighborhood, midpoint_mem_base⟩
  obtain ⟨bridge, bridge_mem_intersection, bridge_height_pos⟩ :=
    (blocker.exists_diagonalHeight_pos_neg_of_isOpen_mem_midpoint simple visible
      (neighborhood.carrier_isOpen.inter baseNeighborhood.carrier_isOpen)
      midpoint_mem_intersection).1
  have neighborhood_positive_isConvex : Convex ℝ
      (neighborhood.carrier ∩ {point | 0 < blocker.diagonalHeight point}) := by
    exact neighborhood.carrier_isConvex.inter <|
      (convex_Ioi (0 : ℝ)).affine_preimage blocker.diagonalHeightAffine
  have base_positive_isConvex : Convex ℝ
      (baseNeighborhood.carrier ∩ {point | 0 < blocker.diagonalHeight point}) := by
    exact baseNeighborhood.carrier_isConvex.inter <|
      (convex_Ioi (0 : ℝ)).affine_preimage blocker.diagonalHeightAffine
  have neighborhood_positive_subset :
      neighborhood.carrier ∩ {point | 0 < blocker.diagonalHeight point} ⊆
        blocker.visibleBlockerCollar simple visible ∩
          {point | 0 < blocker.diagonalHeight point} := by
    intro member member_mem
    refine ⟨?_, member_mem.2⟩
    rw [RemovedTriangleHighestVertexData.visibleBlockerCollar, Set.mem_iUnion]
    exact ⟨index, member_mem.1⟩
  have base_positive_subset :
      baseNeighborhood.carrier ∩ {point | 0 < blocker.diagonalHeight point} ⊆
        blocker.visibleBlockerCollar simple visible ∩
          {point | 0 < blocker.diagonalHeight point} := by
    intro member member_mem
    refine ⟨?_, member_mem.2⟩
    rw [RemovedTriangleHighestVertexData.visibleBlockerCollar, Set.mem_iUnion]
    exact ⟨midpointIndex, member_mem.1⟩
  have base_to_bridge : JoinedIn
      (blocker.visibleBlockerCollar simple visible ∩
        {point | 0 < blocker.diagonalHeight point}) basePoint bridge :=
    JoinedIn.of_segment_subset <|
      (base_positive_isConvex.segment_subset
        ⟨basePoint_mem_base, basePoint_height_pos⟩
        ⟨bridge_mem_intersection.2, bridge_height_pos⟩).trans
          base_positive_subset
  have point_to_bridge : JoinedIn
      (blocker.visibleBlockerCollar simple visible ∩
        {point | 0 < blocker.diagonalHeight point}) point bridge :=
    JoinedIn.of_segment_subset <|
      (neighborhood_positive_isConvex.segment_subset
        ⟨point_mem_neighborhood, point_mem.2⟩
        ⟨bridge_mem_intersection.1, bridge_height_pos⟩).trans
          neighborhood_positive_subset
  exact base_to_bridge.trans point_to_bridge.symm

theorem RemovedTriangleHighestVertexData.negative_visibleBlockerCollar_isPathConnected
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    IsPathConnected
      (blocker.visibleBlockerCollar simple visible ∩
        {point | blocker.diagonalHeight point < 0}) := by
  let diagonal := openSegment ℝ
    (rotatePolygon polygon shift (Fin.last (n + 1)))
    (rotatePolygon polygon shift blocker.index)
  let midpointIndex : {point // point ∈ diagonal} :=
    ⟨blocker.diagonalMidpoint, blocker.diagonalMidpoint_mem_openDiagonal⟩
  let baseNeighborhood :=
    blocker.visibleBlockerLocalCollarData simple visible midpointIndex
  have midpoint_mem_base : blocker.diagonalMidpoint ∈ baseNeighborhood.carrier :=
    baseNeighborhood.joiningSegment_subset (left_mem_segment ℝ _ _)
  obtain ⟨basePoint, basePoint_mem_base, basePoint_height_neg⟩ :=
    (blocker.exists_diagonalHeight_pos_neg_of_isOpen_mem_midpoint simple visible
      baseNeighborhood.carrier_isOpen midpoint_mem_base).2
  have basePoint_mem_collar : basePoint ∈
      blocker.visibleBlockerCollar simple visible := by
    rw [RemovedTriangleHighestVertexData.visibleBlockerCollar, Set.mem_iUnion]
    exact ⟨midpointIndex, basePoint_mem_base⟩
  refine ⟨basePoint, ⟨basePoint_mem_collar, basePoint_height_neg⟩, ?_⟩
  intro point point_mem
  have point_mem_collar := point_mem.1
  rw [RemovedTriangleHighestVertexData.visibleBlockerCollar,
    Set.mem_iUnion] at point_mem_collar
  obtain ⟨index, point_mem_neighborhood⟩ := point_mem_collar
  let neighborhood := blocker.visibleBlockerLocalCollarData simple visible index
  have midpoint_mem_neighborhood : blocker.diagonalMidpoint ∈ neighborhood.carrier :=
    neighborhood.joiningSegment_subset (left_mem_segment ℝ _ _)
  have midpoint_mem_intersection : blocker.diagonalMidpoint ∈
      neighborhood.carrier ∩ baseNeighborhood.carrier :=
    ⟨midpoint_mem_neighborhood, midpoint_mem_base⟩
  obtain ⟨bridge, bridge_mem_intersection, bridge_height_neg⟩ :=
    (blocker.exists_diagonalHeight_pos_neg_of_isOpen_mem_midpoint simple visible
      (neighborhood.carrier_isOpen.inter baseNeighborhood.carrier_isOpen)
      midpoint_mem_intersection).2
  have neighborhood_negative_isConvex : Convex ℝ
      (neighborhood.carrier ∩ {point | blocker.diagonalHeight point < 0}) := by
    exact neighborhood.carrier_isConvex.inter <|
      (convex_Iio (0 : ℝ)).affine_preimage blocker.diagonalHeightAffine
  have base_negative_isConvex : Convex ℝ
      (baseNeighborhood.carrier ∩ {point | blocker.diagonalHeight point < 0}) := by
    exact baseNeighborhood.carrier_isConvex.inter <|
      (convex_Iio (0 : ℝ)).affine_preimage blocker.diagonalHeightAffine
  have neighborhood_negative_subset :
      neighborhood.carrier ∩ {point | blocker.diagonalHeight point < 0} ⊆
        blocker.visibleBlockerCollar simple visible ∩
          {point | blocker.diagonalHeight point < 0} := by
    intro member member_mem
    refine ⟨?_, member_mem.2⟩
    rw [RemovedTriangleHighestVertexData.visibleBlockerCollar, Set.mem_iUnion]
    exact ⟨index, member_mem.1⟩
  have base_negative_subset :
      baseNeighborhood.carrier ∩ {point | blocker.diagonalHeight point < 0} ⊆
        blocker.visibleBlockerCollar simple visible ∩
          {point | blocker.diagonalHeight point < 0} := by
    intro member member_mem
    refine ⟨?_, member_mem.2⟩
    rw [RemovedTriangleHighestVertexData.visibleBlockerCollar, Set.mem_iUnion]
    exact ⟨midpointIndex, member_mem.1⟩
  have base_to_bridge : JoinedIn
      (blocker.visibleBlockerCollar simple visible ∩
        {point | blocker.diagonalHeight point < 0}) basePoint bridge :=
    JoinedIn.of_segment_subset <|
      (base_negative_isConvex.segment_subset
        ⟨basePoint_mem_base, basePoint_height_neg⟩
        ⟨bridge_mem_intersection.2, bridge_height_neg⟩).trans
          base_negative_subset
  have point_to_bridge : JoinedIn
      (blocker.visibleBlockerCollar simple visible ∩
        {point | blocker.diagonalHeight point < 0}) point bridge :=
    JoinedIn.of_segment_subset <|
      (neighborhood_negative_isConvex.segment_subset
        ⟨point_mem_neighborhood, point_mem.2⟩
        ⟨bridge_mem_intersection.1, bridge_height_neg⟩).trans
          neighborhood_negative_subset
  exact base_to_bridge.trans point_to_bridge.symm

theorem RemovedTriangleHighestVertexData.diagonalHeight_eq_zero_of_mem_affineSegment
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate) {point : Plane}
    (point_mem : point ∈ affineSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index)) :
    blocker.diagonalHeight point = 0 := by
  rw [affineSegment_eq_segment, segment_eq_image_lineMap] at point_mem
  obtain ⟨parameter, _, point_eq⟩ := point_mem
  rw [← point_eq]
  exact blocker.diagonalHeight_lineMap parameter

theorem RemovedTriangleHighestVertexData.lowerChain_index_zero
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    (blocker.lowerChainData visible).index 0 = Fin.last (n + 1) := by
  change blocker.lowerChainIndex 0 = Fin.last (n + 1)
  exact blocker.lowerChainIndex_zero

theorem RemovedTriangleHighestVertexData.lowerChain_index_last
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    (blocker.lowerChainData visible).index
      (Fin.last (blocker.index.val + 1)) = blocker.index := by
  change blocker.lowerChainIndex (Fin.last (blocker.index.val + 1)) = blocker.index
  apply Fin.ext
  change (Fin.last blocker.index.val).val = blocker.index.val
  simp only [Fin.val_last]

theorem RemovedTriangleHighestVertexData.upperChain_index_zero
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    (blocker.upperChainData visible).index 0 = blocker.index := by
  change blocker.upperChainIndex 0 = blocker.index
  apply Fin.ext
  simp only [blocker.upperChainIndex_val, Fin.val_zero, add_zero]

theorem RemovedTriangleHighestVertexData.upperChain_index_last
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    (blocker.upperChainData visible).index
      (Fin.last (n + 1 - blocker.index.val)) = Fin.last (n + 1) := by
  change blocker.upperChainIndex (Fin.last (n + 1 - blocker.index.val)) = _
  apply Fin.ext
  simp only [blocker.upperChainIndex_val, Fin.val_last]
  omega

theorem RemovedTriangleHighestVertexData.openDiagonal_subset_lower_boundary
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index) ⊆
      (blocker.lowerChainData visible).toPolygon.boundary ℝ := by
  intro point point_mem
  rw [Polygon.boundary]
  apply Set.mem_iUnion_of_mem (Fin.last (blocker.index.val + 1))
  rw [(blocker.lowerChainData visible).edgeSet_last,
    blocker.lowerChain_index_last visible, blocker.lowerChain_index_zero visible,
    affineSegment_eq_segment, segment_symm ℝ]
  exact openSegment_subset_segment ℝ _ _ point_mem

theorem RemovedTriangleHighestVertexData.openDiagonal_subset_upper_boundary
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index) ⊆
      (blocker.upperChainData visible).toPolygon.boundary ℝ := by
  intro point point_mem
  rw [Polygon.boundary]
  apply Set.mem_iUnion_of_mem (Fin.last (n + 1 - blocker.index.val))
  rw [(blocker.upperChainData visible).edgeSet_last,
    blocker.upperChain_index_last visible, blocker.upperChain_index_zero visible,
    affineSegment_eq_segment]
  exact openSegment_subset_segment ℝ _ _ point_mem

theorem RemovedTriangleHighestVertexData.not_mem_lower_boundary_of_mem_collar_of_height_ne
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {point : Plane}
    (point_mem_collar : point ∈ blocker.visibleBlockerCollar simple visible)
    (height_ne : blocker.diagonalHeight point ≠ 0) :
    point ∉ (blocker.lowerChainData visible).toPolygon.boundary ℝ := by
  intro point_mem_boundary
  rcases (blocker.lowerChainData visible).boundary_subset_boundary_union_diagonal
      point_mem_boundary with point_mem_original | point_mem_diagonal
  · exact (blocker.visibleBlockerCollar_subset_inside simple visible
      point_mem_collar).1 point_mem_original
  · rw [blocker.lowerChain_index_last visible,
      blocker.lowerChain_index_zero visible, affineSegment_comm] at point_mem_diagonal
    exact height_ne (blocker.diagonalHeight_eq_zero_of_mem_affineSegment
      point_mem_diagonal)

theorem RemovedTriangleHighestVertexData.not_mem_upper_boundary_of_mem_collar_of_height_ne
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {point : Plane}
    (point_mem_collar : point ∈ blocker.visibleBlockerCollar simple visible)
    (height_ne : blocker.diagonalHeight point ≠ 0) :
    point ∉ (blocker.upperChainData visible).toPolygon.boundary ℝ := by
  intro point_mem_boundary
  rcases (blocker.upperChainData visible).boundary_subset_boundary_union_diagonal
      point_mem_boundary with point_mem_original | point_mem_diagonal
  · exact (blocker.visibleBlockerCollar_subset_inside simple visible
      point_mem_collar).1 point_mem_original
  · rw [blocker.upperChain_index_last visible,
      blocker.upperChain_index_zero visible] at point_mem_diagonal
    exact height_ne (blocker.diagonalHeight_eq_zero_of_mem_affineSegment
      point_mem_diagonal)

theorem RemovedTriangleHighestVertexData.mem_collar_xor_subpolygonInside_of_height_ne
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {point : Plane}
    (point_mem_collar : point ∈ blocker.visibleBlockerCollar simple visible)
    (height_ne : blocker.diagonalHeight point ≠ 0) :
    Xor
      (point ∈ polygonInside (blocker.lowerChainData visible).toPolygon)
      (point ∈ polygonInside (blocker.upperChainData visible).toPolygon) := by
  have point_mem_original :=
    blocker.visibleBlockerCollar_subset_inside simple visible point_mem_collar
  exact (blocker.mem_polygonInside_iff_xor_visibleBlockerSplit visible
    point_mem_original.1
    (blocker.not_mem_lower_boundary_of_mem_collar_of_height_ne simple visible
      point_mem_collar height_ne)
    (blocker.not_mem_upper_boundary_of_mem_collar_of_height_ne simple visible
      point_mem_collar height_ne)).mp point_mem_original

theorem RemovedTriangleHighestVertexData.mem_openDiagonal_of_mem_collar_of_height_zero
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {point : Plane}
    (point_mem_collar : point ∈ blocker.visibleBlockerCollar simple visible)
    (height_zero : blocker.diagonalHeight point = 0) :
    point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index) := by
  rw [RemovedTriangleHighestVertexData.visibleBlockerCollar,
    Set.mem_iUnion] at point_mem_collar
  obtain ⟨index, point_mem_local⟩ := point_mem_collar
  have point_mem_wedge :=
    (blocker.visibleBlockerLocalCollarData simple visible index)
      |>.carrier_subset_wedge point_mem_local
  exact blocker.mem_openDiagonal_of_height_zero
    (blocker.endpointCoords_pos_of_visible simple visible).1 height_zero
    point_mem_wedge.1.1.2 point_mem_wedge.1.2

theorem RemovedTriangleHighestVertexData.height_ne_zero_of_mem_lowerInside_collar
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {point : Plane}
    (point_mem : point ∈
      polygonInside (blocker.lowerChainData visible).toPolygon ∩
        blocker.visibleBlockerCollar simple visible) :
    blocker.diagonalHeight point ≠ 0 := by
  intro height_zero
  exact point_mem.1.1 (blocker.openDiagonal_subset_lower_boundary visible
    (blocker.mem_openDiagonal_of_mem_collar_of_height_zero simple visible
      point_mem.2 height_zero))

theorem RemovedTriangleHighestVertexData.height_ne_zero_of_mem_upperInside_collar
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {point : Plane}
    (point_mem : point ∈
      polygonInside (blocker.upperChainData visible).toPolygon ∩
        blocker.visibleBlockerCollar simple visible) :
    blocker.diagonalHeight point ≠ 0 := by
  intro height_zero
  exact point_mem.1.1 (blocker.openDiagonal_subset_upper_boundary visible
    (blocker.mem_openDiagonal_of_mem_collar_of_height_zero simple visible
      point_mem.2 height_zero))

theorem RemovedTriangleHighestVertexData.lowerInside_inter_collar_nonempty
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    (polygonInside (blocker.lowerChainData visible).toPolygon ∩
      blocker.visibleBlockerCollar simple visible).Nonempty := by
  let lower := blocker.lowerChainData visible
  have midpoint_mem_boundary : blocker.diagonalMidpoint ∈ lower.toPolygon.boundary ℝ :=
    blocker.openDiagonal_subset_lower_boundary visible
      blocker.diagonalMidpoint_mem_openDiagonal
  have midpoint_mem_closure : blocker.diagonalMidpoint ∈
      closure (polygonInside lower.toPolygon) := by
    rw [← (lower.simple (simple.rotate shift)).frontier_polygonInside_eq_boundary]
      at midpoint_mem_boundary
    exact frontier_subset_closure midpoint_mem_boundary
  have midpoint_mem_collar := blocker.openDiagonal_subset_visibleBlockerCollar
    simple visible blocker.diagonalMidpoint_mem_openDiagonal
  obtain ⟨point, point_mem_collar, point_mem_lower⟩ :=
    mem_closure_iff.mp midpoint_mem_closure
      (blocker.visibleBlockerCollar simple visible)
      (blocker.visibleBlockerCollar_isOpen simple visible) midpoint_mem_collar
  exact ⟨point, point_mem_lower, point_mem_collar⟩

theorem RemovedTriangleHighestVertexData.upperInside_inter_collar_nonempty
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    (polygonInside (blocker.upperChainData visible).toPolygon ∩
      blocker.visibleBlockerCollar simple visible).Nonempty := by
  let upper := blocker.upperChainData visible
  have midpoint_mem_boundary : blocker.diagonalMidpoint ∈ upper.toPolygon.boundary ℝ :=
    blocker.openDiagonal_subset_upper_boundary visible
      blocker.diagonalMidpoint_mem_openDiagonal
  have midpoint_mem_closure : blocker.diagonalMidpoint ∈
      closure (polygonInside upper.toPolygon) := by
    rw [← (upper.simple (simple.rotate shift)).frontier_polygonInside_eq_boundary]
      at midpoint_mem_boundary
    exact frontier_subset_closure midpoint_mem_boundary
  have midpoint_mem_collar := blocker.openDiagonal_subset_visibleBlockerCollar
    simple visible blocker.diagonalMidpoint_mem_openDiagonal
  obtain ⟨point, point_mem_collar, point_mem_upper⟩ :=
    mem_closure_iff.mp midpoint_mem_closure
      (blocker.visibleBlockerCollar simple visible)
      (blocker.visibleBlockerCollar_isOpen simple visible) midpoint_mem_collar
  exact ⟨point, point_mem_upper, point_mem_collar⟩

theorem RemovedTriangleHighestVertexData.visibleBlockerCollar_side_dichotomy
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    ((polygonInside (blocker.lowerChainData visible).toPolygon ∩
          blocker.visibleBlockerCollar simple visible =
        blocker.visibleBlockerCollar simple visible ∩
          {point | 0 < blocker.diagonalHeight point}) ∧
      (polygonInside (blocker.upperChainData visible).toPolygon ∩
          blocker.visibleBlockerCollar simple visible =
        blocker.visibleBlockerCollar simple visible ∩
          {point | blocker.diagonalHeight point < 0})) ∨
    ((polygonInside (blocker.lowerChainData visible).toPolygon ∩
          blocker.visibleBlockerCollar simple visible =
        blocker.visibleBlockerCollar simple visible ∩
          {point | blocker.diagonalHeight point < 0}) ∧
      (polygonInside (blocker.upperChainData visible).toPolygon ∩
          blocker.visibleBlockerCollar simple visible =
        blocker.visibleBlockerCollar simple visible ∩
          {point | 0 < blocker.diagonalHeight point})) := by
  let lower := blocker.lowerChainData visible
  let upper := blocker.upperChainData visible
  let collar := blocker.visibleBlockerCollar simple visible
  let positive : Set Plane := collar ∩ {point | 0 < blocker.diagonalHeight point}
  let negative : Set Plane := collar ∩ {point | blocker.diagonalHeight point < 0}
  have oriented := blocker.visibleBlockerOrientationData simple visible
  obtain ⟨lowerPoint, lowerPoint_mem_lower, lowerPoint_mem_collar⟩ :=
    blocker.lowerInside_inter_collar_nonempty simple visible
  have lowerPoint_height_ne : blocker.diagonalHeight lowerPoint ≠ 0 :=
    blocker.height_ne_zero_of_mem_lowerInside_collar simple visible
      ⟨lowerPoint_mem_lower, lowerPoint_mem_collar⟩
  rcases lowerPoint_height_ne.lt_or_gt with lowerPoint_height_neg |
      lowerPoint_height_pos
  · right
    have negative_cover : negative ⊆
        polygonInside lower.toPolygon ∪ polygonOutside lower.toPolygon := by
      intro point point_mem
      rw [polygonInside_union_polygonOutside]
      exact blocker.not_mem_lower_boundary_of_mem_collar_of_height_ne simple visible
        point_mem.1 (ne_of_lt point_mem.2)
    have negative_subset_lower : negative ⊆ polygonInside lower.toPolygon :=
      blocker.negative_visibleBlockerCollar_isPathConnected simple visible
        |>.isConnected.isPreconnected.subset_left_of_subset_union
          (polygonInside_isOpen lower.toPolygon) (polygonOutside_isOpen lower.toPolygon)
          (polygonInside_disjoint_polygonOutside lower.toPolygon) negative_cover
          ⟨lowerPoint, ⟨lowerPoint_mem_collar, lowerPoint_height_neg⟩,
            lowerPoint_mem_lower⟩
    obtain ⟨upperPoint, upperPoint_mem_upper, upperPoint_mem_collar⟩ :=
      blocker.upperInside_inter_collar_nonempty simple visible
    have upperPoint_height_ne : blocker.diagonalHeight upperPoint ≠ 0 :=
      blocker.height_ne_zero_of_mem_upperInside_collar simple visible
        ⟨upperPoint_mem_upper, upperPoint_mem_collar⟩
    have upperPoint_height_pos : 0 < blocker.diagonalHeight upperPoint := by
      rcases upperPoint_height_ne.lt_or_gt with upperPoint_height_neg |
          upperPoint_height_pos
      · exact (Set.disjoint_left.mp oriented.lower_upper_disjoint
          (negative_subset_lower ⟨upperPoint_mem_collar, upperPoint_height_neg⟩)
          upperPoint_mem_upper).elim
      · exact upperPoint_height_pos
    have positive_cover : positive ⊆
        polygonInside upper.toPolygon ∪ polygonOutside upper.toPolygon := by
      intro point point_mem
      rw [polygonInside_union_polygonOutside]
      exact blocker.not_mem_upper_boundary_of_mem_collar_of_height_ne simple visible
        point_mem.1 (ne_of_gt point_mem.2)
    have positive_subset_upper : positive ⊆ polygonInside upper.toPolygon :=
      blocker.positive_visibleBlockerCollar_isPathConnected simple visible
        |>.isConnected.isPreconnected.subset_left_of_subset_union
          (polygonInside_isOpen upper.toPolygon) (polygonOutside_isOpen upper.toPolygon)
          (polygonInside_disjoint_polygonOutside upper.toPolygon) positive_cover
          ⟨upperPoint, ⟨upperPoint_mem_collar, upperPoint_height_pos⟩,
            upperPoint_mem_upper⟩
    constructor
    · apply Set.Subset.antisymm
      · intro point point_mem
        have height_ne := blocker.height_ne_zero_of_mem_lowerInside_collar simple visible
          point_mem
        rcases height_ne.lt_or_gt with height_neg | height_pos
        · exact ⟨point_mem.2, height_neg⟩
        · exact (Set.disjoint_left.mp oriented.lower_upper_disjoint point_mem.1
            (positive_subset_upper ⟨point_mem.2, height_pos⟩)).elim
      · intro point point_mem
        exact ⟨negative_subset_lower point_mem, point_mem.1⟩
    · apply Set.Subset.antisymm
      · intro point point_mem
        have height_ne := blocker.height_ne_zero_of_mem_upperInside_collar simple visible
          point_mem
        rcases height_ne.lt_or_gt with height_neg | height_pos
        · exact (Set.disjoint_left.mp oriented.lower_upper_disjoint
            (negative_subset_lower ⟨point_mem.2, height_neg⟩) point_mem.1).elim
        · exact ⟨point_mem.2, height_pos⟩
      · intro point point_mem
        exact ⟨positive_subset_upper point_mem, point_mem.1⟩
  · left
    have positive_cover : positive ⊆
        polygonInside lower.toPolygon ∪ polygonOutside lower.toPolygon := by
      intro point point_mem
      rw [polygonInside_union_polygonOutside]
      exact blocker.not_mem_lower_boundary_of_mem_collar_of_height_ne simple visible
        point_mem.1 (ne_of_gt point_mem.2)
    have positive_subset_lower : positive ⊆ polygonInside lower.toPolygon :=
      blocker.positive_visibleBlockerCollar_isPathConnected simple visible
        |>.isConnected.isPreconnected.subset_left_of_subset_union
          (polygonInside_isOpen lower.toPolygon) (polygonOutside_isOpen lower.toPolygon)
          (polygonInside_disjoint_polygonOutside lower.toPolygon) positive_cover
          ⟨lowerPoint, ⟨lowerPoint_mem_collar, lowerPoint_height_pos⟩,
            lowerPoint_mem_lower⟩
    obtain ⟨upperPoint, upperPoint_mem_upper, upperPoint_mem_collar⟩ :=
      blocker.upperInside_inter_collar_nonempty simple visible
    have upperPoint_height_ne : blocker.diagonalHeight upperPoint ≠ 0 :=
      blocker.height_ne_zero_of_mem_upperInside_collar simple visible
        ⟨upperPoint_mem_upper, upperPoint_mem_collar⟩
    have upperPoint_height_neg : blocker.diagonalHeight upperPoint < 0 := by
      rcases upperPoint_height_ne.lt_or_gt with upperPoint_height_neg |
          upperPoint_height_pos
      · exact upperPoint_height_neg
      · exact (Set.disjoint_left.mp oriented.lower_upper_disjoint
          (positive_subset_lower ⟨upperPoint_mem_collar, upperPoint_height_pos⟩)
          upperPoint_mem_upper).elim
    have negative_cover : negative ⊆
        polygonInside upper.toPolygon ∪ polygonOutside upper.toPolygon := by
      intro point point_mem
      rw [polygonInside_union_polygonOutside]
      exact blocker.not_mem_upper_boundary_of_mem_collar_of_height_ne simple visible
        point_mem.1 (ne_of_lt point_mem.2)
    have negative_subset_upper : negative ⊆ polygonInside upper.toPolygon :=
      blocker.negative_visibleBlockerCollar_isPathConnected simple visible
        |>.isConnected.isPreconnected.subset_left_of_subset_union
          (polygonInside_isOpen upper.toPolygon) (polygonOutside_isOpen upper.toPolygon)
          (polygonInside_disjoint_polygonOutside upper.toPolygon) negative_cover
          ⟨upperPoint, ⟨upperPoint_mem_collar, upperPoint_height_neg⟩,
            upperPoint_mem_upper⟩
    constructor
    · apply Set.Subset.antisymm
      · intro point point_mem
        have height_ne := blocker.height_ne_zero_of_mem_lowerInside_collar simple visible
          point_mem
        rcases height_ne.lt_or_gt with height_neg | height_pos
        · exact (Set.disjoint_left.mp oriented.lower_upper_disjoint point_mem.1
            (negative_subset_upper ⟨point_mem.2, height_neg⟩)).elim
        · exact ⟨point_mem.2, height_pos⟩
      · intro point point_mem
        exact ⟨positive_subset_lower point_mem, point_mem.1⟩
    · apply Set.Subset.antisymm
      · intro point point_mem
        have height_ne := blocker.height_ne_zero_of_mem_upperInside_collar simple visible
          point_mem
        rcases height_ne.lt_or_gt with height_neg | height_pos
        · exact ⟨point_mem.2, height_neg⟩
        · exact (Set.disjoint_left.mp oriented.lower_upper_disjoint
            (positive_subset_lower ⟨point_mem.2, height_pos⟩) point_mem.1).elim
      · intro point point_mem
        exact ⟨negative_subset_upper point_mem, point_mem.1⟩

theorem RemovedTriangleHighestVertexData.lowerInside_inter_visibleBlockerCollar_isPathConnected
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    IsPathConnected
      (polygonInside (blocker.lowerChainData visible).toPolygon ∩
        blocker.visibleBlockerCollar simple visible) := by
  rcases blocker.visibleBlockerCollar_side_dichotomy simple visible with
    ⟨lower_eq, _⟩ | ⟨lower_eq, _⟩
  · rw [lower_eq]
    exact blocker.positive_visibleBlockerCollar_isPathConnected simple visible
  · rw [lower_eq]
    exact blocker.negative_visibleBlockerCollar_isPathConnected simple visible

theorem RemovedTriangleHighestVertexData.upperInside_inter_visibleBlockerCollar_isPathConnected
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    IsPathConnected
      (polygonInside (blocker.upperChainData visible).toPolygon ∩
        blocker.visibleBlockerCollar simple visible) := by
  rcases blocker.visibleBlockerCollar_side_dichotomy simple visible with
    ⟨_, upper_eq⟩ | ⟨_, upper_eq⟩
  · rw [upper_eq]
    exact blocker.negative_visibleBlockerCollar_isPathConnected simple visible
  · rw [upper_eq]
    exact blocker.positive_visibleBlockerCollar_isPathConnected simple visible

theorem RemovedTriangleHighestVertexData.mem_openDiagonal_of_mem_lower_boundary_of_not_original
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {point : Plane}
    (point_mem_boundary : point ∈
      (blocker.lowerChainData visible).toPolygon.boundary ℝ)
    (point_not_original : point ∉ (rotatePolygon polygon shift).boundary ℝ) :
    point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index) := by
  have point_mem_diagonal :=
    ((blocker.lowerChainData visible).boundary_subset_boundary_union_diagonal
      point_mem_boundary).resolve_left point_not_original
  rw [blocker.lowerChain_index_last visible,
    blocker.lowerChain_index_zero visible, affineSegment_comm,
    affineSegment_eq_segment] at point_mem_diagonal
  apply mem_openSegment_of_ne_left_right
  · intro point_eq
    apply point_not_original
    rw [← point_eq, Polygon.boundary]
    exact Set.mem_iUnion_of_mem (Fin.last (n + 1))
      (left_mem_affineSegment ℝ _ _)
  · intro point_eq
    apply point_not_original
    rw [← point_eq, Polygon.boundary]
    exact Set.mem_iUnion_of_mem blocker.index
      (left_mem_affineSegment ℝ _ _)
  · exact point_mem_diagonal

theorem RemovedTriangleHighestVertexData.mem_openDiagonal_of_mem_upper_boundary_of_not_original
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    {point : Plane}
    (point_mem_boundary : point ∈
      (blocker.upperChainData visible).toPolygon.boundary ℝ)
    (point_not_original : point ∉ (rotatePolygon polygon shift).boundary ℝ) :
    point ∈ openSegment ℝ
      (rotatePolygon polygon shift (Fin.last (n + 1)))
      (rotatePolygon polygon shift blocker.index) := by
  have point_mem_diagonal :=
    ((blocker.upperChainData visible).boundary_subset_boundary_union_diagonal
      point_mem_boundary).resolve_left point_not_original
  rw [blocker.upperChain_index_last visible,
    blocker.upperChain_index_zero visible, affineSegment_eq_segment]
    at point_mem_diagonal
  apply mem_openSegment_of_ne_left_right
  · intro point_eq
    apply point_not_original
    rw [← point_eq, Polygon.boundary]
    exact Set.mem_iUnion_of_mem (Fin.last (n + 1))
      (left_mem_affineSegment ℝ _ _)
  · intro point_eq
    apply point_not_original
    rw [← point_eq, Polygon.boundary]
    exact Set.mem_iUnion_of_mem blocker.index
      (left_mem_affineSegment ℝ _ _)
  · exact point_mem_diagonal

theorem RemovedTriangleHighestVertexData.polygonInside_eq_visibleBlockerSplit
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ)) :
    polygonInside (rotatePolygon polygon shift) =
      polygonInside (blocker.lowerChainData visible).toPolygon ∪
        polygonInside (blocker.upperChainData visible).toPolygon ∪
          openSegment ℝ
            (rotatePolygon polygon shift (Fin.last (n + 1)))
            (rotatePolygon polygon shift blocker.index) := by
  let lower := blocker.lowerChainData visible
  let upper := blocker.upperChainData visible
  have oriented := blocker.visibleBlockerOrientationData simple visible
  ext point
  constructor
  · intro point_mem_original
    by_cases point_mem_lower_boundary : point ∈ lower.toPolygon.boundary ℝ
    · exact Or.inr (blocker.mem_openDiagonal_of_mem_lower_boundary_of_not_original
        visible point_mem_lower_boundary point_mem_original.1)
    · by_cases point_mem_upper_boundary : point ∈ upper.toPolygon.boundary ℝ
      · exact Or.inr (blocker.mem_openDiagonal_of_mem_upper_boundary_of_not_original
          visible point_mem_upper_boundary point_mem_original.1)
      · have parity_xor :=
          (blocker.mem_polygonInside_iff_xor_visibleBlockerSplit visible
            point_mem_original.1 point_mem_lower_boundary point_mem_upper_boundary).mp
            point_mem_original
        rcases parity_xor with ⟨point_mem_lower, _⟩ | ⟨point_mem_upper, _⟩
        · exact Or.inl (Or.inl point_mem_lower)
        · exact Or.inl (Or.inr point_mem_upper)
  · rintro ((point_mem_lower | point_mem_upper) | point_mem_diagonal)
    · exact oriented.lower_inside_subset point_mem_lower
    · exact oriented.upper_inside_subset point_mem_upper
    · exact oriented.diagonal_inside point_mem_diagonal

theorem RemovedTriangleHighestVertexData.polygonInside_isSimplyConnected_of_visibleBlocker
    {n : ℕ} {polygon : Polygon Plane (n + 2)} {shift : Fin (n + 2)}
    {candidate : RotatedExtremeVertexData polygon shift}
    (blocker : RemovedTriangleHighestVertexData candidate)
    (simple : SimplePolygonData polygon)
    (visible : Disjoint
      (openSegment ℝ
        (rotatePolygon polygon shift (Fin.last (n + 1)))
        (rotatePolygon polygon shift blocker.index))
      ((rotatePolygon polygon shift).boundary ℝ))
    (lower_isSimplyConnected : IsSimplyConnected
      (polygonInside (blocker.lowerChainData visible).toPolygon))
    (upper_isSimplyConnected : IsSimplyConnected
      (polygonInside (blocker.upperChainData visible).toPolygon)) :
    IsSimplyConnected (polygonInside (rotatePolygon polygon shift)) := by
  let lowerInside := polygonInside (blocker.lowerChainData visible).toPolygon
  let upperInside := polygonInside (blocker.upperChainData visible).toPolygon
  let collar := blocker.visibleBlockerCollar simple visible
  let lowerSide := lowerInside ∪ collar
  let upperSide := upperInside ∪ collar
  have oriented := blocker.visibleBlockerOrientationData simple visible
  have lowerSide_isSimplyConnected : IsSimplyConnected lowerSide := by
    exact isSimplyConnected_union_of_isOpen
      (polygonInside_isOpen _) (blocker.visibleBlockerCollar_isOpen simple visible)
      lower_isSimplyConnected
      (blocker.visibleBlockerCollar_isSimplyConnected simple visible)
      (blocker.lowerInside_inter_visibleBlockerCollar_isPathConnected simple visible)
  have upperSide_isSimplyConnected : IsSimplyConnected upperSide := by
    exact isSimplyConnected_union_of_isOpen
      (polygonInside_isOpen _) (blocker.visibleBlockerCollar_isOpen simple visible)
      upper_isSimplyConnected
      (blocker.visibleBlockerCollar_isSimplyConnected simple visible)
      (blocker.upperInside_inter_visibleBlockerCollar_isPathConnected simple visible)
  have sides_inter : lowerSide ∩ upperSide = collar := by
    rw [Set.ext_iff]
    intro point
    constructor
    · rintro ⟨point_mem_lower | point_mem_collar,
          point_mem_upper | point_mem_collar'⟩
      · exact (Set.disjoint_left.mp oriented.lower_upper_disjoint
          point_mem_lower point_mem_upper).elim
      · exact point_mem_collar'
      · exact point_mem_collar
      · exact point_mem_collar
    · intro point_mem_collar
      exact ⟨Or.inr point_mem_collar, Or.inr point_mem_collar⟩
  have sides_cover : polygonInside (rotatePolygon polygon shift) =
      lowerSide ∪ upperSide := by
    rw [Set.ext_iff]
    intro point
    constructor
    · intro point_mem
      rw [blocker.polygonInside_eq_visibleBlockerSplit simple visible] at point_mem
      rcases point_mem with ((point_mem_lower | point_mem_upper) | point_mem_diagonal)
      · exact Or.inl (Or.inl point_mem_lower)
      · exact Or.inr (Or.inl point_mem_upper)
      · exact Or.inl (Or.inr
          (blocker.openDiagonal_subset_visibleBlockerCollar simple visible
            point_mem_diagonal))
    · intro point_mem
      simp only [lowerSide, upperSide, lowerInside, upperInside,
        Set.mem_union] at point_mem
      rcases point_mem with ((point_mem_lower | point_mem_collar) |
        (point_mem_upper | point_mem_collar))
      · exact oriented.lower_inside_subset point_mem_lower
      · exact blocker.visibleBlockerCollar_subset_inside simple visible
          point_mem_collar
      · exact oriented.upper_inside_subset point_mem_upper
      · exact blocker.visibleBlockerCollar_subset_inside simple visible
          point_mem_collar
  rw [sides_cover]
  exact isSimplyConnected_union_of_isOpen
    ((polygonInside_isOpen _).union
      (blocker.visibleBlockerCollar_isOpen simple visible))
    ((polygonInside_isOpen _).union
      (blocker.visibleBlockerCollar_isOpen simple visible))
    lowerSide_isSimplyConnected upperSide_isSimplyConnected
    (sides_inter ▸
      (blocker.visibleBlockerCollar_isSimplyConnected simple visible).isPathConnected)
theorem SimplePolygonData.polygonInside_isSimplyConnected
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    IsSimplyConnected (polygonInside polygon) := by
  induction vertexCount using Nat.strong_induction_on with
  | ind vertexCount inductionHypothesis =>
      have three_le : 3 ≤ vertexCount := simple.three_le
      by_cases vertexCount_eq : vertexCount = 3
      · subst vertexCount
        exact simple.polygonInside_isSimplyConnected_three
      · obtain ⟨n, rfl⟩ : ∃ n, vertexCount = n + 2 := by
          use vertexCount - 2
          omega
        have two_le : 2 ≤ n := by omega
        obtain ⟨shift, candidate⟩ := simple.exists_rotatedExtremeVertexData
        rcases candidate.dropLastEarData_or_exists_visibleBlocker simple two_le with
          ear_nonempty | ⟨blocker, visible⟩
        · obtain ⟨ear⟩ := ear_nonempty
          have rotated_simple : SimplePolygonData (rotatePolygon polygon shift) :=
            simple.rotate shift
          have reduced_simple : SimplePolygonData
              (dropLastPolygon (rotatePolygon polygon shift)) :=
            ear.dropLast_simple rotated_simple
          have reduced_isSimplyConnected : IsSimplyConnected
              (polygonInside (dropLastPolygon (rotatePolygon polygon shift))) :=
            inductionHypothesis (n + 1) (by omega) reduced_simple
          have rotated_isSimplyConnected :
              IsSimplyConnected (polygonInside (rotatePolygon polygon shift)) :=
            ear.polygonInside_isSimplyConnected reduced_isSimplyConnected
          rwa [rotatePolygon_polygonInside] at rotated_isSimplyConnected
        · let lower := blocker.lowerChainData visible
          let upper := blocker.upperChainData visible
          have rotated_simple : SimplePolygonData (rotatePolygon polygon shift) :=
            simple.rotate shift
          have lower_simple : SimplePolygonData lower.toPolygon :=
            lower.simple rotated_simple
          have upper_simple : SimplePolygonData upper.toPolygon :=
            upper.simple rotated_simple
          have index_ne_zero := blocker.index_ne_zero_of_visible visible
          have index_ne_penultimate := blocker.index_ne_penultimate_of_visible visible
          have index_val_pos : 0 < blocker.index.val :=
            Fin.pos_iff_ne_zero.mpr index_ne_zero
          have index_val_lt_n : blocker.index.val < n := by
            have index_is_lt := blocker.index.isLt
            have index_val_ne_n : blocker.index.val ≠ n := by
              intro index_val_eq
              apply index_ne_penultimate
              apply Fin.ext
              change blocker.index.val = n
              exact index_val_eq
            have index_val_ne_last : blocker.index.val ≠ n + 1 := by
              intro index_val_eq
              apply blocker.index_ne_last
              apply Fin.ext
              simpa only [Fin.val_last]
            omega
          have lower_isSimplyConnected :
              IsSimplyConnected (polygonInside lower.toPolygon) :=
            inductionHypothesis (blocker.index.val + 2) (by omega) lower_simple
          have upper_isSimplyConnected :
              IsSimplyConnected (polygonInside upper.toPolygon) :=
            inductionHypothesis ((n + 1 - blocker.index.val) + 1) (by omega)
              upper_simple
          have rotated_isSimplyConnected :
              IsSimplyConnected (polygonInside (rotatePolygon polygon shift)) :=
            blocker.polygonInside_isSimplyConnected_of_visibleBlocker simple visible
              lower_isSimplyConnected upper_isSimplyConnected
          rwa [rotatePolygon_polygonInside] at rotated_isSimplyConnected

theorem SimplePolygonData.normalizedPolygonInside_isSimplyConnected
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) :
    IsSimplyConnected (normalizedPolygonInside polygon) := by
  rw [← simple.polygonInside_eq_normalizedPolygonInside]
  exact simple.polygonInside_isSimplyConnected

noncomputable def SimplePolygonData.polygonJordanData
    {vertexCount : ℕ} {polygon : Polygon Plane vertexCount}
    (simple : SimplePolygonData polygon) : PolygonJordanData polygon :=
  simple.normalizedPolygonJordanData simple.normalizedPolygonInside_isSimplyConnected

def RotatableEarSelector : Prop :=
  ∀ {n : ℕ} (polygon : Polygon Plane (n + 2)), SimplePolygonData polygon → 2 ≤ n →
    ∃ shift : Fin (n + 2), Nonempty (DropLastEarData (rotatePolygon polygon shift))

theorem SimplePolygonData.polygonInside_isSimplyConnected_of_rotatableEarSelector
    (earSelector : RotatableEarSelector) {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon) :
    IsSimplyConnected (polygonInside polygon) := by
  induction vertexCount using Nat.strong_induction_on with
  | ind vertexCount inductionHypothesis =>
      have three_le : 3 ≤ vertexCount := simple.three_le
      by_cases vertexCount_eq : vertexCount = 3
      · subst vertexCount
        exact simple.polygonInside_isSimplyConnected_three
      · obtain ⟨n, rfl⟩ : ∃ n, vertexCount = n + 2 := by
          use vertexCount - 2
          omega
        have two_le : 2 ≤ n := by omega
        obtain ⟨shift, ⟨ear⟩⟩ := earSelector polygon simple two_le
        have rotated_simple : SimplePolygonData (rotatePolygon polygon shift) :=
          simple.rotate shift
        have reduced_simple : SimplePolygonData
            (dropLastPolygon (rotatePolygon polygon shift)) :=
          ear.dropLast_simple rotated_simple
        have reduced_isSimplyConnected :
            IsSimplyConnected
              (polygonInside (dropLastPolygon (rotatePolygon polygon shift))) :=
          inductionHypothesis (n + 1) (by omega) reduced_simple
        have rotated_isSimplyConnected :
            IsSimplyConnected (polygonInside (rotatePolygon polygon shift)) :=
          ear.polygonInside_isSimplyConnected reduced_isSimplyConnected
        rwa [rotatePolygon_polygonInside] at rotated_isSimplyConnected

theorem SimplePolygonData.normalizedPolygonInside_isSimplyConnected_of_rotatableEarSelector
    (earSelector : RotatableEarSelector) {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon) :
    IsSimplyConnected (normalizedPolygonInside polygon) := by
  let slope := polygonShearSlope polygon
  let sheared := shearPolygon slope polygon
  have sheared_simple : SimplePolygonData sheared := simple.shear slope
  have sheared_isSimplyConnected : IsSimplyConnected (polygonInside sheared) :=
    sheared_simple.polygonInside_isSimplyConnected_of_rotatableEarSelector earSelector
  change IsSimplyConnected ((planeShear slope).toHomeomorph ⁻¹' polygonInside sheared)
  exact (planeShear slope).toHomeomorph.isSimplyConnected_preimage.mpr
    sheared_isSimplyConnected

noncomputable def SimplePolygonData.polygonJordanData_of_rotatableEarSelector
    (earSelector : RotatableEarSelector) {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} (simple : SimplePolygonData polygon) :
    PolygonJordanData polygon :=
  simple.normalizedPolygonJordanData
    (simple.normalizedPolygonInside_isSimplyConnected_of_rotatableEarSelector earSelector)


end Submission
