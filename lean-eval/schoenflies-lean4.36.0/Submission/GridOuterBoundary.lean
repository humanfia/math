import Submission.GridPolygon
import Submission.SolidHull

namespace Submission

noncomputable section

theorem FineGridSelectedBoundaryCycleData.exists_northEdgeIndex
    {cells : Set SquareGridIndex} (selected : FineGridSelectedBoundaryCycleData cells)
    (cells_finite : cells.Finite)
    (no_four_way : ∀ vertex, ¬FineGridFourWayBoundary cells vertex) :
    ∃ edge : Fin selected.cycle.length,
      s((selected.cycle.getVert edge).val,
          (selected.cycle.getVert (finRotate selected.cycle.length edge)).val) =
        s(fineGridLowerLeftVertex selected.leftmost.cell,
          fineGridStep (fineGridLowerLeftVertex selected.leftmost.cell) .north) := by
  letI : Finite (FineGridBoundaryVertices cells) :=
    Set.finite_coe_iff.mpr (fineGridBoundaryVertices_finite cells_finite)
  letI : Fintype (FineGridBoundaryVertices cells) := Fintype.ofFinite _
  letI : (fineGridBoundaryGraph cells).LocallyFinite := fun _ => Fintype.ofFinite _
  have north_mem : FineGridDirection.north ∈
      fineGridBoundaryDirections cells selected.vertex.val := by
    rw [mem_fineGridBoundaryDirections]
    rw [selected.vertex_eq]
    exact selected.leftmost.north_boundary
  let northDirection :
      {direction // direction ∈ fineGridBoundaryDirections cells selected.vertex.val} :=
    ⟨.north, north_mem⟩
  let northNeighbor := fineGridBoundaryNeighbor selected.vertex northDirection
  have north_adj : (fineGridBoundaryGraph cells).Adj selected.vertex northNeighbor :=
    fineGridBoundaryGraph_adj_iff.mpr ⟨northDirection, rfl⟩
  have north_cycle_adj : selected.cycle.toSubgraph.Adj selected.vertex northNeighbor :=
    (selected.cycle_isCycle.adj_toSubgraph_iff_of_isCycles
      (fineGridBoundaryGraph_isCycles no_four_way)
      selected.cycle.start_mem_verts_toSubgraph northNeighbor).mpr north_adj
  obtain ⟨index, edge_eq, index_lt⟩ :=
    selected.cycle.toSubgraph_adj_iff.mp north_cycle_adj
  let edge : Fin selected.cycle.length := ⟨index, index_lt⟩
  refine ⟨edge, ?_⟩
  have edge_value_eq := congrArg (Sym2.map Subtype.val) edge_eq
  simp only [Sym2.map_mk] at edge_value_eq
  change s((selected.cycle.getVert index).val,
      (selected.cycle.getVert (finRotate selected.cycle.length edge)).val) = _
  rw [← fineGridCycle_getVert_succ_eq_finRotate selected.cycle_isCycle edge]
  change s((selected.cycle.getVert index).val,
      (selected.cycle.getVert (index + 1)).val) = _
  rw [edge_value_eq]
  simp [northNeighbor, northDirection, fineGridBoundaryNeighbor, selected.vertex_eq,
    FineGridLeftmostCellData.boundaryVertex]

def FineGridSelectedBoundaryCycleData.northMidpoint {cells : Set SquareGridIndex}
    (selected : FineGridSelectedBoundaryCycleData cells) (scale : ℝ) : Plane :=
  midpoint ℝ (fineGridPoint scale (fineGridLowerLeftVertex selected.leftmost.cell))
    (fineGridPoint scale
      (fineGridStep (fineGridLowerLeftVertex selected.leftmost.cell) .north))

theorem FineGridSelectedBoundaryCycleData.northMidpoint_coordinate
    {cells : Set SquareGridIndex} (selected : FineGridSelectedBoundaryCycleData cells)
    (scale : ℝ) (coordinate : Fin 2) :
    selected.northMidpoint scale coordinate =
      if coordinate = 0 then scale * (selected.leftmost.cell 0 : ℝ)
      else scale * ((selected.leftmost.cell 1 : ℝ) + 1 / 2) := by
  fin_cases coordinate <;>
    simp [FineGridSelectedBoundaryCycleData.northMidpoint, midpoint_eq_smul_add,
      fineGridPoint, fineGridLowerLeftVertex, fineGridStep] <;> ring

theorem mem_fineGridNorthSegment_iff {scale : ℝ} (scale_pos : 0 < scale)
    (vertex : SquareGridIndex) (point : Plane) :
    point ∈ segment ℝ (fineGridPoint scale vertex)
        (fineGridPoint scale (fineGridStep vertex .north)) ↔
      point 0 = scale * (vertex 0 : ℝ) ∧
        scale * (vertex 1 : ℝ) ≤ point 1 ∧
          point 1 ≤ scale * ((vertex 1 : ℝ) + 1) := by
  constructor
  · rintro ⟨firstWeight, secondWeight, firstWeight_nonneg, secondWeight_nonneg,
      weights_sum, rfl⟩
    have x_algebra :
        firstWeight * (scale * (vertex 0 : ℝ)) +
            secondWeight * (scale * (vertex 0 : ℝ)) =
          scale * (vertex 0 : ℝ) := by
      calc
        firstWeight * (scale * (vertex 0 : ℝ)) +
            secondWeight * (scale * (vertex 0 : ℝ)) =
            (firstWeight + secondWeight) * (scale * (vertex 0 : ℝ)) := by ring
        _ = scale * (vertex 0 : ℝ) := by rw [weights_sum, one_mul]
    have y_algebra :
        firstWeight * (scale * (vertex 1 : ℝ)) +
            secondWeight * (scale * ((vertex 1 : ℝ) + 1)) =
          scale * (vertex 1 : ℝ) + secondWeight * scale := by
      calc
        firstWeight * (scale * (vertex 1 : ℝ)) +
            secondWeight * (scale * ((vertex 1 : ℝ) + 1)) =
            (firstWeight + secondWeight) * (scale * (vertex 1 : ℝ)) +
              secondWeight * scale := by ring
        _ = scale * (vertex 1 : ℝ) + secondWeight * scale := by
          rw [weights_sum, one_mul]
    have x_value :
        (firstWeight • fineGridPoint scale vertex +
          secondWeight • fineGridPoint scale (fineGridStep vertex .north)) 0 =
            scale * (vertex 0 : ℝ) := by
      simpa [fineGridPoint, fineGridStep, smul_eq_mul] using x_algebra
    have y_value :
        (firstWeight • fineGridPoint scale vertex +
          secondWeight • fineGridPoint scale (fineGridStep vertex .north)) 1 =
            scale * (vertex 1 : ℝ) + secondWeight * scale := by
      simpa [fineGridPoint, fineGridStep, smul_eq_mul] using y_algebra
    rw [x_value, y_value]
    constructor
    · rfl
    · constructor
      · exact le_add_of_nonneg_right (mul_nonneg secondWeight_nonneg scale_pos.le)
      · have secondWeight_le_one : secondWeight ≤ 1 := by linarith
        have scaled_le : secondWeight * scale ≤ scale := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right secondWeight_le_one scale_pos.le
        calc
          scale * (vertex 1 : ℝ) + secondWeight * scale ≤
              scale * (vertex 1 : ℝ) + scale := add_le_add le_rfl scaled_le
          _ = scale * ((vertex 1 : ℝ) + 1) := by ring
  · rintro ⟨x_coordinate, y_lower, y_upper⟩
    let parameter := (point 1 - scale * (vertex 1 : ℝ)) / scale
    have parameter_nonneg : 0 ≤ parameter := by
      exact div_nonneg (sub_nonneg.mpr y_lower) scale_pos.le
    have parameter_le_one : parameter ≤ 1 := by
      rw [div_le_one scale_pos]
      linarith
    refine ⟨1 - parameter, parameter, by linarith, parameter_nonneg, by ring, ?_⟩
    ext coordinate
    fin_cases coordinate
    · simp [fineGridPoint, fineGridStep]
      nlinarith [x_coordinate]
    · simp [fineGridPoint, fineGridStep]
      dsimp [parameter]
      field_simp
      ring

theorem FineGridSelectedBoundaryCycleData.northSegment_subset_polygonBoundary
    {cells : Set SquareGridIndex} (selected : FineGridSelectedBoundaryCycleData cells)
    (cells_finite : cells.Finite)
    (no_four_way : ∀ vertex, ¬FineGridFourWayBoundary cells vertex)
    (scale : ℝ) :
    segment ℝ (fineGridPoint scale (fineGridLowerLeftVertex selected.leftmost.cell))
        (fineGridPoint scale
          (fineGridStep (fineGridLowerLeftVertex selected.leftmost.cell) .north)) ⊆
      (fineGridCyclePolygon selected.cycle scale).boundary ℝ := by
  obtain ⟨edge, edge_eq⟩ :=
    selected.exists_northEdgeIndex cells_finite no_four_way
  have plane_edge_eq := congrArg (Sym2.map (fineGridPoint scale)) edge_eq
  simp only [Sym2.map_mk] at plane_edge_eq
  intro point point_mem
  rw [Polygon.boundary]
  apply Set.mem_iUnion_of_mem edge
  rw [Polygon.edgeSet, affineSegment_eq_segment]
  rcases Sym2.eq_iff.mp plane_edge_eq with ⟨start_eq, finish_eq⟩ | ⟨start_eq, finish_eq⟩
  · simpa only [fineGridCyclePolygon, start_eq, finish_eq] using point_mem
  · rw [segment_symm]
    simpa only [fineGridCyclePolygon, start_eq, finish_eq] using point_mem

theorem FineGridSelectedBoundaryCycleData.northMidpoint_mem_polygonBoundary
    {cells : Set SquareGridIndex} (selected : FineGridSelectedBoundaryCycleData cells)
    (cells_finite : cells.Finite)
    (no_four_way : ∀ vertex, ¬FineGridFourWayBoundary cells vertex)
    (scale : ℝ) :
    selected.northMidpoint scale ∈
      (fineGridCyclePolygon selected.cycle scale).boundary ℝ := by
  have midpoint_mem_north :
      selected.northMidpoint scale ∈
        openSegment ℝ
          (fineGridPoint scale (fineGridLowerLeftVertex selected.leftmost.cell))
          (fineGridPoint scale
            (fineGridStep (fineGridLowerLeftVertex selected.leftmost.cell) .north)) :=
    midpoint_mem_openSegment _ _
  exact selected.northSegment_subset_polygonBoundary cells_finite no_four_way scale
    (openSegment_subset_segment ℝ _ _ midpoint_mem_north)

theorem connectedUnboundedComplement_subset_polygonOutside {vertexCount : ℕ}
    {polygon : Polygon Plane vertexCount} {hull : Set Plane}
    (boundary_subset : polygon.boundary ℝ ⊆ hull)
    (hull_compl_isConnected : IsConnected hullᶜ)
    (hull_compl_not_isBounded : ¬Bornology.IsBounded hullᶜ) :
    hullᶜ ⊆ polygonOutside polygon := by
  have hull_compl_subset_regions : hullᶜ ⊆
      polygonInside polygon ∪ polygonOutside polygon := by
    rw [polygonInside_union_polygonOutside]
    intro point point_mem point_mem_boundary
    exact point_mem (boundary_subset point_mem_boundary)
  have hull_compl_not_subset_inside : ¬hullᶜ ⊆ polygonInside polygon := by
    intro hull_compl_subset
    exact hull_compl_not_isBounded
      ((polygonInside_isBounded polygon).subset hull_compl_subset)
  obtain ⟨outsidePoint, outsidePoint_mem_hull_compl, outsidePoint_not_inside⟩ :=
    Set.not_subset.mp hull_compl_not_subset_inside
  have outsidePoint_mem_outside : outsidePoint ∈ polygonOutside polygon := by
    rcases hull_compl_subset_regions outsidePoint_mem_hull_compl with
      outsidePoint_mem_inside | outsidePoint_mem_outside
    · exact (outsidePoint_not_inside outsidePoint_mem_inside).elim
    · exact outsidePoint_mem_outside
  exact hull_compl_isConnected.isPreconnected.subset_right_of_subset_union
    (polygonInside_isOpen polygon) (polygonOutside_isOpen polygon)
    (polygonInside_disjoint_polygonOutside polygon) hull_compl_subset_regions
    ⟨outsidePoint, outsidePoint_mem_hull_compl, outsidePoint_mem_outside⟩

theorem selectedFineGridCycle_solidHullComplement_subset_polygonOutside
    {compactSet region : Set Plane}
    (neighborhood : RegularSolidGridNeighborhoodData compactSet region)
    (selected : FineGridSelectedBoundaryCycleData
      (regularFineGridCellsMeeting neighborhood.grid.mesh compactSet)) :
    neighborhood.solid.hullᶜ ⊆
      polygonOutside
        (fineGridCyclePolygon selected.cycle (neighborhood.grid.mesh / 4)) := by
  apply connectedUnboundedComplement_subset_polygonOutside
  · exact (regularFineGridCyclePolygon_boundary_subset_cover
      neighborhood.grid.mesh_pos selected.cycle_isCycle).trans
        neighborhood.solid.seed_subset_hull
  · exact neighborhood.hull_compl_isConnected
  · rw [neighborhood.solid.compl_hull]
    exact neighborhood.solid.exterior_not_isBounded

def FineGridSelectedBoundaryCycleData.leftHalfPlane {cells : Set SquareGridIndex}
    (selected : FineGridSelectedBoundaryCycleData cells) (scale : ℝ) : Set Plane :=
  {point | planeX point < scale * (selected.leftmost.cell 0 : ℝ)}

theorem selectedFineGridCycle_leftHalfPlane_subset_solidHullComplement
    {compactSet region : Set Plane}
    (neighborhood : RegularSolidGridNeighborhoodData compactSet region)
    (selected : FineGridSelectedBoundaryCycleData
      (regularFineGridCellsMeeting neighborhood.grid.mesh compactSet)) :
    selected.leftHalfPlane (neighborhood.grid.mesh / 4) ⊆
      neighborhood.solid.hullᶜ := by
  let scale := neighborhood.grid.mesh / 4
  let threshold := scale * (selected.leftmost.cell 0 : ℝ)
  have scale_pos : 0 < scale := by
    dsimp [scale]
    exact div_pos neighborhood.grid.mesh_pos (by norm_num)
  have leftHalfPlane_subset_cover_compl :
      selected.leftHalfPlane scale ⊆
        (regularSquareGridCover neighborhood.grid.mesh compactSet)ᶜ := by
    intro point point_mem_left point_mem_cover
    rw [regularSquareGridCover_eq_fineGridCover neighborhood.grid.mesh_pos,
      regularFineGridCover, Set.mem_iUnion] at point_mem_cover
    obtain ⟨cell, point_mem_cover⟩ := point_mem_cover
    rw [Set.mem_iUnion] at point_mem_cover
    obtain ⟨cell_mem, point_mem_cell⟩ := point_mem_cover
    have cell_lower := (mem_squareGridCell_iff.mp point_mem_cell (0 : Fin 2)).1
    have leftmost_le : selected.leftmost.cell 0 ≤ cell 0 :=
      selected.leftmost.leftmost cell cell_mem
    have scaled_leftmost_le :
        scale * (selected.leftmost.cell 0 : ℝ) ≤ scale * (cell 0 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ scale_pos.le
      exact_mod_cast leftmost_le
    exact (not_lt_of_ge (scaled_leftmost_le.trans cell_lower)) point_mem_left
  have leftHalfPlane_convex : Convex ℝ (selected.leftHalfPlane scale) := by
    rw [convex_iff_segment_subset]
    intro first first_mem second second_mem point point_mem
    obtain ⟨firstWeight, secondWeight, firstWeight_nonneg, secondWeight_nonneg,
      weights_sum, rfl⟩ := point_mem
    change planeX (firstWeight • first + secondWeight • second) < _
    change planeX first < _ at first_mem
    change planeX second < _ at second_mem
    rw [show planeX (firstWeight • first + secondWeight • second) =
        firstWeight * planeX first + secondWeight * planeX second by
      simp [planeX]]
    by_cases firstWeight_zero : firstWeight = 0
    · have secondWeight_eq : secondWeight = 1 := by linarith
      rw [firstWeight_zero, secondWeight_eq, zero_mul, zero_add, one_mul]
      exact second_mem
    · have firstWeight_pos : 0 < firstWeight :=
        lt_of_le_of_ne firstWeight_nonneg (Ne.symm firstWeight_zero)
      calc
        firstWeight * planeX first + secondWeight * planeX second <
            firstWeight * (scale * (selected.leftmost.cell 0 : ℝ)) +
              secondWeight * (scale * (selected.leftmost.cell 0 : ℝ)) :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left first_mem firstWeight_pos)
            (mul_le_mul_of_nonneg_left second_mem.le secondWeight_nonneg)
        _ = scale * (selected.leftmost.cell 0 : ℝ) := by
          rw [← add_mul, weights_sum, one_mul]
  let farDistance := |threshold| + neighborhood.solid.radius + 1
  let farPoint : Plane := 0 - farDistance • horizontalUnit
  have farDistance_pos : 0 < farDistance := by
    dsimp [farDistance]
    linarith [abs_nonneg threshold, neighborhood.solid.radius_pos]
  have farPoint_mem_left : farPoint ∈ selected.leftHalfPlane scale := by
    change planeX farPoint < threshold
    rw [show planeX farPoint = -farDistance by
      simp [farPoint, planeX, horizontalUnit]]
    dsimp [farDistance]
    linarith [neg_abs_le threshold, neighborhood.solid.radius_pos]
  have farPoint_norm : ‖farPoint‖ = farDistance := by
    rw [← dist_zero_right]
    exact dist_sub_smul_horizontalUnit 0 farDistance_pos.le
  have farPoint_mem_exterior : farPoint ∈ neighborhood.solid.exterior := by
    apply neighborhood.solid.radial_subset
    rw [radialExterior, Set.mem_setOf_eq, farPoint_norm]
    dsimp [farDistance]
    linarith [abs_nonneg threshold]
  have leftHalfPlane_isConnected : IsConnected (selected.leftHalfPlane scale) :=
    leftHalfPlane_convex.isConnected ⟨farPoint, farPoint_mem_left⟩
  have exterior_eq_component :
      neighborhood.solid.exterior = connectedComponentIn
        (regularSquareGridCover neighborhood.grid.mesh compactSet)ᶜ farPoint :=
    connectedComponentIn_eq farPoint_mem_exterior
  rw [neighborhood.solid.compl_hull, exterior_eq_component]
  exact leftHalfPlane_isConnected.isPreconnected.subset_connectedComponentIn
    farPoint_mem_left leftHalfPlane_subset_cover_compl

theorem selectedFineGridCycle_coverInterior_inter_polygonInside_nonempty
    {compactSet region : Set Plane}
    (compactSet_isBounded : Bornology.IsBounded compactSet)
    (neighborhood : RegularSolidGridNeighborhoodData compactSet region)
    (selected : FineGridSelectedBoundaryCycleData
      (regularFineGridCellsMeeting neighborhood.grid.mesh compactSet)) :
    (interior (regularSquareGridCover neighborhood.grid.mesh compactSet) ∩
      polygonInside
        (fineGridCyclePolygon selected.cycle (neighborhood.grid.mesh / 4))).Nonempty := by
  let scale := neighborhood.grid.mesh / 4
  let polygon := fineGridCyclePolygon selected.cycle scale
  let midpoint := selected.northMidpoint scale
  have scale_pos : 0 < scale :=
    div_pos neighborhood.grid.mesh_pos (by norm_num)
  have cells_finite :
      (regularFineGridCellsMeeting neighborhood.grid.mesh compactSet).Finite :=
    regularFineGridCellsMeeting_finite neighborhood.grid.mesh_pos compactSet_isBounded
  have polygon_simple : SimplePolygonData polygon :=
    fineGridCyclePolygon_simple selected.cycle_isCycle scale_pos.ne'
  have midpoint_mem_boundary : midpoint ∈ polygon.boundary ℝ :=
    selected.northMidpoint_mem_polygonBoundary cells_finite
      regularFineGridCellsMeeting_not_fourWayBoundary scale
  have midpoint_mem_frontier : midpoint ∈ frontier (polygonInside polygon) := by
    rw [polygon_simple.frontier_polygonInside_eq_boundary]
    exact midpoint_mem_boundary
  have midpoint_mem_closure : midpoint ∈ closure (polygonInside polygon) :=
    frontier_subset_closure midpoint_mem_frontier
  rw [mem_closure_iff] at midpoint_mem_closure
  obtain ⟨insidePoint, insidePoint_mem_ball, insidePoint_mem_inside⟩ :=
    midpoint_mem_closure (Metric.ball midpoint (scale / 4)) Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity))
  have coordinate_close (coordinate : Fin 2) :
      |insidePoint coordinate - midpoint coordinate| < scale / 4 := by
    have coordinate_dist :=
      (PiLp.dist_apply_le insidePoint midpoint coordinate).trans_lt
        (Metric.mem_ball.mp insidePoint_mem_ball)
    simpa only [Real.dist_eq, Real.norm_eq_abs] using coordinate_dist
  have hull_compl_subset_outside :=
    selectedFineGridCycle_solidHullComplement_subset_polygonOutside neighborhood selected
  have leftHalfPlane_subset_hull_compl :=
    selectedFineGridCycle_leftHalfPlane_subset_solidHullComplement neighborhood selected
  have x_not_left :
      ¬insidePoint 0 < scale * (selected.leftmost.cell 0 : ℝ) := by
    intro point_left
    have point_mem_hull_compl : insidePoint ∈ neighborhood.solid.hullᶜ :=
      leftHalfPlane_subset_hull_compl point_left
    have point_mem_outside := hull_compl_subset_outside point_mem_hull_compl
    exact Set.disjoint_left.mp (polygonInside_disjoint_polygonOutside polygon)
      insidePoint_mem_inside point_mem_outside
  have x_lower : scale * (selected.leftmost.cell 0 : ℝ) ≤ insidePoint 0 :=
    le_of_not_gt x_not_left
  have y_close := coordinate_close (1 : Fin 2)
  rw [show midpoint 1 = scale * ((selected.leftmost.cell 1 : ℝ) + 1 / 2) by
    exact selected.northMidpoint_coordinate scale 1] at y_close
  have y_lower : scale * (selected.leftmost.cell 1 : ℝ) < insidePoint 1 := by
    rw [abs_lt] at y_close
    linarith
  have y_upper :
      insidePoint 1 < scale * ((selected.leftmost.cell 1 : ℝ) + 1) := by
    rw [abs_lt] at y_close
    linarith
  have x_ne_boundary : insidePoint 0 ≠ scale * (selected.leftmost.cell 0 : ℝ) := by
    intro x_eq
    have point_mem_northSegment :
        insidePoint ∈ segment ℝ
          (fineGridPoint scale (fineGridLowerLeftVertex selected.leftmost.cell))
          (fineGridPoint scale
            (fineGridStep (fineGridLowerLeftVertex selected.leftmost.cell) .north)) := by
      rw [mem_fineGridNorthSegment_iff scale_pos]
      simpa only [fineGridLowerLeftVertex, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using ⟨x_eq, y_lower.le, y_upper.le⟩
    have point_mem_boundary : insidePoint ∈ polygon.boundary ℝ :=
      selected.northSegment_subset_polygonBoundary cells_finite
        regularFineGridCellsMeeting_not_fourWayBoundary scale point_mem_northSegment
    exact insidePoint_mem_inside.1 point_mem_boundary
  have x_lower_strict :
      scale * (selected.leftmost.cell 0 : ℝ) < insidePoint 0 :=
    lt_of_le_of_ne x_lower (Ne.symm x_ne_boundary)
  have x_close := coordinate_close (0 : Fin 2)
  rw [show midpoint 0 = scale * (selected.leftmost.cell 0 : ℝ) by
    exact selected.northMidpoint_coordinate scale 0] at x_close
  have x_upper :
      insidePoint 0 < scale * ((selected.leftmost.cell 0 : ℝ) + 1) := by
    rw [abs_lt] at x_close
    nlinarith
  have point_mem_cellInterior :
      insidePoint ∈ interior (squareGridCell scale selected.leftmost.cell) := by
    rw [mem_interior_squareGridCell_iff]
    intro coordinate
    fin_cases coordinate
    · exact ⟨x_lower_strict, x_upper⟩
    · exact ⟨y_lower, y_upper⟩
  have fineCell_subset_cover :
      squareGridCell scale selected.leftmost.cell ⊆
        regularSquareGridCover neighborhood.grid.mesh compactSet := by
    rw [regularSquareGridCover_eq_fineGridCover neighborhood.grid.mesh_pos,
      regularFineGridCover]
    exact Set.subset_iUnion_of_subset selected.leftmost.cell
      (Set.subset_iUnion_of_subset selected.leftmost.cell_mem fun _ point_mem => point_mem)
  exact ⟨insidePoint, interior_mono fineCell_subset_cover point_mem_cellInterior,
    insidePoint_mem_inside⟩

theorem selectedFineGridCycle_coverInterior_subset_polygonInside
    {compactSet region : Set Plane}
    (compactSet_isBounded : Bornology.IsBounded compactSet)
    (neighborhood : RegularSolidGridNeighborhoodData compactSet region)
    (selected : FineGridSelectedBoundaryCycleData
      (regularFineGridCellsMeeting neighborhood.grid.mesh compactSet)) :
    interior (regularSquareGridCover neighborhood.grid.mesh compactSet) ⊆
      polygonInside
        (fineGridCyclePolygon selected.cycle (neighborhood.grid.mesh / 4)) := by
  let polygon := fineGridCyclePolygon selected.cycle (neighborhood.grid.mesh / 4)
  have coverInterior_subset_regions :
      interior (regularSquareGridCover neighborhood.grid.mesh compactSet) ⊆
        polygonInside polygon ∪ polygonOutside polygon := by
    rw [polygonInside_union_polygonOutside]
    intro point point_mem_interior point_mem_boundary
    exact Set.disjoint_left.mp
      (regularFineGridCyclePolygon_boundary_disjoint_coverInterior
        neighborhood.grid.mesh_pos selected.cycle_isCycle)
      point_mem_boundary point_mem_interior
  exact neighborhood.cover_interior_isConnected.isPreconnected.subset_left_of_subset_union
    (polygonInside_isOpen polygon) (polygonOutside_isOpen polygon)
    (polygonInside_disjoint_polygonOutside polygon) coverInterior_subset_regions
    (selectedFineGridCycle_coverInterior_inter_polygonInside_nonempty
      compactSet_isBounded neighborhood selected)

theorem selectedFineGridCycle_compactSet_subset_polygonInside
    {compactSet region : Set Plane}
    (compactSet_isBounded : Bornology.IsBounded compactSet)
    (neighborhood : RegularSolidGridNeighborhoodData compactSet region)
    (selected : FineGridSelectedBoundaryCycleData
      (regularFineGridCellsMeeting neighborhood.grid.mesh compactSet)) :
    compactSet ⊆
      polygonInside
        (fineGridCyclePolygon selected.cycle (neighborhood.grid.mesh / 4)) :=
  neighborhood.grid.compactSet_subset_interior.trans
    (selectedFineGridCycle_coverInterior_subset_polygonInside
      compactSet_isBounded neighborhood selected)

theorem selectedFineGridCycle_polygonInside_subset_solidHull
    {compactSet region : Set Plane}
    (neighborhood : RegularSolidGridNeighborhoodData compactSet region)
    (selected : FineGridSelectedBoundaryCycleData
      (regularFineGridCellsMeeting neighborhood.grid.mesh compactSet)) :
    polygonInside
        (fineGridCyclePolygon selected.cycle (neighborhood.grid.mesh / 4)) ⊆
      neighborhood.solid.hull := by
  let polygon := fineGridCyclePolygon selected.cycle (neighborhood.grid.mesh / 4)
  have hull_compl_subset_outside :=
    selectedFineGridCycle_solidHullComplement_subset_polygonOutside neighborhood selected
  intro point point_mem_inside
  by_contra point_not_mem_hull
  have point_mem_outside := hull_compl_subset_outside point_not_mem_hull
  exact Set.disjoint_left.mp (polygonInside_disjoint_polygonOutside polygon)
    point_mem_inside point_mem_outside

theorem selectedFineGridCycle_polygonInside_subset_region
    {compactSet region : Set Plane}
    (neighborhood : RegularSolidGridNeighborhoodData compactSet region)
    (selected : FineGridSelectedBoundaryCycleData
      (regularFineGridCellsMeeting neighborhood.grid.mesh compactSet)) :
    polygonInside
        (fineGridCyclePolygon selected.cycle (neighborhood.grid.mesh / 4)) ⊆ region :=
  (selectedFineGridCycle_polygonInside_subset_solidHull neighborhood selected).trans
    neighborhood.hull_subset_region

theorem compactConnectedPolygonEnclosure_of_compl_isConnected_not_isBounded
    {region : Set Plane} (region_isOpen : IsOpen region)
    (region_compl_isConnected : IsConnected regionᶜ)
    (region_compl_not_isBounded : ¬Bornology.IsBounded regionᶜ) :
    CompactConnectedPolygonEnclosure region := by
  intro compactSet compactSet_isCompact compactSet_isConnected compactSet_subset
  obtain ⟨neighborhood⟩ :=
    exists_regularSolidGridNeighborhoodData compactSet_isCompact compactSet_isConnected
      region_isOpen compactSet_subset region_compl_isConnected region_compl_not_isBounded
  obtain ⟨selected⟩ :=
    exists_regularFineGridSelectedBoundaryCycleData neighborhood.grid.mesh_pos
      compactSet_isCompact.isBounded compactSet_isConnected.nonempty
  exact ⟨selected.cycle.length,
    fineGridCyclePolygon selected.cycle (neighborhood.grid.mesh / 4),
    fineGridCyclePolygon_simple selected.cycle_isCycle
      (div_ne_zero neighborhood.grid.mesh_pos.ne' (by norm_num)),
    selectedFineGridCycle_compactSet_subset_polygonInside
      compactSet_isCompact.isBounded neighborhood selected,
    selectedFineGridCycle_polygonInside_subset_region neighborhood selected⟩

end

end Submission
