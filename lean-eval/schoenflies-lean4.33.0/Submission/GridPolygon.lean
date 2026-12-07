import Submission.GridBoundary

namespace Submission

noncomputable section

def fineGridPoint (scale : ℝ) (vertex : SquareGridIndex) : Plane :=
  WithLp.toLp 2 fun coordinate => scale * (vertex coordinate : ℝ)

theorem fineGridPoint_injective {scale : ℝ} (scale_ne : scale ≠ 0) :
    Function.Injective (fineGridPoint scale) := by
  intro first second point_eq
  funext coordinate
  have coordinate_eq := congrArg (fun point : Plane => point coordinate) point_eq
  simp only [fineGridPoint, PiLp.toLp_apply] at coordinate_eq
  have cast_eq : (first coordinate : ℝ) = (second coordinate : ℝ) := by
    exact mul_left_cancel₀ scale_ne coordinate_eq
  exact_mod_cast cast_eq

def fineGridCyclePolygon {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    (cycle : (fineGridBoundaryGraph cells).Walk vertex vertex) (scale : ℝ) :
    Polygon Plane cycle.length where
  vertices index := fineGridPoint scale (cycle.getVert index).val

theorem fineGridCyclePolygon_three_le {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) : 3 ≤ cycle.length :=
  cycle_isCycle.three_le_length

theorem fineGridCyclePolygon_vertices_injective {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_ne : scale ≠ 0) :
    Function.Injective (fineGridCyclePolygon cycle scale) := by
  intro first second vertices_eq
  have lattice_eq : (cycle.getVert first).val = (cycle.getVert second).val :=
    fineGridPoint_injective scale_ne vertices_eq
  have graph_vertex_eq : cycle.getVert first = cycle.getVert second :=
    Subtype.ext lattice_eq
  apply Fin.ext
  exact cycle_isCycle.getVert_injOn'
    (by simp only [Set.mem_setOf_eq]; omega)
    (by simp only [Set.mem_setOf_eq]; omega) graph_vertex_eq

theorem coe_finRotate_eq_zero_or_succ {vertexCount : ℕ} (vertexCount_pos : 0 < vertexCount)
    (index : Fin vertexCount) :
    ((finRotate vertexCount index).val = 0 ∧ index.val + 1 = vertexCount) ∨
      (finRotate vertexCount index).val = index.val + 1 := by
  obtain ⟨count, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt vertexCount_pos)
  by_cases index_last : index = Fin.last count
  · left
    subst index
    simp
  · right
    exact coe_finRotate_of_ne_last index_last

theorem fineGridCycle_getVert_finRotate_adj {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) (index : Fin cycle.length) :
    (fineGridBoundaryGraph cells).Adj (cycle.getVert index)
      (cycle.getVert (finRotate cycle.length index)) := by
  have index_lt : index.val < cycle.length := index.isLt
  have adjacent_succ := cycle.adj_getVert_succ index_lt
  rcases coe_finRotate_eq_zero_or_succ
      (cycle_isCycle.three_le_length.trans' (by omega)) index with
    ⟨rotate_zero, index_succ⟩ | rotate_succ
  · rw [rotate_zero]
    rw [index_succ, cycle.getVert_length] at adjacent_succ
    simpa only [cycle.getVert_zero] using adjacent_succ
  · rw [rotate_succ]
    exact adjacent_succ

theorem fineGridCycle_getVert_succ_eq_finRotate {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) (index : Fin cycle.length) :
    cycle.getVert (index.val + 1) =
      cycle.getVert (finRotate cycle.length index) := by
  rcases coe_finRotate_eq_zero_or_succ
      (cycle_isCycle.three_le_length.trans' (by omega)) index with
    ⟨rotate_zero, index_succ⟩ | rotate_succ
  · rw [rotate_zero, index_succ, cycle.getVert_length, cycle.getVert_zero]
  · rw [rotate_succ]

theorem exists_fineGridCyclePolygon_edge_direction {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) (index : Fin cycle.length) :
    ∃ direction,
      (cycle.getVert (finRotate cycle.length index)).val =
        fineGridStep (cycle.getVert index).val direction := by
  obtain ⟨direction, neighbor_eq⟩ := fineGridBoundaryGraph_adj_iff.mp
    (fineGridCycle_getVert_finRotate_adj cycle_isCycle index)
  exact ⟨direction, congrArg Subtype.val neighbor_eq⟩

theorem fineGridCyclePolygon_edges_nondegenerate {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_ne : scale ≠ 0) :
    (fineGridCyclePolygon cycle scale).HasNondegenerateEdges := by
  intro index vertices_eq
  have lattice_eq : (cycle.getVert index).val =
      (cycle.getVert (finRotate cycle.length index)).val :=
    fineGridPoint_injective scale_ne vertices_eq
  have graph_vertex_eq : cycle.getVert index =
      cycle.getVert (finRotate cycle.length index) := Subtype.ext lattice_eq
  exact (fineGridCycle_getVert_finRotate_adj cycle_isCycle index).ne graph_vertex_eq

structure FineGridCyclePolygonData {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    (cycle : (fineGridBoundaryGraph cells).Walk vertex vertex) (scale : ℝ) : Prop where
  three_le : 3 ≤ cycle.length
  vertices_injective : Function.Injective (fineGridCyclePolygon cycle scale)
  edges_nondegenerate : (fineGridCyclePolygon cycle scale).HasNondegenerateEdges
  edge_direction : ∀ index, ∃ direction,
    (cycle.getVert (finRotate cycle.length index)).val =
      fineGridStep (cycle.getVert index).val direction

theorem fineGridCyclePolygonData {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_ne : scale ≠ 0) :
    FineGridCyclePolygonData cycle scale :=
  {
    three_le := fineGridCyclePolygon_three_le cycle_isCycle
    vertices_injective := fineGridCyclePolygon_vertices_injective cycle_isCycle scale_ne
    edges_nondegenerate := fineGridCyclePolygon_edges_nondegenerate cycle_isCycle scale_ne
    edge_direction := exists_fineGridCyclePolygon_edge_direction cycle_isCycle
  }

inductive FineGridAxis where
  | horizontal
  | vertical
deriving DecidableEq

instance : Fintype FineGridAxis where
  elems := {.horizontal, .vertical}
  complete axis := by cases axis <;> simp

def fineGridPositiveStep (vertex : SquareGridIndex) : FineGridAxis → SquareGridIndex
  | .horizontal => ![vertex 0 + 1, vertex 1]
  | .vertical => ![vertex 0, vertex 1 + 1]

def fineGridPositiveLinePoint (scale : ℝ) (vertex : SquareGridIndex)
    (axis : FineGridAxis) (parameter : ℝ) : Plane :=
  (1 - parameter) • fineGridPoint scale vertex +
    parameter • fineGridPoint scale (fineGridPositiveStep vertex axis)

theorem fineGridPositiveLinePoint_coordinate (scale : ℝ) (vertex : SquareGridIndex)
    (axis : FineGridAxis) (parameter : ℝ) (coordinate : Fin 2) :
    fineGridPositiveLinePoint scale vertex axis parameter coordinate =
      scale * ((vertex coordinate : ℝ) +
        if (axis = .horizontal ∧ coordinate = 0) ∨
            (axis = .vertical ∧ coordinate = 1) then parameter else 0) := by
  fin_cases axis <;> fin_cases coordinate <;>
    simp [fineGridPositiveLinePoint, fineGridPoint, fineGridPositiveStep] <;> ring

theorem fineGridPoint_not_mem_positiveOpenSegment {scale : ℝ} (scale_ne : scale ≠ 0)
    (edgeVertex latticeVertex : SquareGridIndex) (axis : FineGridAxis) :
    fineGridPoint scale latticeVertex ∉
      openSegment ℝ (fineGridPoint scale edgeVertex)
        (fineGridPoint scale (fineGridPositiveStep edgeVertex axis)) := by
  rw [openSegment_eq_image]
  rintro ⟨parameter, parameter_mem, point_eq⟩
  have parameter_pos : 0 < parameter := parameter_mem.1
  have parameter_lt : parameter < 1 := parameter_mem.2
  have coordinate_eq (coordinate : Fin 2) :=
    congrArg (fun point : Plane => point coordinate) point_eq
  fin_cases axis
  · have varying_eq := coordinate_eq 0
    change fineGridPositiveLinePoint scale edgeVertex .horizontal parameter 0 =
      fineGridPoint scale latticeVertex 0 at varying_eq
    rw [fineGridPositiveLinePoint_coordinate] at varying_eq
    simp [fineGridPoint] at varying_eq
    have lattice_eq : (latticeVertex 0 : ℝ) = edgeVertex 0 + parameter := by
      exact (varying_eq.resolve_right scale_ne).symm
    have difference_eq : ((latticeVertex 0 - edgeVertex 0 : ℤ) : ℝ) = parameter := by
      push_cast
      linarith
    have difference_pos : 0 < latticeVertex 0 - edgeVertex 0 := by
      exact_mod_cast (difference_eq.trans_gt parameter_pos)
    have difference_lt : latticeVertex 0 - edgeVertex 0 < 1 := by
      exact_mod_cast (difference_eq.trans_lt parameter_lt)
    omega
  · have varying_eq := coordinate_eq 1
    change fineGridPositiveLinePoint scale edgeVertex .vertical parameter 1 =
      fineGridPoint scale latticeVertex 1 at varying_eq
    rw [fineGridPositiveLinePoint_coordinate] at varying_eq
    simp [fineGridPoint] at varying_eq
    have lattice_eq : (latticeVertex 1 : ℝ) = edgeVertex 1 + parameter := by
      exact (varying_eq.resolve_right scale_ne).symm
    have difference_eq : ((latticeVertex 1 - edgeVertex 1 : ℤ) : ℝ) = parameter := by
      push_cast
      linarith
    have difference_pos : 0 < latticeVertex 1 - edgeVertex 1 := by
      exact_mod_cast (difference_eq.trans_gt parameter_pos)
    have difference_lt : latticeVertex 1 - edgeVertex 1 < 1 := by
      exact_mod_cast (difference_eq.trans_lt parameter_lt)
    omega

theorem fineGridPositiveOpenSegment_inter_nonempty {scale : ℝ} (scale_ne : scale ≠ 0)
    (firstVertex secondVertex : SquareGridIndex) (firstAxis secondAxis : FineGridAxis)
    (segment_inter :
      (openSegment ℝ (fineGridPoint scale firstVertex)
        (fineGridPoint scale (fineGridPositiveStep firstVertex firstAxis)) ∩
       openSegment ℝ (fineGridPoint scale secondVertex)
        (fineGridPoint scale (fineGridPositiveStep secondVertex secondAxis))).Nonempty) :
    firstAxis = secondAxis ∧ firstVertex = secondVertex := by
  obtain ⟨point, point_mem_first, point_mem_second⟩ := segment_inter
  rw [openSegment_eq_image] at point_mem_first point_mem_second
  obtain ⟨firstParameter, firstParameter_mem, firstPoint_eq⟩ := point_mem_first
  obtain ⟨secondParameter, secondParameter_mem, secondPoint_eq⟩ := point_mem_second
  have points_eq :
      fineGridPositiveLinePoint scale firstVertex firstAxis firstParameter =
        fineGridPositiveLinePoint scale secondVertex secondAxis secondParameter := by
    exact firstPoint_eq.trans secondPoint_eq.symm
  have coordinate_eq (coordinate : Fin 2) :=
    congrArg (fun point : Plane => point coordinate) points_eq
  have first_pos : 0 < firstParameter := firstParameter_mem.1
  have first_lt : firstParameter < 1 := firstParameter_mem.2
  have second_pos : 0 < secondParameter := secondParameter_mem.1
  have second_lt : secondParameter < 1 := secondParameter_mem.2
  fin_cases firstAxis <;> fin_cases secondAxis
  · refine ⟨rfl, ?_⟩
    have x_eq := coordinate_eq 0
    have y_eq := coordinate_eq 1
    simp only [fineGridPositiveLinePoint_coordinate] at x_eq y_eq
    have x_scaled :
        scale * ((firstVertex 0 : ℝ) + firstParameter) =
          scale * ((secondVertex 0 : ℝ) + secondParameter) := by
      simpa using x_eq
    have y_scaled : scale * (firstVertex 1 : ℝ) = scale * (secondVertex 1 : ℝ) := by
      simpa using y_eq
    have x_real :
        (firstVertex 0 : ℝ) + firstParameter =
          (secondVertex 0 : ℝ) + secondParameter :=
      mul_left_cancel₀ scale_ne x_scaled
    have y_real : (firstVertex 1 : ℝ) = secondVertex 1 :=
      mul_left_cancel₀ scale_ne y_scaled
    have x_diff_lower : -1 < secondVertex 0 - firstVertex 0 := by
      exact_mod_cast (show (-1 : ℝ) < (secondVertex 0 - firstVertex 0 : ℤ) by
        push_cast
        nlinarith)
    have x_diff_upper : secondVertex 0 - firstVertex 0 < 1 := by
      exact_mod_cast (show ((secondVertex 0 - firstVertex 0 : ℤ) : ℝ) < 1 by
        push_cast
        nlinarith)
    have x_int : firstVertex 0 = secondVertex 0 := by omega
    have y_int : firstVertex 1 = secondVertex 1 := by exact_mod_cast y_real
    funext coordinate
    fin_cases coordinate <;> assumption
  · exfalso
    have x_eq := coordinate_eq 0
    simp only [fineGridPositiveLinePoint_coordinate] at x_eq
    have x_scaled :
        scale * ((firstVertex 0 : ℝ) + firstParameter) =
          scale * (secondVertex 0 : ℝ) := by
      simpa using x_eq
    have x_real :
        (firstVertex 0 : ℝ) + firstParameter = secondVertex 0 :=
      mul_left_cancel₀ scale_ne x_scaled
    have difference_eq : ((secondVertex 0 - firstVertex 0 : ℤ) : ℝ) =
        firstParameter := by
      push_cast
      linarith
    have difference_pos : 0 < secondVertex 0 - firstVertex 0 := by
      exact_mod_cast (difference_eq.trans_gt first_pos)
    have difference_lt : secondVertex 0 - firstVertex 0 < 1 := by
      exact_mod_cast (difference_eq.trans_lt first_lt)
    omega
  · exfalso
    have x_eq := coordinate_eq 0
    simp only [fineGridPositiveLinePoint_coordinate] at x_eq
    have x_scaled : scale * (firstVertex 0 : ℝ) =
        scale * ((secondVertex 0 : ℝ) + secondParameter) := by
      simpa using x_eq
    have x_real : (firstVertex 0 : ℝ) =
        (secondVertex 0 : ℝ) + secondParameter :=
      mul_left_cancel₀ scale_ne x_scaled
    have difference_eq : ((firstVertex 0 - secondVertex 0 : ℤ) : ℝ) =
        secondParameter := by
      push_cast
      linarith
    have difference_pos : 0 < firstVertex 0 - secondVertex 0 := by
      exact_mod_cast (difference_eq.trans_gt second_pos)
    have difference_lt : firstVertex 0 - secondVertex 0 < 1 := by
      exact_mod_cast (difference_eq.trans_lt second_lt)
    omega
  · refine ⟨rfl, ?_⟩
    have x_eq := coordinate_eq 0
    have y_eq := coordinate_eq 1
    simp only [fineGridPositiveLinePoint_coordinate] at x_eq y_eq
    have x_scaled : scale * (firstVertex 0 : ℝ) = scale * (secondVertex 0 : ℝ) := by
      simpa using x_eq
    have y_scaled :
        scale * ((firstVertex 1 : ℝ) + firstParameter) =
          scale * ((secondVertex 1 : ℝ) + secondParameter) := by
      simpa using y_eq
    have x_real : (firstVertex 0 : ℝ) = secondVertex 0 :=
      mul_left_cancel₀ scale_ne x_scaled
    have y_real :
        (firstVertex 1 : ℝ) + firstParameter =
          (secondVertex 1 : ℝ) + secondParameter :=
      mul_left_cancel₀ scale_ne y_scaled
    have y_diff_lower : -1 < secondVertex 1 - firstVertex 1 := by
      exact_mod_cast (show (-1 : ℝ) < (secondVertex 1 - firstVertex 1 : ℤ) by
        push_cast
        nlinarith)
    have y_diff_upper : secondVertex 1 - firstVertex 1 < 1 := by
      exact_mod_cast (show ((secondVertex 1 - firstVertex 1 : ℤ) : ℝ) < 1 by
        push_cast
        nlinarith)
    have x_int : firstVertex 0 = secondVertex 0 := by exact_mod_cast x_real
    have y_int : firstVertex 1 = secondVertex 1 := by omega
    funext coordinate
    fin_cases coordinate <;> assumption

def fineGridDirectionAxis : FineGridDirection → FineGridAxis
  | .east | .west => .horizontal
  | .north | .south => .vertical

def fineGridDirectionStart (vertex : SquareGridIndex) : FineGridDirection → SquareGridIndex
  | .east | .north => vertex
  | .west => fineGridStep vertex .west
  | .south => fineGridStep vertex .south

theorem fineGridDirection_openSegment_eq (scale : ℝ) (vertex : SquareGridIndex)
    (direction : FineGridDirection) :
    openSegment ℝ (fineGridPoint scale vertex)
        (fineGridPoint scale (fineGridStep vertex direction)) =
      openSegment ℝ (fineGridPoint scale (fineGridDirectionStart vertex direction))
        (fineGridPoint scale
          (fineGridPositiveStep (fineGridDirectionStart vertex direction)
            (fineGridDirectionAxis direction))) := by
  fin_cases direction
  · rfl
  · rfl
  · rw [openSegment_symm]
    congr 1
    · apply congrArg (fineGridPoint scale)
      funext coordinate
      fin_cases coordinate <;>
        simp [fineGridDirectionStart, fineGridDirectionAxis, fineGridPositiveStep, fineGridStep]
  · rw [openSegment_symm]
    congr 1
    · apply congrArg (fineGridPoint scale)
      funext coordinate
      fin_cases coordinate <;>
        simp [fineGridDirectionStart, fineGridDirectionAxis, fineGridPositiveStep, fineGridStep]

theorem fineGridDirection_sym2_eq_positive (vertex : SquareGridIndex)
    (direction : FineGridDirection) :
    s(vertex, fineGridStep vertex direction) =
      s(fineGridDirectionStart vertex direction,
        fineGridPositiveStep (fineGridDirectionStart vertex direction)
          (fineGridDirectionAxis direction)) := by
  fin_cases direction
  · rfl
  · rfl
  · rw [Sym2.eq_swap]
    congr 1
    · funext coordinate
      fin_cases coordinate <;>
        simp [fineGridDirectionStart, fineGridDirectionAxis, fineGridPositiveStep, fineGridStep]
  · rw [Sym2.eq_swap]
    congr 1
    · funext coordinate
      fin_cases coordinate <;>
        simp [fineGridDirectionStart, fineGridDirectionAxis, fineGridPositiveStep, fineGridStep]

noncomputable def fineGridCycleEdgeDirection {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    (cycle : (fineGridBoundaryGraph cells).Walk vertex vertex)
    (cycle_isCycle : cycle.IsCycle) (index : Fin cycle.length) : FineGridDirection :=
  Classical.choose (exists_fineGridCyclePolygon_edge_direction cycle_isCycle index)

theorem fineGridCycleEdgeDirection_spec {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    (cycle : (fineGridBoundaryGraph cells).Walk vertex vertex)
    (cycle_isCycle : cycle.IsCycle) (index : Fin cycle.length) :
    (cycle.getVert (finRotate cycle.length index)).val =
      fineGridStep (cycle.getVert index).val
        (fineGridCycleEdgeDirection cycle cycle_isCycle index) :=
  Classical.choose_spec (exists_fineGridCyclePolygon_edge_direction cycle_isCycle index)

def fineGridCycleEdgeAxis {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    (cycle : (fineGridBoundaryGraph cells).Walk vertex vertex)
    (cycle_isCycle : cycle.IsCycle) (index : Fin cycle.length) : FineGridAxis :=
  fineGridDirectionAxis (fineGridCycleEdgeDirection cycle cycle_isCycle index)

def fineGridCycleEdgeStart {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    (cycle : (fineGridBoundaryGraph cells).Walk vertex vertex)
    (cycle_isCycle : cycle.IsCycle) (index : Fin cycle.length) : SquareGridIndex :=
  fineGridDirectionStart (cycle.getVert index).val
    (fineGridCycleEdgeDirection cycle cycle_isCycle index)

theorem fineGridCyclePolygon_openSegment_eq_positive {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    (cycle : (fineGridBoundaryGraph cells).Walk vertex vertex)
    (cycle_isCycle : cycle.IsCycle) (scale : ℝ) (index : Fin cycle.length) :
    openSegment ℝ ((fineGridCyclePolygon cycle scale) index)
        ((fineGridCyclePolygon cycle scale) (finRotate cycle.length index)) =
      openSegment ℝ (fineGridPoint scale
          (fineGridCycleEdgeStart cycle cycle_isCycle index))
        (fineGridPoint scale
          (fineGridPositiveStep (fineGridCycleEdgeStart cycle cycle_isCycle index)
            (fineGridCycleEdgeAxis cycle cycle_isCycle index))) := by
  change openSegment ℝ (fineGridPoint scale (cycle.getVert index).val)
      (fineGridPoint scale (cycle.getVert (finRotate cycle.length index)).val) = _
  rw [fineGridCycleEdgeStart, fineGridCycleEdgeAxis,
    fineGridCycleEdgeDirection_spec cycle cycle_isCycle index]
  exact fineGridDirection_openSegment_eq scale (cycle.getVert index).val
    (fineGridCycleEdgeDirection cycle cycle_isCycle index)

theorem fineGridCycleEdge_sym2_eq_positive {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    (cycle : (fineGridBoundaryGraph cells).Walk vertex vertex)
    (cycle_isCycle : cycle.IsCycle) (index : Fin cycle.length) :
    s((cycle.getVert index).val,
        (cycle.getVert (finRotate cycle.length index)).val) =
      s(fineGridCycleEdgeStart cycle cycle_isCycle index,
        fineGridPositiveStep (fineGridCycleEdgeStart cycle cycle_isCycle index)
          (fineGridCycleEdgeAxis cycle cycle_isCycle index)) := by
  rw [fineGridCycleEdgeStart, fineGridCycleEdgeAxis,
    fineGridCycleEdgeDirection_spec cycle cycle_isCycle index]
  exact fineGridDirection_sym2_eq_positive (cycle.getVert index).val
    (fineGridCycleEdgeDirection cycle cycle_isCycle index)

theorem fineGridCycle_getVert_fin_injective {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) :
    Function.Injective (fun index : Fin cycle.length => cycle.getVert index) := by
  intro first second vertices_eq
  apply Fin.ext
  exact cycle_isCycle.getVert_injOn'
    (by simp only [Set.mem_setOf_eq]; omega)
    (by simp only [Set.mem_setOf_eq]; omega) vertices_eq

theorem finRotate_finRotate_ne {vertexCount : ℕ} (three_le : 3 ≤ vertexCount)
    (index : Fin vertexCount) :
    finRotate vertexCount (finRotate vertexCount index) ≠ index := by
  intro rotate_twice
  have rotate_twice_val := congrArg Fin.val rotate_twice
  rcases coe_finRotate_eq_zero_or_succ (by omega) index with
    ⟨first_zero, first_last⟩ | first_succ <;>
    rcases coe_finRotate_eq_zero_or_succ (by omega) (finRotate vertexCount index) with
      ⟨second_zero, second_last⟩ | second_succ <;> omega

theorem fineGridCycleEdge_sym2_injective {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) :
    Function.Injective (fun index : Fin cycle.length =>
      s(cycle.getVert index, cycle.getVert (finRotate cycle.length index))) := by
  intro first second edges_eq
  rcases Sym2.eq_iff.mp edges_eq with ⟨first_eq, next_eq⟩ | ⟨first_eq, next_eq⟩
  · exact fineGridCycle_getVert_fin_injective cycle_isCycle first_eq
  · have first_index_eq : first = finRotate cycle.length second :=
      fineGridCycle_getVert_fin_injective cycle_isCycle first_eq
    have next_index_eq : finRotate cycle.length first = second :=
      fineGridCycle_getVert_fin_injective cycle_isCycle next_eq
    exfalso
    apply finRotate_finRotate_ne cycle_isCycle.three_le_length second
    calc
      finRotate cycle.length (finRotate cycle.length second) =
          finRotate cycle.length first := by rw [first_index_eq]
      _ = second := next_index_eq

theorem fineGridCyclePolygon_openSegments_disjoint {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_ne : scale ≠ 0)
    {first second : Fin cycle.length} (indices_ne : first ≠ second) :
    Disjoint
      (openSegment ℝ ((fineGridCyclePolygon cycle scale) first)
        ((fineGridCyclePolygon cycle scale) (finRotate cycle.length first)))
      (openSegment ℝ ((fineGridCyclePolygon cycle scale) second)
        ((fineGridCyclePolygon cycle scale) (finRotate cycle.length second))) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  apply Set.not_nonempty_iff_eq_empty.mp
  intro segment_inter
  rw [fineGridCyclePolygon_openSegment_eq_positive cycle cycle_isCycle scale first,
    fineGridCyclePolygon_openSegment_eq_positive cycle cycle_isCycle scale second] at segment_inter
  obtain ⟨axis_eq, start_eq⟩ := fineGridPositiveOpenSegment_inter_nonempty scale_ne
    (fineGridCycleEdgeStart cycle cycle_isCycle first)
    (fineGridCycleEdgeStart cycle cycle_isCycle second)
    (fineGridCycleEdgeAxis cycle cycle_isCycle first)
    (fineGridCycleEdgeAxis cycle cycle_isCycle second) segment_inter
  apply indices_ne
  apply fineGridCycleEdge_sym2_injective cycle_isCycle
  apply (Sym2.map.injective Subtype.val_injective)
  rw [Sym2.map_mk, Sym2.map_mk,
    fineGridCycleEdge_sym2_eq_positive cycle cycle_isCycle first,
    fineGridCycleEdge_sym2_eq_positive cycle cycle_isCycle second,
    axis_eq, start_eq]

theorem fineGridCyclePolygon_vertex_not_mem_openSegment {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_ne : scale ≠ 0)
    (vertexIndex edge : Fin cycle.length) :
    (fineGridCyclePolygon cycle scale) vertexIndex ∉
      openSegment ℝ ((fineGridCyclePolygon cycle scale) edge)
        ((fineGridCyclePolygon cycle scale) (finRotate cycle.length edge)) := by
  change fineGridPoint scale (cycle.getVert vertexIndex).val ∉ _
  rw [fineGridCyclePolygon_openSegment_eq_positive cycle cycle_isCycle scale edge]
  exact fineGridPoint_not_mem_positiveOpenSegment scale_ne
    (fineGridCycleEdgeStart cycle cycle_isCycle edge) (cycle.getVert vertexIndex).val
    (fineGridCycleEdgeAxis cycle cycle_isCycle edge)

theorem fineGridCyclePolygon_vertex_mem_edgeSet_iff {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_ne : scale ≠ 0)
    (vertexIndex edge : Fin cycle.length) :
    (fineGridCyclePolygon cycle scale) vertexIndex ∈
        (fineGridCyclePolygon cycle scale).edgeSet ℝ edge ↔
      vertexIndex = edge ∨ vertexIndex = finRotate cycle.length edge := by
  let polygon := fineGridCyclePolygon cycle scale
  have polygon_injective : Function.Injective polygon :=
    fineGridCyclePolygon_vertices_injective cycle_isCycle scale_ne
  constructor
  · intro vertex_mem_edge
    by_cases vertex_eq_start : vertexIndex = edge
    · exact Or.inl vertex_eq_start
    by_cases vertex_eq_finish : vertexIndex = finRotate cycle.length edge
    · exact Or.inr vertex_eq_finish
    exfalso
    apply fineGridCyclePolygon_vertex_not_mem_openSegment cycle_isCycle scale_ne vertexIndex edge
    apply mem_openSegment_of_ne_left_right
    · intro start_eq_vertex
      exact vertex_eq_start (polygon_injective start_eq_vertex.symm)
    · intro finish_eq_vertex
      exact vertex_eq_finish (polygon_injective finish_eq_vertex.symm)
    · simpa only [Polygon.edgeSet, affineSegment_eq_segment] using vertex_mem_edge
  · rintro (rfl | rfl)
    · rw [Polygon.edgeSet, affineSegment_eq_segment]
      exact left_mem_segment ℝ _ _
    · rw [Polygon.edgeSet, affineSegment_eq_segment]
      exact right_mem_segment ℝ _ _

theorem fineGridCyclePolygon_edge_intersection_subset_endpoints {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_ne : scale ≠ 0)
    {first second : Fin cycle.length} (indices_ne : first ≠ second) :
    (fineGridCyclePolygon cycle scale).edgeSet ℝ first ∩
        (fineGridCyclePolygon cycle scale).edgeSet ℝ second ⊆
      {(fineGridCyclePolygon cycle scale) first,
        (fineGridCyclePolygon cycle scale) (finRotate cycle.length first)} := by
  let polygon := fineGridCyclePolygon cycle scale
  intro point point_mem
  by_cases point_eq_first : point = polygon first
  · exact Set.mem_insert_iff.mpr (Or.inl point_eq_first)
  by_cases point_eq_first_finish : point = polygon (finRotate cycle.length first)
  · exact Set.mem_insert_iff.mpr
      (Or.inr (Set.mem_singleton_iff.mpr point_eq_first_finish))
  have point_mem_first_open :
      point ∈ openSegment ℝ (polygon first) (polygon (finRotate cycle.length first)) := by
    apply mem_openSegment_of_ne_left_right
      (Ne.symm point_eq_first) (Ne.symm point_eq_first_finish)
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using point_mem.1
  by_cases point_eq_second : point = polygon second
  · subst point
    exact (fineGridCyclePolygon_vertex_not_mem_openSegment cycle_isCycle scale_ne
      second first point_mem_first_open).elim
  by_cases point_eq_second_finish : point = polygon (finRotate cycle.length second)
  · subst point
    exact (fineGridCyclePolygon_vertex_not_mem_openSegment cycle_isCycle scale_ne
      (finRotate cycle.length second) first point_mem_first_open).elim
  have point_mem_second_open :
      point ∈ openSegment ℝ (polygon second) (polygon (finRotate cycle.length second)) := by
    apply mem_openSegment_of_ne_left_right
      (Ne.symm point_eq_second) (Ne.symm point_eq_second_finish)
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using point_mem.2
  exact (Set.disjoint_left.mp
    (fineGridCyclePolygon_openSegments_disjoint cycle_isCycle scale_ne indices_ne)
    point_mem_first_open point_mem_second_open).elim

theorem fineGridCyclePolygon_edge_intersection {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_ne : scale ≠ 0)
    (first second : Fin cycle.length) :
    (fineGridCyclePolygon cycle scale).edgeSet ℝ first ∩
        (fineGridCyclePolygon cycle scale).edgeSet ℝ second =
      if first = second then (fineGridCyclePolygon cycle scale).edgeSet ℝ first
      else if finRotate cycle.length first = second then
        {(fineGridCyclePolygon cycle scale) second}
      else if finRotate cycle.length second = first then
        {(fineGridCyclePolygon cycle scale) first}
      else ∅ := by
  let polygon := fineGridCyclePolygon cycle scale
  by_cases indices_eq : first = second
  · subst second
    simp
  rw [if_neg indices_eq]
  have intersection_subset :=
    fineGridCyclePolygon_edge_intersection_subset_endpoints
      cycle_isCycle scale_ne indices_eq
  by_cases incoming : finRotate cycle.length first = second
  · rw [if_pos incoming]
    apply Set.Subset.antisymm
    · intro point point_mem
      rcases Set.mem_insert_iff.mp (intersection_subset point_mem) with
        point_eq_first | point_eq_finish
      · have first_mem_second : polygon first ∈ polygon.edgeSet ℝ second := by
          rw [← point_eq_first]
          exact point_mem.2
        rcases (fineGridCyclePolygon_vertex_mem_edgeSet_iff
          cycle_isCycle scale_ne first second).mp first_mem_second with
          first_eq_second | first_eq_second_finish
        · exact (indices_eq first_eq_second).elim
        · exfalso
          apply finRotate_finRotate_ne cycle_isCycle.three_le_length first
          calc
            finRotate cycle.length (finRotate cycle.length first) =
                finRotate cycle.length second := congrArg (finRotate cycle.length) incoming
            _ = first := first_eq_second_finish.symm
      · exact Set.mem_singleton_iff.mpr
          (point_eq_finish.trans (congrArg polygon incoming))
    · intro point point_mem
      have point_eq_second := Set.mem_singleton_iff.mp point_mem
      subst point
      constructor
      · exact (fineGridCyclePolygon_vertex_mem_edgeSet_iff
          cycle_isCycle scale_ne second first).mpr (Or.inr incoming.symm)
      · exact (fineGridCyclePolygon_vertex_mem_edgeSet_iff
          cycle_isCycle scale_ne second second).mpr (Or.inl rfl)
  rw [if_neg incoming]
  by_cases outgoing : finRotate cycle.length second = first
  · rw [if_pos outgoing]
    apply Set.Subset.antisymm
    · intro point point_mem
      rcases Set.mem_insert_iff.mp (intersection_subset point_mem) with
        point_eq_first | point_eq_finish
      · exact Set.mem_singleton_iff.mpr point_eq_first
      · have finish_mem_second :
            polygon (finRotate cycle.length first) ∈ polygon.edgeSet ℝ second := by
          rw [← point_eq_finish]
          exact point_mem.2
        rcases (fineGridCyclePolygon_vertex_mem_edgeSet_iff
          cycle_isCycle scale_ne (finRotate cycle.length first) second).mp
            finish_mem_second with finish_eq_second | finishes_eq
        · exact (incoming finish_eq_second).elim
        · exact (indices_eq ((finRotate cycle.length).injective finishes_eq)).elim
    · intro point point_mem
      have point_eq_first := Set.mem_singleton_iff.mp point_mem
      subst point
      constructor
      · exact (fineGridCyclePolygon_vertex_mem_edgeSet_iff
          cycle_isCycle scale_ne first first).mpr (Or.inl rfl)
      · exact (fineGridCyclePolygon_vertex_mem_edgeSet_iff
          cycle_isCycle scale_ne first second).mpr (Or.inr outgoing.symm)
  rw [if_neg outgoing]
  apply Set.Subset.antisymm
  · intro point point_mem
    rcases Set.mem_insert_iff.mp (intersection_subset point_mem) with
      point_eq_first | point_eq_finish
    · have first_mem_second : polygon first ∈ polygon.edgeSet ℝ second := by
        rw [← point_eq_first]
        exact point_mem.2
      rcases (fineGridCyclePolygon_vertex_mem_edgeSet_iff
        cycle_isCycle scale_ne first second).mp first_mem_second with
        first_eq_second | first_eq_second_finish
      · exact (indices_eq first_eq_second).elim
      · exact (outgoing first_eq_second_finish.symm).elim
    · have finish_mem_second :
          polygon (finRotate cycle.length first) ∈ polygon.edgeSet ℝ second := by
        rw [← point_eq_finish]
        exact point_mem.2
      rcases (fineGridCyclePolygon_vertex_mem_edgeSet_iff
        cycle_isCycle scale_ne (finRotate cycle.length first) second).mp
          finish_mem_second with finish_eq_second | finishes_eq
      · exact (incoming finish_eq_second).elim
      · exact (indices_eq ((finRotate cycle.length).injective finishes_eq)).elim
  · exact Set.empty_subset _

theorem fineGridCyclePolygon_simple {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_ne : scale ≠ 0) :
    SimplePolygonData (fineGridCyclePolygon cycle scale) :=
  {
    three_le := fineGridCyclePolygon_three_le cycle_isCycle
    vertices_injective := fineGridCyclePolygon_vertices_injective cycle_isCycle scale_ne
    edges_nondegenerate := fineGridCyclePolygon_edges_nondegenerate cycle_isCycle scale_ne
    edge_intersection := fineGridCyclePolygon_edge_intersection cycle_isCycle scale_ne
  }

def fineGridBoundaryFirstCell (vertex : SquareGridIndex) :
    FineGridDirection → SquareGridIndex
  | .east => fineGridSoutheast vertex
  | .north => fineGridNorthwest vertex
  | .west | .south => fineGridSouthwest vertex

def fineGridBoundarySecondCell (vertex : SquareGridIndex) :
    FineGridDirection → SquareGridIndex
  | .east | .north => fineGridNortheast vertex
  | .west => fineGridNorthwest vertex
  | .south => fineGridSoutheast vertex

theorem fineGridBoundaryDirection_eq_transition (cells : Set SquareGridIndex)
    (vertex : SquareGridIndex) (direction : FineGridDirection) :
    FineGridBoundaryDirection cells vertex direction =
      FineGridTransition cells (fineGridBoundaryFirstCell vertex direction)
        (fineGridBoundarySecondCell vertex direction) := by
  fin_cases direction <;> rfl

theorem fineGridEdge_endpoints_mem_firstCell {scale : ℝ} (scale_pos : 0 < scale)
    (vertex : SquareGridIndex) (direction : FineGridDirection) :
    fineGridPoint scale vertex ∈
        squareGridCell scale (fineGridBoundaryFirstCell vertex direction) ∧
      fineGridPoint scale (fineGridStep vertex direction) ∈
        squareGridCell scale (fineGridBoundaryFirstCell vertex direction) := by
  fin_cases direction <;> constructor <;> rw [mem_squareGridCell_iff] <;>
    intro coordinate <;> fin_cases coordinate <;>
    simp [fineGridPoint, fineGridBoundaryFirstCell, fineGridStep,
      fineGridSoutheast, fineGridNorthwest, fineGridSouthwest] <;> linarith

theorem fineGridEdge_endpoints_mem_secondCell {scale : ℝ} (scale_pos : 0 < scale)
    (vertex : SquareGridIndex) (direction : FineGridDirection) :
    fineGridPoint scale vertex ∈
        squareGridCell scale (fineGridBoundarySecondCell vertex direction) ∧
      fineGridPoint scale (fineGridStep vertex direction) ∈
        squareGridCell scale (fineGridBoundarySecondCell vertex direction) := by
  fin_cases direction <;> constructor <;> rw [mem_squareGridCell_iff] <;>
    intro coordinate <;> fin_cases coordinate <;>
    simp [fineGridPoint, fineGridBoundarySecondCell, fineGridStep,
      fineGridNortheast, fineGridNorthwest, fineGridSoutheast] <;> linarith

theorem fineGridEdge_subset_firstCell {scale : ℝ} (scale_pos : 0 < scale)
    (vertex : SquareGridIndex) (direction : FineGridDirection) :
    segment ℝ (fineGridPoint scale vertex)
        (fineGridPoint scale (fineGridStep vertex direction)) ⊆
      squareGridCell scale (fineGridBoundaryFirstCell vertex direction) :=
  (squareGridCell_isConvex scale _).segment_subset
    (fineGridEdge_endpoints_mem_firstCell scale_pos vertex direction).1
    (fineGridEdge_endpoints_mem_firstCell scale_pos vertex direction).2

theorem fineGridEdge_subset_secondCell {scale : ℝ} (scale_pos : 0 < scale)
    (vertex : SquareGridIndex) (direction : FineGridDirection) :
    segment ℝ (fineGridPoint scale vertex)
        (fineGridPoint scale (fineGridStep vertex direction)) ⊆
      squareGridCell scale (fineGridBoundarySecondCell vertex direction) :=
  (squareGridCell_isConvex scale _).segment_subset
    (fineGridEdge_endpoints_mem_secondCell scale_pos vertex direction).1
    (fineGridEdge_endpoints_mem_secondCell scale_pos vertex direction).2

theorem fineGridBoundaryEdge_subset_cellUnion {cells : Set SquareGridIndex}
    {scale : ℝ} (scale_pos : 0 < scale) {vertex : SquareGridIndex}
    {direction : FineGridDirection}
    (boundary : FineGridBoundaryDirection cells vertex direction) :
    segment ℝ (fineGridPoint scale vertex)
        (fineGridPoint scale (fineGridStep vertex direction)) ⊆
      ⋃ cell ∈ cells, squareGridCell scale cell := by
  rw [fineGridBoundaryDirection_eq_transition] at boundary
  rcases boundary with ⟨first_mem, _⟩ | ⟨_, second_mem⟩
  · exact (fineGridEdge_subset_firstCell scale_pos vertex direction).trans
      (Set.subset_iUnion_of_subset (fineGridBoundaryFirstCell vertex direction)
        (Set.subset_iUnion_of_subset first_mem fun _ point_mem => point_mem))
  · exact (fineGridEdge_subset_secondCell scale_pos vertex direction).trans
      (Set.subset_iUnion_of_subset (fineGridBoundarySecondCell vertex direction)
        (Set.subset_iUnion_of_subset second_mem fun _ point_mem => point_mem))

theorem fineGridBoundaryEdge_disjoint_interior_cellUnion {cells : Set SquareGridIndex}
    {scale : ℝ} (scale_pos : 0 < scale) {vertex : SquareGridIndex}
    {direction : FineGridDirection}
    (boundary : FineGridBoundaryDirection cells vertex direction) :
    Disjoint
      (segment ℝ (fineGridPoint scale vertex)
        (fineGridPoint scale (fineGridStep vertex direction)))
      (interior (⋃ cell ∈ cells, squareGridCell scale cell)) := by
  rw [fineGridBoundaryDirection_eq_transition] at boundary
  rw [Set.disjoint_left]
  intro point point_mem_edge point_mem_union_interior
  rcases boundary with ⟨_, second_not_mem⟩ | ⟨first_not_mem, _⟩
  · have point_mem_secondCell :=
      fineGridEdge_subset_secondCell scale_pos vertex direction point_mem_edge
    have point_mem_closure :
        point ∈ closure
          (interior (squareGridCell scale (fineGridBoundarySecondCell vertex direction))) := by
      rw [closure_interior_squareGridCell scale_pos]
      exact point_mem_secondCell
    rw [mem_closure_iff] at point_mem_closure
    obtain ⟨nearby, nearby_mem_union_interior, nearby_mem_secondInterior⟩ :=
      point_mem_closure _ isOpen_interior point_mem_union_interior
    exact Set.disjoint_left.mp
      (interior_squareGridCell_disjoint_cellUnion_of_not_mem scale_pos second_not_mem)
      nearby_mem_secondInterior (interior_subset nearby_mem_union_interior)
  · have point_mem_firstCell :=
      fineGridEdge_subset_firstCell scale_pos vertex direction point_mem_edge
    have point_mem_closure :
        point ∈ closure
          (interior (squareGridCell scale (fineGridBoundaryFirstCell vertex direction))) := by
      rw [closure_interior_squareGridCell scale_pos]
      exact point_mem_firstCell
    rw [mem_closure_iff] at point_mem_closure
    obtain ⟨nearby, nearby_mem_union_interior, nearby_mem_firstInterior⟩ :=
      point_mem_closure _ isOpen_interior point_mem_union_interior
    exact Set.disjoint_left.mp
      (interior_squareGridCell_disjoint_cellUnion_of_not_mem scale_pos first_not_mem)
      nearby_mem_firstInterior (interior_subset nearby_mem_union_interior)

theorem fineGridCycleEdgeDirection_isBoundary {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    (cycle : (fineGridBoundaryGraph cells).Walk vertex vertex)
    (cycle_isCycle : cycle.IsCycle) (index : Fin cycle.length) :
    FineGridBoundaryDirection cells (cycle.getVert index).val
      (fineGridCycleEdgeDirection cycle cycle_isCycle index) := by
  obtain ⟨direction, neighbor_eq⟩ := fineGridBoundaryGraph_adj_iff.mp
    (fineGridCycle_getVert_finRotate_adj cycle_isCycle index)
  have neighbor_value_eq := congrArg Subtype.val neighbor_eq
  have direction_eq : fineGridCycleEdgeDirection cycle cycle_isCycle index = direction := by
    apply fineGridStep_injective (cycle.getVert index).val
    calc
      fineGridStep (cycle.getVert index).val
          (fineGridCycleEdgeDirection cycle cycle_isCycle index) =
          (cycle.getVert (finRotate cycle.length index)).val :=
        (fineGridCycleEdgeDirection_spec cycle cycle_isCycle index).symm
      _ = fineGridStep (cycle.getVert index).val direction := neighbor_value_eq
  rw [direction_eq, ← mem_fineGridBoundaryDirections]
  exact direction.property

theorem fineGridCyclePolygon_edgeSet_subset_cellUnion {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_pos : 0 < scale)
    (index : Fin cycle.length) :
    (fineGridCyclePolygon cycle scale).edgeSet ℝ index ⊆
      ⋃ cell ∈ cells, squareGridCell scale cell := by
  rw [Polygon.edgeSet, affineSegment_eq_segment]
  change segment ℝ (fineGridPoint scale (cycle.getVert index).val)
      (fineGridPoint scale (cycle.getVert (finRotate cycle.length index)).val) ⊆ _
  rw [fineGridCycleEdgeDirection_spec cycle cycle_isCycle index]
  exact fineGridBoundaryEdge_subset_cellUnion scale_pos
    (fineGridCycleEdgeDirection_isBoundary cycle cycle_isCycle index)

theorem fineGridCyclePolygon_edgeSet_disjoint_interior_cellUnion
    {cells : Set SquareGridIndex} {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_pos : 0 < scale)
    (index : Fin cycle.length) :
    Disjoint ((fineGridCyclePolygon cycle scale).edgeSet ℝ index)
      (interior (⋃ cell ∈ cells, squareGridCell scale cell)) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment]
  change Disjoint
    (segment ℝ (fineGridPoint scale (cycle.getVert index).val)
      (fineGridPoint scale (cycle.getVert (finRotate cycle.length index)).val)) _
  rw [fineGridCycleEdgeDirection_spec cycle cycle_isCycle index]
  exact fineGridBoundaryEdge_disjoint_interior_cellUnion scale_pos
    (fineGridCycleEdgeDirection_isBoundary cycle cycle_isCycle index)

theorem fineGridCyclePolygon_boundary_subset_cellUnion {cells : Set SquareGridIndex}
    {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_pos : 0 < scale) :
    (fineGridCyclePolygon cycle scale).boundary ℝ ⊆
      ⋃ cell ∈ cells, squareGridCell scale cell := by
  intro point point_mem
  rw [Polygon.boundary, Set.mem_iUnion] at point_mem
  obtain ⟨index, point_mem⟩ := point_mem
  exact fineGridCyclePolygon_edgeSet_subset_cellUnion cycle_isCycle scale_pos index point_mem

theorem fineGridCyclePolygon_boundary_disjoint_interior_cellUnion
    {cells : Set SquareGridIndex} {vertex : FineGridBoundaryVertices cells}
    {cycle : (fineGridBoundaryGraph cells).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) {scale : ℝ} (scale_pos : 0 < scale) :
    Disjoint ((fineGridCyclePolygon cycle scale).boundary ℝ)
      (interior (⋃ cell ∈ cells, squareGridCell scale cell)) := by
  rw [Set.disjoint_left]
  intro point point_mem_boundary point_mem_interior
  rw [Polygon.boundary, Set.mem_iUnion] at point_mem_boundary
  obtain ⟨index, point_mem_edge⟩ := point_mem_boundary
  exact Set.disjoint_left.mp
    (fineGridCyclePolygon_edgeSet_disjoint_interior_cellUnion
      cycle_isCycle scale_pos index) point_mem_edge point_mem_interior

theorem regularFineGridCyclePolygon_boundary_subset_cover
    {mesh : ℝ} (mesh_pos : 0 < mesh) {region : Set Plane}
    {vertex : FineGridBoundaryVertices (regularFineGridCellsMeeting mesh region)}
    {cycle : (fineGridBoundaryGraph
      (regularFineGridCellsMeeting mesh region)).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) :
    (fineGridCyclePolygon cycle (mesh / 4)).boundary ℝ ⊆
      regularSquareGridCover mesh region := by
  rw [regularSquareGridCover_eq_fineGridCover mesh_pos, regularFineGridCover]
  exact fineGridCyclePolygon_boundary_subset_cellUnion cycle_isCycle (by positivity)

theorem regularFineGridCyclePolygon_boundary_disjoint_coverInterior
    {mesh : ℝ} (mesh_pos : 0 < mesh) {region : Set Plane}
    {vertex : FineGridBoundaryVertices (regularFineGridCellsMeeting mesh region)}
    {cycle : (fineGridBoundaryGraph
      (regularFineGridCellsMeeting mesh region)).Walk vertex vertex}
    (cycle_isCycle : cycle.IsCycle) :
    Disjoint ((fineGridCyclePolygon cycle (mesh / 4)).boundary ℝ)
      (interior (regularSquareGridCover mesh region)) := by
  rw [regularSquareGridCover_eq_fineGridCover mesh_pos, regularFineGridCover]
  exact fineGridCyclePolygon_boundary_disjoint_interior_cellUnion
    cycle_isCycle (by positivity)

end

end Submission
