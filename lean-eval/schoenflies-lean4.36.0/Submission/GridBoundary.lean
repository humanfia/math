import Submission.GridRegularization
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace Submission

noncomputable section

def fineGridSouthwest (vertex : SquareGridIndex) : SquareGridIndex :=
  ![vertex 0 - 1, vertex 1 - 1]

def fineGridSoutheast (vertex : SquareGridIndex) : SquareGridIndex :=
  ![vertex 0, vertex 1 - 1]

def fineGridNorthwest (vertex : SquareGridIndex) : SquareGridIndex :=
  ![vertex 0 - 1, vertex 1]

def fineGridNortheast (vertex : SquareGridIndex) : SquareGridIndex :=
  ![vertex 0, vertex 1]

theorem mem_regularFineGridCellsMeeting_of_parent {mesh : ℝ} {region : Set Plane}
    {parent fineIndex : SquareGridIndex}
    (parent_mem : parent ∈ squareGridCellsMeeting mesh region)
    (fineIndex_mem : fineIndex ∈ regularFineGridIndices parent) :
    fineIndex ∈ regularFineGridCellsMeeting mesh region := by
  rw [regularFineGridCellsMeeting, Set.mem_iUnion]
  exact ⟨parent, Set.mem_iUnion.mpr ⟨parent_mem, fineIndex_mem⟩⟩

theorem exists_parent_of_mem_regularFineGridCellsMeeting {mesh : ℝ} {region : Set Plane}
    {fineIndex : SquareGridIndex}
    (fineIndex_mem : fineIndex ∈ regularFineGridCellsMeeting mesh region) :
    ∃ parent ∈ squareGridCellsMeeting mesh region,
      fineIndex ∈ regularFineGridIndices parent := by
  rw [regularFineGridCellsMeeting, Set.mem_iUnion] at fineIndex_mem
  obtain ⟨parent, fineIndex_mem⟩ := fineIndex_mem
  rw [Set.mem_iUnion] at fineIndex_mem
  exact ⟨parent, fineIndex_mem.1, fineIndex_mem.2⟩

theorem regularFineGridCellsMeeting_sw_ne {mesh : ℝ} {region : Set Plane}
    (vertex : SquareGridIndex)
    (southwest_mem : fineGridSouthwest vertex ∈ regularFineGridCellsMeeting mesh region)
    (northeast_mem : fineGridNortheast vertex ∈ regularFineGridCellsMeeting mesh region) :
    fineGridSoutheast vertex ∈ regularFineGridCellsMeeting mesh region ∨
      fineGridNorthwest vertex ∈ regularFineGridCellsMeeting mesh region := by
  by_contra adjacent_not_mem
  push Not at adjacent_not_mem
  obtain ⟨southwestParent, southwestParent_mem, southwest_bounds⟩ :=
    exists_parent_of_mem_regularFineGridCellsMeeting southwest_mem
  obtain ⟨northeastParent, northeastParent_mem, northeast_bounds⟩ :=
    exists_parent_of_mem_regularFineGridCellsMeeting northeast_mem
  rw [regularFineGridIndices, Set.mem_pi] at southwest_bounds northeast_bounds
  have southwest_x_eq :
      fineGridSouthwest vertex 0 = 4 * southwestParent 0 + 4 := by
    apply le_antisymm
    · exact (southwest_bounds 0 (Set.mem_univ 0)).2
    · apply le_of_not_gt
      intro southwest_x_lt
      apply adjacent_not_mem.1
      apply mem_regularFineGridCellsMeeting_of_parent southwestParent_mem
      rw [regularFineGridIndices, Set.mem_pi]
      intro coordinate _
      fin_cases coordinate
      · have bounds := southwest_bounds 0 (Set.mem_univ 0)
        simp [fineGridSouthwest, fineGridSoutheast] at southwest_x_lt bounds ⊢
        omega
      · have bounds := southwest_bounds 1 (Set.mem_univ 1)
        simpa [fineGridSouthwest, fineGridSoutheast] using bounds
  have southwest_y_eq :
      fineGridSouthwest vertex 1 = 4 * southwestParent 1 + 4 := by
    apply le_antisymm
    · exact (southwest_bounds 1 (Set.mem_univ 1)).2
    · apply le_of_not_gt
      intro southwest_y_lt
      apply adjacent_not_mem.2
      apply mem_regularFineGridCellsMeeting_of_parent southwestParent_mem
      rw [regularFineGridIndices, Set.mem_pi]
      intro coordinate _
      fin_cases coordinate
      · have bounds := southwest_bounds 0 (Set.mem_univ 0)
        simpa [fineGridSouthwest, fineGridNorthwest] using bounds
      · have bounds := southwest_bounds 1 (Set.mem_univ 1)
        simp [fineGridSouthwest, fineGridNorthwest] at southwest_y_lt bounds ⊢
        omega
  have northeast_x_eq :
      fineGridNortheast vertex 0 = 4 * northeastParent 0 - 1 := by
    apply le_antisymm
    · apply le_of_not_gt
      intro northeast_x_gt
      apply adjacent_not_mem.2
      apply mem_regularFineGridCellsMeeting_of_parent northeastParent_mem
      rw [regularFineGridIndices, Set.mem_pi]
      intro coordinate _
      fin_cases coordinate
      · have bounds := northeast_bounds 0 (Set.mem_univ 0)
        simp [fineGridNortheast, fineGridNorthwest] at northeast_x_gt bounds ⊢
        omega
      · have bounds := northeast_bounds 1 (Set.mem_univ 1)
        simpa [fineGridNortheast, fineGridNorthwest] using bounds
    · exact (northeast_bounds 0 (Set.mem_univ 0)).1
  have northeast_y_eq :
      fineGridNortheast vertex 1 = 4 * northeastParent 1 - 1 := by
    apply le_antisymm
    · apply le_of_not_gt
      intro northeast_y_gt
      apply adjacent_not_mem.1
      apply mem_regularFineGridCellsMeeting_of_parent northeastParent_mem
      rw [regularFineGridIndices, Set.mem_pi]
      intro coordinate _
      fin_cases coordinate
      · have bounds := northeast_bounds 0 (Set.mem_univ 0)
        simpa [fineGridNortheast, fineGridSoutheast] using bounds
      · have bounds := northeast_bounds 1 (Set.mem_univ 1)
        simp [fineGridNortheast, fineGridSoutheast] at northeast_y_gt bounds ⊢
        omega
    · exact (northeast_bounds 1 (Set.mem_univ 1)).1
  have adjacent_coordinates :
      fineGridNortheast vertex 0 = fineGridSouthwest vertex 0 + 1 := by
    simp [fineGridNortheast, fineGridSouthwest]
  omega

theorem regularFineGridCellsMeeting_se_nw {mesh : ℝ} {region : Set Plane}
    (vertex : SquareGridIndex)
    (southeast_mem : fineGridSoutheast vertex ∈ regularFineGridCellsMeeting mesh region)
    (northwest_mem : fineGridNorthwest vertex ∈ regularFineGridCellsMeeting mesh region) :
    fineGridSouthwest vertex ∈ regularFineGridCellsMeeting mesh region ∨
      fineGridNortheast vertex ∈ regularFineGridCellsMeeting mesh region := by
  by_contra adjacent_not_mem
  push Not at adjacent_not_mem
  obtain ⟨southeastParent, southeastParent_mem, southeast_bounds⟩ :=
    exists_parent_of_mem_regularFineGridCellsMeeting southeast_mem
  obtain ⟨northwestParent, northwestParent_mem, northwest_bounds⟩ :=
    exists_parent_of_mem_regularFineGridCellsMeeting northwest_mem
  rw [regularFineGridIndices, Set.mem_pi] at southeast_bounds northwest_bounds
  have southeast_x_eq :
      fineGridSoutheast vertex 0 = 4 * southeastParent 0 - 1 := by
    apply le_antisymm
    · apply le_of_not_gt
      intro southeast_x_gt
      apply adjacent_not_mem.1
      apply mem_regularFineGridCellsMeeting_of_parent southeastParent_mem
      rw [regularFineGridIndices, Set.mem_pi]
      intro coordinate _
      fin_cases coordinate
      · have bounds := southeast_bounds 0 (Set.mem_univ 0)
        simp [fineGridSoutheast, fineGridSouthwest] at southeast_x_gt bounds ⊢
        omega
      · have bounds := southeast_bounds 1 (Set.mem_univ 1)
        simpa [fineGridSoutheast, fineGridSouthwest] using bounds
    · exact (southeast_bounds 0 (Set.mem_univ 0)).1
  have southeast_y_eq :
      fineGridSoutheast vertex 1 = 4 * southeastParent 1 + 4 := by
    apply le_antisymm
    · exact (southeast_bounds 1 (Set.mem_univ 1)).2
    · apply le_of_not_gt
      intro southeast_y_lt
      apply adjacent_not_mem.2
      apply mem_regularFineGridCellsMeeting_of_parent southeastParent_mem
      rw [regularFineGridIndices, Set.mem_pi]
      intro coordinate _
      fin_cases coordinate
      · have bounds := southeast_bounds 0 (Set.mem_univ 0)
        simpa [fineGridSoutheast, fineGridNortheast] using bounds
      · have bounds := southeast_bounds 1 (Set.mem_univ 1)
        simp [fineGridSoutheast, fineGridNortheast] at southeast_y_lt bounds ⊢
        omega
  have northwest_x_eq :
      fineGridNorthwest vertex 0 = 4 * northwestParent 0 + 4 := by
    apply le_antisymm
    · exact (northwest_bounds 0 (Set.mem_univ 0)).2
    · apply le_of_not_gt
      intro northwest_x_lt
      apply adjacent_not_mem.2
      apply mem_regularFineGridCellsMeeting_of_parent northwestParent_mem
      rw [regularFineGridIndices, Set.mem_pi]
      intro coordinate _
      fin_cases coordinate
      · have bounds := northwest_bounds 0 (Set.mem_univ 0)
        simp [fineGridNorthwest, fineGridNortheast] at northwest_x_lt bounds ⊢
        omega
      · have bounds := northwest_bounds 1 (Set.mem_univ 1)
        simpa [fineGridNorthwest, fineGridNortheast] using bounds
  have northwest_y_eq :
      fineGridNorthwest vertex 1 = 4 * northwestParent 1 - 1 := by
    apply le_antisymm
    · apply le_of_not_gt
      intro northwest_y_gt
      apply adjacent_not_mem.1
      apply mem_regularFineGridCellsMeeting_of_parent northwestParent_mem
      rw [regularFineGridIndices, Set.mem_pi]
      intro coordinate _
      fin_cases coordinate
      · have bounds := northwest_bounds 0 (Set.mem_univ 0)
        simpa [fineGridNorthwest, fineGridSouthwest] using bounds
      · have bounds := northwest_bounds 1 (Set.mem_univ 1)
        simp [fineGridNorthwest, fineGridSouthwest] at northwest_y_gt bounds ⊢
        omega
    · exact (northwest_bounds 1 (Set.mem_univ 1)).1
  have adjacent_coordinates :
      fineGridSoutheast vertex 0 = fineGridNorthwest vertex 0 + 1 := by
    simp [fineGridSoutheast, fineGridNorthwest]
  omega

def FineGridFourWayBoundary (cells : Set SquareGridIndex) (vertex : SquareGridIndex) : Prop :=
  (fineGridSouthwest vertex ∈ cells ∧ fineGridNortheast vertex ∈ cells ∧
      fineGridSoutheast vertex ∉ cells ∧ fineGridNorthwest vertex ∉ cells) ∨
    (fineGridSoutheast vertex ∈ cells ∧ fineGridNorthwest vertex ∈ cells ∧
      fineGridSouthwest vertex ∉ cells ∧ fineGridNortheast vertex ∉ cells)

theorem regularFineGridCellsMeeting_not_fourWayBoundary
    {mesh : ℝ} {region : Set Plane} (vertex : SquareGridIndex) :
    ¬FineGridFourWayBoundary (regularFineGridCellsMeeting mesh region) vertex := by
  rintro (⟨southwest_mem, northeast_mem, southeast_not_mem, northwest_not_mem⟩ |
    ⟨southeast_mem, northwest_mem, southwest_not_mem, northeast_not_mem⟩)
  · rcases regularFineGridCellsMeeting_sw_ne vertex southwest_mem northeast_mem with
      southeast_mem | northwest_mem
    · exact southeast_not_mem southeast_mem
    · exact northwest_not_mem northwest_mem
  · rcases regularFineGridCellsMeeting_se_nw vertex southeast_mem northwest_mem with
      southwest_mem | northeast_mem
    · exact southwest_not_mem southwest_mem
    · exact northeast_not_mem northeast_mem

inductive FineGridDirection where
  | east
  | north
  | west
  | south
deriving DecidableEq

instance : Fintype FineGridDirection where
  elems := {.east, .north, .west, .south}
  complete direction := by cases direction <;> simp

def FineGridTransition (cells : Set SquareGridIndex)
    (first second : SquareGridIndex) : Prop :=
  (first ∈ cells ∧ second ∉ cells) ∨ (first ∉ cells ∧ second ∈ cells)

def FineGridBoundaryDirection (cells : Set SquareGridIndex) (vertex : SquareGridIndex) :
    FineGridDirection → Prop
  | .east => FineGridTransition cells (fineGridSoutheast vertex) (fineGridNortheast vertex)
  | .north => FineGridTransition cells (fineGridNorthwest vertex) (fineGridNortheast vertex)
  | .west => FineGridTransition cells (fineGridSouthwest vertex) (fineGridNorthwest vertex)
  | .south => FineGridTransition cells (fineGridSouthwest vertex) (fineGridSoutheast vertex)

def fineGridBoundaryDirections (cells : Set SquareGridIndex) (vertex : SquareGridIndex) :
    Finset FineGridDirection := by
  classical
  exact (if FineGridBoundaryDirection cells vertex .east then {.east} else ∅) ∪
    (if FineGridBoundaryDirection cells vertex .north then {.north} else ∅) ∪
    (if FineGridBoundaryDirection cells vertex .west then {.west} else ∅) ∪
    (if FineGridBoundaryDirection cells vertex .south then {.south} else ∅)

def FineGridBoundaryVertex (cells : Set SquareGridIndex) (vertex : SquareGridIndex) : Prop :=
  (fineGridBoundaryDirections cells vertex).Nonempty

theorem fineGridBoundaryDirections_card_eq_two {cells : Set SquareGridIndex}
    {vertex : SquareGridIndex} (no_four_way : ¬FineGridFourWayBoundary cells vertex)
    (boundary_nonempty : FineGridBoundaryVertex cells vertex) :
    (fineGridBoundaryDirections cells vertex).card = 2 := by
  classical
  by_cases southwest_mem : fineGridSouthwest vertex ∈ cells <;>
    by_cases southeast_mem : fineGridSoutheast vertex ∈ cells <;>
    by_cases northwest_mem : fineGridNorthwest vertex ∈ cells <;>
    by_cases northeast_mem : fineGridNortheast vertex ∈ cells <;>
    simp_all [FineGridFourWayBoundary, FineGridBoundaryVertex, fineGridBoundaryDirections,
      FineGridBoundaryDirection, FineGridTransition]

theorem regularFineGridBoundaryDirections_card_eq_two
    {mesh : ℝ} {region : Set Plane} {vertex : SquareGridIndex}
    (boundary_nonempty :
      FineGridBoundaryVertex (regularFineGridCellsMeeting mesh region) vertex) :
    (fineGridBoundaryDirections (regularFineGridCellsMeeting mesh region) vertex).card = 2 :=
  fineGridBoundaryDirections_card_eq_two
    (regularFineGridCellsMeeting_not_fourWayBoundary vertex) boundary_nonempty

def fineGridCellVertices (cell : SquareGridIndex) : Set SquareGridIndex :=
  {![cell 0, cell 1], ![cell 0 + 1, cell 1],
    ![cell 0, cell 1 + 1], ![cell 0 + 1, cell 1 + 1]}

def fineGridVertices (cells : Set SquareGridIndex) : Set SquareGridIndex :=
  ⋃ cell ∈ cells, fineGridCellVertices cell

theorem fineGridCellVertices_finite (cell : SquareGridIndex) :
    (fineGridCellVertices cell).Finite := by
  simp [fineGridCellVertices]

theorem vertex_mem_fineGridCellVertices_southwest (vertex : SquareGridIndex) :
    vertex ∈ fineGridCellVertices (fineGridSouthwest vertex) := by
  simp only [fineGridCellVertices, Set.mem_insert_iff, Set.mem_singleton_iff]
  right
  right
  right
  funext coordinate
  fin_cases coordinate <;> simp [fineGridSouthwest]

theorem vertex_mem_fineGridCellVertices_southeast (vertex : SquareGridIndex) :
    vertex ∈ fineGridCellVertices (fineGridSoutheast vertex) := by
  simp only [fineGridCellVertices, Set.mem_insert_iff, Set.mem_singleton_iff]
  right
  right
  left
  funext coordinate
  fin_cases coordinate <;> simp [fineGridSoutheast]

theorem vertex_mem_fineGridCellVertices_northwest (vertex : SquareGridIndex) :
    vertex ∈ fineGridCellVertices (fineGridNorthwest vertex) := by
  simp only [fineGridCellVertices, Set.mem_insert_iff, Set.mem_singleton_iff]
  right
  left
  funext coordinate
  fin_cases coordinate <;> simp [fineGridNorthwest]

theorem vertex_mem_fineGridCellVertices_northeast (vertex : SquareGridIndex) :
    vertex ∈ fineGridCellVertices (fineGridNortheast vertex) := by
  simp only [fineGridCellVertices, Set.mem_insert_iff, Set.mem_singleton_iff]
  left
  funext coordinate
  fin_cases coordinate <;> simp [fineGridNortheast]

theorem fineGridVertices_finite {cells : Set SquareGridIndex} (cells_finite : cells.Finite) :
    (fineGridVertices cells).Finite := by
  rw [fineGridVertices]
  exact cells_finite.biUnion fun cell _ => fineGridCellVertices_finite cell

theorem fineGridBoundaryVertex_subset_vertices (cells : Set SquareGridIndex) :
    {vertex | FineGridBoundaryVertex cells vertex} ⊆ fineGridVertices cells := by
  intro vertex boundary_vertex
  have incident_mem :
      fineGridSouthwest vertex ∈ cells ∨ fineGridSoutheast vertex ∈ cells ∨
        fineGridNorthwest vertex ∈ cells ∨ fineGridNortheast vertex ∈ cells := by
    by_contra incident_not_mem
    push Not at incident_not_mem
    simp [FineGridBoundaryVertex, fineGridBoundaryDirections, FineGridBoundaryDirection,
      FineGridTransition, incident_not_mem] at boundary_vertex
  rcases incident_mem with southwest_mem | southeast_mem | northwest_mem | northeast_mem
  · rw [fineGridVertices, Set.mem_iUnion]
    refine ⟨fineGridSouthwest vertex, Set.mem_iUnion.mpr ⟨southwest_mem, ?_⟩⟩
    exact vertex_mem_fineGridCellVertices_southwest vertex
  · rw [fineGridVertices, Set.mem_iUnion]
    refine ⟨fineGridSoutheast vertex, Set.mem_iUnion.mpr ⟨southeast_mem, ?_⟩⟩
    exact vertex_mem_fineGridCellVertices_southeast vertex
  · rw [fineGridVertices, Set.mem_iUnion]
    refine ⟨fineGridNorthwest vertex, Set.mem_iUnion.mpr ⟨northwest_mem, ?_⟩⟩
    exact vertex_mem_fineGridCellVertices_northwest vertex
  · rw [fineGridVertices, Set.mem_iUnion]
    refine ⟨fineGridNortheast vertex, Set.mem_iUnion.mpr ⟨northeast_mem, ?_⟩⟩
    exact vertex_mem_fineGridCellVertices_northeast vertex

theorem fineGridBoundaryVertices_finite {cells : Set SquareGridIndex}
    (cells_finite : cells.Finite) :
    {vertex | FineGridBoundaryVertex cells vertex}.Finite :=
  (fineGridVertices_finite cells_finite).subset (fineGridBoundaryVertex_subset_vertices cells)

theorem regularFineGridBoundaryVertices_finite {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_isBounded : Bornology.IsBounded region) :
    {vertex |
      FineGridBoundaryVertex (regularFineGridCellsMeeting mesh region) vertex}.Finite :=
  fineGridBoundaryVertices_finite
    (regularFineGridCellsMeeting_finite mesh_pos region_isBounded)

def fineGridStep (vertex : SquareGridIndex) : FineGridDirection → SquareGridIndex
  | .east => ![vertex 0 + 1, vertex 1]
  | .north => ![vertex 0, vertex 1 + 1]
  | .west => ![vertex 0 - 1, vertex 1]
  | .south => ![vertex 0, vertex 1 - 1]

def FineGridDirection.opposite : FineGridDirection → FineGridDirection
  | .east => .west
  | .north => .south
  | .west => .east
  | .south => .north

theorem fineGridStep_ne (vertex : SquareGridIndex) (direction : FineGridDirection) :
    fineGridStep vertex direction ≠ vertex := by
  intro step_eq
  have x_eq := congrFun step_eq 0
  have y_eq := congrFun step_eq 1
  fin_cases direction <;> simp [fineGridStep] at x_eq y_eq

theorem fineGridStep_opposite (vertex : SquareGridIndex) (direction : FineGridDirection) :
    fineGridStep (fineGridStep vertex direction) direction.opposite = vertex := by
  funext coordinate
  fin_cases direction <;> fin_cases coordinate <;>
    simp [fineGridStep, FineGridDirection.opposite]

theorem fineGridTransition_comm {cells : Set SquareGridIndex} {first second : SquareGridIndex} :
    FineGridTransition cells first second ↔ FineGridTransition cells second first := by
  simp only [FineGridTransition]
  tauto

theorem fineGridBoundaryDirection_step {cells : Set SquareGridIndex}
    (vertex : SquareGridIndex) (direction : FineGridDirection) :
    FineGridBoundaryDirection cells (fineGridStep vertex direction) direction.opposite ↔
      FineGridBoundaryDirection cells vertex direction := by
  fin_cases direction
  · simp only [FineGridDirection.opposite, FineGridBoundaryDirection]
    have first_eq :
        fineGridSouthwest (fineGridStep vertex .east) = fineGridSoutheast vertex := by
      funext coordinate
      fin_cases coordinate <;>
        simp [fineGridStep, fineGridSouthwest, fineGridSoutheast]
    have second_eq :
        fineGridNorthwest (fineGridStep vertex .east) = fineGridNortheast vertex := by
      funext coordinate
      fin_cases coordinate <;>
        simp [fineGridStep, fineGridNorthwest, fineGridNortheast]
    rw [first_eq, second_eq]
  · simp only [FineGridDirection.opposite, FineGridBoundaryDirection]
    have first_eq :
        fineGridSouthwest (fineGridStep vertex .north) = fineGridNorthwest vertex := by
      funext coordinate
      fin_cases coordinate <;>
        simp [fineGridStep, fineGridSouthwest, fineGridNorthwest]
    have second_eq :
        fineGridSoutheast (fineGridStep vertex .north) = fineGridNortheast vertex := by
      funext coordinate
      fin_cases coordinate <;>
        simp [fineGridStep, fineGridSoutheast, fineGridNortheast]
    rw [first_eq, second_eq]
  · simp only [FineGridDirection.opposite, FineGridBoundaryDirection]
    have first_eq :
        fineGridSoutheast (fineGridStep vertex .west) = fineGridSouthwest vertex := by
      funext coordinate
      fin_cases coordinate <;>
        simp [fineGridStep, fineGridSoutheast, fineGridSouthwest]
    have second_eq :
        fineGridNortheast (fineGridStep vertex .west) = fineGridNorthwest vertex := by
      funext coordinate
      fin_cases coordinate <;>
        simp [fineGridStep, fineGridNortheast, fineGridNorthwest]
    rw [first_eq, second_eq]
  · simp only [FineGridDirection.opposite, FineGridBoundaryDirection]
    have first_eq :
        fineGridNorthwest (fineGridStep vertex .south) = fineGridSouthwest vertex := by
      funext coordinate
      fin_cases coordinate <;>
        simp [fineGridStep, fineGridNorthwest, fineGridSouthwest]
    have second_eq :
        fineGridNortheast (fineGridStep vertex .south) = fineGridSoutheast vertex := by
      funext coordinate
      fin_cases coordinate <;>
        simp [fineGridStep, fineGridNortheast, fineGridSoutheast]
    rw [first_eq, second_eq]

theorem mem_fineGridBoundaryDirections {cells : Set SquareGridIndex}
    {vertex : SquareGridIndex} {direction : FineGridDirection} :
    direction ∈ fineGridBoundaryDirections cells vertex ↔
      FineGridBoundaryDirection cells vertex direction := by
  classical
  by_cases east : FineGridBoundaryDirection cells vertex .east <;>
    by_cases north : FineGridBoundaryDirection cells vertex .north <;>
    by_cases west : FineGridBoundaryDirection cells vertex .west <;>
    by_cases south : FineGridBoundaryDirection cells vertex .south <;>
    fin_cases direction <;>
    simp [fineGridBoundaryDirections, east, north, west, south]

abbrev FineGridBoundaryVertices (cells : Set SquareGridIndex) :=
  {vertex : SquareGridIndex // FineGridBoundaryVertex cells vertex}

noncomputable def fineGridBoundaryNeighbor {cells : Set SquareGridIndex}
    (vertex : FineGridBoundaryVertices cells)
    (direction : {direction // direction ∈ fineGridBoundaryDirections cells vertex}) :
    FineGridBoundaryVertices cells := by
  refine ⟨fineGridStep vertex direction, ?_⟩
  refine ⟨direction.val.opposite, ?_⟩
  rw [mem_fineGridBoundaryDirections, fineGridBoundaryDirection_step]
  exact mem_fineGridBoundaryDirections.mp direction.property

def fineGridBoundaryGraph (cells : Set SquareGridIndex) :
    SimpleGraph (FineGridBoundaryVertices cells) :=
  SimpleGraph.fromRel fun vertex neighbor =>
    ∃ direction, neighbor = fineGridBoundaryNeighbor vertex direction

theorem fineGridBoundaryNeighbor_opposite {cells : Set SquareGridIndex}
    (vertex : FineGridBoundaryVertices cells)
    (direction : {direction // direction ∈ fineGridBoundaryDirections cells vertex}) :
    ∃ opposite : {opposite // opposite ∈
        fineGridBoundaryDirections cells (fineGridBoundaryNeighbor vertex direction)},
      fineGridBoundaryNeighbor (fineGridBoundaryNeighbor vertex direction) opposite = vertex := by
  let opposite : {opposite // opposite ∈
      fineGridBoundaryDirections cells (fineGridBoundaryNeighbor vertex direction)} :=
    ⟨direction.val.opposite, by
      rw [mem_fineGridBoundaryDirections]
      change FineGridBoundaryDirection cells (fineGridStep vertex direction)
        direction.val.opposite
      rw [fineGridBoundaryDirection_step]
      exact mem_fineGridBoundaryDirections.mp direction.property⟩
  refine ⟨opposite, Subtype.ext ?_⟩
  exact fineGridStep_opposite vertex direction

theorem fineGridBoundaryGraph_adj_iff {cells : Set SquareGridIndex}
    {vertex neighbor : FineGridBoundaryVertices cells} :
    (fineGridBoundaryGraph cells).Adj vertex neighbor ↔
      ∃ direction, neighbor = fineGridBoundaryNeighbor vertex direction := by
  rw [fineGridBoundaryGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, direct | reverse⟩
    · exact direct
    · obtain ⟨direction, vertex_eq⟩ := reverse
      subst vertex
      obtain ⟨opposite, neighbor_eq⟩ :=
        fineGridBoundaryNeighbor_opposite neighbor direction
      exact ⟨opposite, neighbor_eq.symm⟩
  · rintro ⟨direction, neighbor_eq⟩
    refine ⟨?_, Or.inl ⟨direction, neighbor_eq⟩⟩
    intro vertex_eq
    have value_eq := congrArg Subtype.val vertex_eq
    rw [neighbor_eq] at value_eq
    exact fineGridStep_ne vertex direction value_eq.symm

theorem fineGridStep_injective (vertex : SquareGridIndex) :
    Function.Injective (fineGridStep vertex) := by
  intro first second step_eq
  have x_eq := congrFun step_eq 0
  have y_eq := congrFun step_eq 1
  fin_cases first <;> fin_cases second <;>
    simp [fineGridStep] at x_eq y_eq ⊢ <;> omega

noncomputable def fineGridBoundaryNeighborEquiv {cells : Set SquareGridIndex}
    (vertex : FineGridBoundaryVertices cells) :
    {direction // direction ∈ fineGridBoundaryDirections cells vertex} ≃
      (fineGridBoundaryGraph cells).neighborSet vertex := by
  apply Equiv.ofBijective
    (fun direction =>
      ⟨fineGridBoundaryNeighbor vertex direction,
        fineGridBoundaryGraph_adj_iff.mpr ⟨direction, rfl⟩⟩)
  constructor
  · intro first second neighbor_eq
    apply Subtype.ext
    apply fineGridStep_injective vertex
    exact congrArg (fun neighbor => neighbor.val.val) neighbor_eq
  · rintro ⟨neighbor, neighbor_adj⟩
    obtain ⟨direction, neighbor_eq⟩ := fineGridBoundaryGraph_adj_iff.mp neighbor_adj
    exact ⟨direction, Subtype.ext neighbor_eq.symm⟩

theorem fineGridBoundaryGraph_neighborSet_ncard {cells : Set SquareGridIndex}
    (vertex : FineGridBoundaryVertices cells) :
    ((fineGridBoundaryGraph cells).neighborSet vertex).ncard =
      (fineGridBoundaryDirections cells vertex).card := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_congr' (fineGridBoundaryNeighborEquiv vertex).symm

theorem fineGridBoundaryGraph_isCycles {cells : Set SquareGridIndex}
    (no_four_way : ∀ vertex, ¬FineGridFourWayBoundary cells vertex) :
    (fineGridBoundaryGraph cells).IsCycles := by
  intro vertex _
  rw [fineGridBoundaryGraph_neighborSet_ncard]
  exact fineGridBoundaryDirections_card_eq_two (no_four_way vertex) vertex.property

theorem regularFineGridBoundaryGraph_isCycles {mesh : ℝ} {region : Set Plane} :
    (fineGridBoundaryGraph (regularFineGridCellsMeeting mesh region)).IsCycles :=
  fineGridBoundaryGraph_isCycles regularFineGridCellsMeeting_not_fourWayBoundary

theorem fineGridBoundaryGraph_exists_component_cycle {cells : Set SquareGridIndex}
    (cells_finite : cells.Finite)
    (no_four_way : ∀ vertex, ¬FineGridFourWayBoundary cells vertex)
    (component : (fineGridBoundaryGraph cells).ConnectedComponent)
    {vertex : FineGridBoundaryVertices cells} (vertex_mem : vertex ∈ component.supp) :
    ∃ cycle : (fineGridBoundaryGraph cells).Walk vertex vertex,
      cycle.IsCycle ∧ cycle.toSubgraph.verts = component.supp := by
  letI : Finite (FineGridBoundaryVertices cells) :=
    Set.finite_coe_iff.mpr (fineGridBoundaryVertices_finite cells_finite)
  have neighbor_nonempty : ((fineGridBoundaryGraph cells).neighborSet vertex).Nonempty := by
    obtain ⟨direction, direction_mem⟩ := vertex.property
    let directionSubtype :
        {direction // direction ∈ fineGridBoundaryDirections cells vertex} :=
      ⟨direction, direction_mem⟩
    exact ⟨fineGridBoundaryNeighbor vertex directionSubtype,
      fineGridBoundaryGraph_adj_iff.mpr ⟨directionSubtype, rfl⟩⟩
  exact SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (fineGridBoundaryGraph_isCycles no_four_way) vertex_mem neighbor_nonempty

theorem regularFineGridBoundaryGraph_exists_component_cycle
    {mesh : ℝ} (mesh_pos : 0 < mesh) {region : Set Plane}
    (region_isBounded : Bornology.IsBounded region)
    (component :
      (fineGridBoundaryGraph (regularFineGridCellsMeeting mesh region)).ConnectedComponent)
    {vertex : FineGridBoundaryVertices (regularFineGridCellsMeeting mesh region)}
    (vertex_mem : vertex ∈ component.supp) :
    ∃ cycle :
        (fineGridBoundaryGraph (regularFineGridCellsMeeting mesh region)).Walk vertex vertex,
      cycle.IsCycle ∧ cycle.toSubgraph.verts = component.supp :=
  fineGridBoundaryGraph_exists_component_cycle
    (regularFineGridCellsMeeting_finite mesh_pos region_isBounded)
    regularFineGridCellsMeeting_not_fourWayBoundary component vertex_mem

structure FineGridLeftmostCellData (cells : Set SquareGridIndex) where
  cell : SquareGridIndex
  cell_mem : cell ∈ cells
  leftmost : ∀ other ∈ cells, cell 0 ≤ other 0

theorem exists_fineGridLeftmostCellData {cells : Set SquareGridIndex}
    (cells_finite : cells.Finite) (cells_nonempty : cells.Nonempty) :
    Nonempty (FineGridLeftmostCellData cells) := by
  obtain ⟨cell, cell_mem, leftmost⟩ :=
    Set.exists_min_image cells (fun index => index 0) cells_finite cells_nonempty
  exact ⟨{ cell := cell, cell_mem := cell_mem, leftmost := leftmost }⟩

def fineGridWestCell (cell : SquareGridIndex) : SquareGridIndex :=
  ![cell 0 - 1, cell 1]

def fineGridLowerLeftVertex (cell : SquareGridIndex) : SquareGridIndex :=
  ![cell 0, cell 1]

theorem FineGridLeftmostCellData.west_not_mem {cells : Set SquareGridIndex}
    (data : FineGridLeftmostCellData cells) : fineGridWestCell data.cell ∉ cells := by
  intro west_mem
  have := data.leftmost (fineGridWestCell data.cell) west_mem
  simp [fineGridWestCell] at this

theorem fineGridNorthwest_lowerLeft (cell : SquareGridIndex) :
    fineGridNorthwest (fineGridLowerLeftVertex cell) = fineGridWestCell cell := by
  funext coordinate
  fin_cases coordinate <;>
    simp [fineGridNorthwest, fineGridLowerLeftVertex, fineGridWestCell]

theorem fineGridNortheast_lowerLeft (cell : SquareGridIndex) :
    fineGridNortheast (fineGridLowerLeftVertex cell) = cell := by
  funext coordinate
  fin_cases coordinate <;> simp [fineGridNortheast, fineGridLowerLeftVertex]

theorem FineGridLeftmostCellData.north_boundary {cells : Set SquareGridIndex}
    (data : FineGridLeftmostCellData cells) :
    FineGridBoundaryDirection cells (fineGridLowerLeftVertex data.cell) .north := by
  rw [FineGridBoundaryDirection, FineGridTransition, fineGridNorthwest_lowerLeft,
    fineGridNortheast_lowerLeft]
  exact Or.inr ⟨data.west_not_mem, data.cell_mem⟩

noncomputable def FineGridLeftmostCellData.boundaryVertex {cells : Set SquareGridIndex}
    (data : FineGridLeftmostCellData cells) : FineGridBoundaryVertices cells :=
  ⟨fineGridLowerLeftVertex data.cell,
    ⟨FineGridDirection.north,
      mem_fineGridBoundaryDirections.mpr data.north_boundary⟩⟩

structure FineGridSelectedBoundaryCycleData (cells : Set SquareGridIndex) where
  leftmost : FineGridLeftmostCellData cells
  vertex : FineGridBoundaryVertices cells
  vertex_eq : vertex = leftmost.boundaryVertex
  component : (fineGridBoundaryGraph cells).ConnectedComponent
  component_eq : component = (fineGridBoundaryGraph cells).connectedComponentMk vertex
  cycle : (fineGridBoundaryGraph cells).Walk vertex vertex
  cycle_isCycle : cycle.IsCycle
  cycle_vertices : cycle.toSubgraph.verts = component.supp

theorem exists_fineGridSelectedBoundaryCycleData {cells : Set SquareGridIndex}
    (cells_finite : cells.Finite) (cells_nonempty : cells.Nonempty)
    (no_four_way : ∀ vertex, ¬FineGridFourWayBoundary cells vertex) :
    Nonempty (FineGridSelectedBoundaryCycleData cells) := by
  obtain ⟨leftmost⟩ := exists_fineGridLeftmostCellData cells_finite cells_nonempty
  let vertex := leftmost.boundaryVertex
  let component := (fineGridBoundaryGraph cells).connectedComponentMk vertex
  have vertex_mem : vertex ∈ component.supp := rfl
  obtain ⟨cycle, cycle_isCycle, cycle_vertices⟩ :=
    fineGridBoundaryGraph_exists_component_cycle cells_finite no_four_way component vertex_mem
  exact ⟨{
    leftmost := leftmost
    vertex := vertex
    vertex_eq := rfl
    component := component
    component_eq := rfl
    cycle := cycle
    cycle_isCycle := cycle_isCycle
    cycle_vertices := cycle_vertices }⟩

theorem regularFineGridCellsMeeting_nonempty {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_nonempty : region.Nonempty) :
    (regularFineGridCellsMeeting mesh region).Nonempty := by
  obtain ⟨point, point_mem⟩ := region_nonempty
  let parent := squareGridIndex mesh point
  have point_mem_cell := point_mem_squareGridCell mesh_pos point
  have parent_mem : parent ∈ squareGridCellsMeeting mesh region :=
    ⟨point, point_mem_cell, point_mem⟩
  exact ⟨regularFineGridIndex mesh parent point,
    mem_regularFineGridCellsMeeting_of_parent parent_mem
      (regularFineGridIndex_mem mesh_pos
        (squareGridCell_subset_interior_regularSquareGridCell mesh_pos parent point_mem_cell
          |> interior_subset))⟩

theorem exists_regularFineGridSelectedBoundaryCycleData
    {mesh : ℝ} (mesh_pos : 0 < mesh) {region : Set Plane}
    (region_isBounded : Bornology.IsBounded region) (region_nonempty : region.Nonempty) :
    Nonempty
      (FineGridSelectedBoundaryCycleData (regularFineGridCellsMeeting mesh region)) :=
  exists_fineGridSelectedBoundaryCycleData
    (regularFineGridCellsMeeting_finite mesh_pos region_isBounded)
    (regularFineGridCellsMeeting_nonempty mesh_pos region_nonempty)
    regularFineGridCellsMeeting_not_fourWayBoundary

end

end Submission
