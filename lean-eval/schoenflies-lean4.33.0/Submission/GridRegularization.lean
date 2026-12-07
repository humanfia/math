import Submission.GridEnclosure

namespace Submission

noncomputable section

def regularSquareGridCell (mesh : ℝ) (index : SquareGridIndex) : Set Plane :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹'
    (Set.univ.pi fun coordinate =>
      Set.Icc (squareGridLower mesh index coordinate - mesh / 4)
        (squareGridUpper mesh index coordinate + mesh / 4))

theorem mem_regularSquareGridCell_iff
    {mesh : ℝ} {index : SquareGridIndex} {point : Plane} :
    point ∈ regularSquareGridCell mesh index ↔
      ∀ coordinate,
        mesh * (index coordinate : ℝ) - mesh / 4 ≤ point coordinate ∧
          point coordinate ≤ mesh * ((index coordinate : ℝ) + 1) + mesh / 4 := by
  change (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) point ∈
      (Set.univ.pi fun coordinate =>
        Set.Icc (squareGridLower mesh index coordinate - mesh / 4)
          (squareGridUpper mesh index coordinate + mesh / 4)) ↔ _
  rw [Set.mem_pi]
  simp only [Set.mem_univ, forall_const, Set.mem_Icc]
  rfl

theorem mem_interior_regularSquareGridCell_iff
    {mesh : ℝ} {index : SquareGridIndex} {point : Plane} :
    point ∈ interior (regularSquareGridCell mesh index) ↔
      ∀ coordinate,
        mesh * (index coordinate : ℝ) - mesh / 4 < point coordinate ∧
          point coordinate < mesh * ((index coordinate : ℝ) + 1) + mesh / 4 := by
  change point ∈ interior
      ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹'
        (Set.univ.pi fun coordinate =>
          Set.Icc (squareGridLower mesh index coordinate - mesh / 4)
            (squareGridUpper mesh index coordinate + mesh / 4))) ↔ _
  rw [← (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).preimage_interior]
  change (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) point ∈ interior
      (Set.univ.pi fun coordinate =>
        Set.Icc (squareGridLower mesh index coordinate - mesh / 4)
          (squareGridUpper mesh index coordinate + mesh / 4)) ↔ _
  rw [interior_pi_set Set.finite_univ]
  simp only [interior_Icc, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
  rfl

theorem squareGridCell_subset_interior_regularSquareGridCell
    {mesh : ℝ} (mesh_pos : 0 < mesh) (index : SquareGridIndex) :
    squareGridCell mesh index ⊆ interior (regularSquareGridCell mesh index) := by
  intro point point_mem
  rw [mem_squareGridCell_iff] at point_mem
  rw [mem_interior_regularSquareGridCell_iff]
  intro coordinate
  obtain ⟨point_lower, point_upper⟩ := point_mem coordinate
  constructor <;> dsimp [squareGridLower, squareGridUpper] <;> linarith

theorem regularSquareGridCell_interior_inter_of_cell_inter
    {mesh : ℝ} (mesh_pos : 0 < mesh) {first second : SquareGridIndex}
    (cell_inter : (squareGridCell mesh first ∩ squareGridCell mesh second).Nonempty) :
    (interior (regularSquareGridCell mesh first) ∩
      interior (regularSquareGridCell mesh second)).Nonempty := by
  obtain ⟨point, point_mem_first, point_mem_second⟩ := cell_inter
  exact ⟨point, squareGridCell_subset_interior_regularSquareGridCell mesh_pos first
    point_mem_first, squareGridCell_subset_interior_regularSquareGridCell mesh_pos second
      point_mem_second⟩

theorem regularSquareGridCell_isCompact (mesh : ℝ) (index : SquareGridIndex) :
    IsCompact (regularSquareGridCell mesh index) := by
  apply (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage.mpr
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem regularSquareGridCell_isConvex (mesh : ℝ) (index : SquareGridIndex) :
    Convex ℝ (regularSquareGridCell mesh index) := by
  exact (convex_pi fun _ _ => convex_Icc _ _).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

theorem regularSquareGridCell_isConnected {mesh : ℝ} (mesh_pos : 0 < mesh)
    (index : SquareGridIndex) : IsConnected (regularSquareGridCell mesh index) := by
  apply (regularSquareGridCell_isConvex mesh index).isConnected
  obtain ⟨point, point_mem⟩ := squareGridCell_nonempty mesh_pos index
  exact ⟨point, interior_subset
    (squareGridCell_subset_interior_regularSquareGridCell mesh_pos index point_mem)⟩

theorem interior_regularSquareGridCell_isConnected {mesh : ℝ} (mesh_pos : 0 < mesh)
    (index : SquareGridIndex) : IsConnected (interior (regularSquareGridCell mesh index)) := by
  apply (regularSquareGridCell_isConvex mesh index).interior.isConnected
  obtain ⟨point, point_mem⟩ := squareGridCell_nonempty mesh_pos index
  exact ⟨point, squareGridCell_subset_interior_regularSquareGridCell mesh_pos index point_mem⟩

theorem closure_interior_regularSquareGridCell {mesh : ℝ} (mesh_pos : 0 < mesh)
    (index : SquareGridIndex) :
    closure (interior (regularSquareGridCell mesh index)) = regularSquareGridCell mesh index := by
  rw [(regularSquareGridCell_isConvex mesh index).closure_interior_eq_closure_of_nonempty_interior
    (interior_regularSquareGridCell_isConnected mesh_pos index).nonempty]
  exact (regularSquareGridCell_isCompact mesh index).isClosed.closure_eq

def regularFineGridIndices (index : SquareGridIndex) : Set SquareGridIndex :=
  Set.univ.pi fun coordinate => Set.Icc (4 * index coordinate - 1) (4 * index coordinate + 4)

theorem regularFineGridIndices_finite (index : SquareGridIndex) :
    (regularFineGridIndices index).Finite :=
  Set.Finite.pi fun _ => Set.finite_Icc _ _

def regularFineGridIndex (mesh : ℝ) (index : SquareGridIndex) (point : Plane) :
    SquareGridIndex :=
  fun coordinate =>
    min (squareGridIndex (mesh / 4) point coordinate) (4 * index coordinate + 4)

theorem regularFineGridIndex_mem {mesh : ℝ} (mesh_pos : 0 < mesh)
    {index : SquareGridIndex} {point : Plane}
    (point_mem : point ∈ regularSquareGridCell mesh index) :
    regularFineGridIndex mesh index point ∈ regularFineGridIndices index := by
  rw [mem_regularSquareGridCell_iff] at point_mem
  rw [regularFineGridIndices, Set.mem_pi]
  intro coordinate _
  have fine_mesh_pos : 0 < mesh / 4 := by positivity
  have lower_le_floor :
      4 * index coordinate - 1 ≤ squareGridIndex (mesh / 4) point coordinate := by
    apply Int.le_floor.mpr
    rw [le_div_iff₀ fine_mesh_pos]
    have point_lower := (point_mem coordinate).1
    push_cast
    nlinarith
  have lower_le_upper : 4 * index coordinate - 1 ≤ 4 * index coordinate + 4 := by
    omega
  exact ⟨le_min lower_le_floor lower_le_upper, min_le_right _ _⟩

theorem point_mem_regularFineGridCell {mesh : ℝ} (mesh_pos : 0 < mesh)
    {index : SquareGridIndex} {point : Plane}
    (point_mem : point ∈ regularSquareGridCell mesh index) :
    point ∈ squareGridCell (mesh / 4) (regularFineGridIndex mesh index point) := by
  rw [mem_regularSquareGridCell_iff] at point_mem
  rw [mem_squareGridCell_iff]
  intro coordinate
  have fine_mesh_pos : 0 < mesh / 4 := by positivity
  constructor
  · have index_le_floor :
        regularFineGridIndex mesh index point coordinate ≤
          squareGridIndex (mesh / 4) point coordinate :=
      min_le_left _ _
    have cast_index_le_floor :
        (regularFineGridIndex mesh index point coordinate : ℝ) ≤
          (squareGridIndex (mesh / 4) point coordinate : ℝ) := by
      exact_mod_cast index_le_floor
    have index_le_ratio :
        (regularFineGridIndex mesh index point coordinate : ℝ) ≤
          point coordinate / (mesh / 4) :=
      cast_index_le_floor.trans (Int.floor_le _)
    have := (le_div_iff₀ fine_mesh_pos).mp index_le_ratio
    simpa [mul_comm] using this
  · by_cases floor_le :
        squareGridIndex (mesh / 4) point coordinate ≤ 4 * index coordinate + 4
    · have index_eq :
          regularFineGridIndex mesh index point coordinate =
            squareGridIndex (mesh / 4) point coordinate := by
        exact min_eq_left floor_le
      have ratio_lt_floor_add_one :
          point coordinate / (mesh / 4) <
            (squareGridIndex (mesh / 4) point coordinate : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have := (div_lt_iff₀ fine_mesh_pos).mp ratio_lt_floor_add_one
      rw [index_eq]
      simpa [mul_comm] using this.le
    · have upper_le_floor :
          4 * index coordinate + 4 ≤ squareGridIndex (mesh / 4) point coordinate :=
        le_of_lt (lt_of_not_ge floor_le)
      have index_eq :
          regularFineGridIndex mesh index point coordinate = 4 * index coordinate + 4 := by
        exact min_eq_right upper_le_floor
      have point_upper := (point_mem coordinate).2
      rw [index_eq]
      push_cast
      nlinarith

theorem squareGridCell_subset_regularSquareGridCell_of_mem_regularFineGridIndices
    {mesh : ℝ} (mesh_pos : 0 < mesh) {index fineIndex : SquareGridIndex}
    (fineIndex_mem : fineIndex ∈ regularFineGridIndices index) :
    squareGridCell (mesh / 4) fineIndex ⊆ regularSquareGridCell mesh index := by
  intro point point_mem
  rw [regularFineGridIndices, Set.mem_pi] at fineIndex_mem
  rw [mem_squareGridCell_iff] at point_mem
  rw [mem_regularSquareGridCell_iff]
  intro coordinate
  have fine_mesh_pos : 0 < mesh / 4 := by positivity
  have fineIndex_bounds := fineIndex_mem coordinate (Set.mem_univ coordinate)
  have point_bounds := point_mem coordinate
  constructor
  · have scaled_lower :
        mesh / 4 * (4 * index coordinate - 1 : ℤ) ≤
          mesh / 4 * fineIndex coordinate := by
      gcongr
      exact_mod_cast fineIndex_bounds.1
    push_cast at scaled_lower
    nlinarith
  · have scaled_upper :
        mesh / 4 * ((fineIndex coordinate : ℝ) + 1) ≤
          mesh / 4 * ((4 * index coordinate + 4 : ℤ) + 1) := by
      gcongr
      exact_mod_cast fineIndex_bounds.2
    push_cast at scaled_upper
    nlinarith

theorem regularSquareGridCell_eq_fineGridUnion {mesh : ℝ} (mesh_pos : 0 < mesh)
    (index : SquareGridIndex) :
    regularSquareGridCell mesh index =
      ⋃ fineIndex ∈ regularFineGridIndices index, squareGridCell (mesh / 4) fineIndex := by
  apply Set.Subset.antisymm
  · intro point point_mem
    rw [Set.mem_iUnion]
    refine ⟨regularFineGridIndex mesh index point, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact regularFineGridIndex_mem mesh_pos point_mem
    · exact point_mem_regularFineGridCell mesh_pos point_mem
  · intro point point_mem
    rw [Set.mem_iUnion] at point_mem
    obtain ⟨fineIndex, point_mem⟩ := point_mem
    rw [Set.mem_iUnion] at point_mem
    exact squareGridCell_subset_regularSquareGridCell_of_mem_regularFineGridIndices mesh_pos
      point_mem.1 point_mem.2

def regularFineGridCellsMeeting (mesh : ℝ) (region : Set Plane) : Set SquareGridIndex :=
  ⋃ index ∈ squareGridCellsMeeting mesh region, regularFineGridIndices index

theorem regularFineGridCellsMeeting_finite {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_isBounded : Bornology.IsBounded region) :
    (regularFineGridCellsMeeting mesh region).Finite := by
  rw [regularFineGridCellsMeeting]
  exact (squareGridCellsMeeting_finite mesh_pos region_isBounded).biUnion
    fun index _ => regularFineGridIndices_finite index

def regularFineGridCover (mesh : ℝ) (region : Set Plane) : Set Plane :=
  ⋃ fineIndex ∈ regularFineGridCellsMeeting mesh region,
    squareGridCell (mesh / 4) fineIndex

def regularSquareGridCover (mesh : ℝ) (region : Set Plane) : Set Plane :=
  ⋃ index ∈ squareGridCellsMeeting mesh region, regularSquareGridCell mesh index

def regularSquareGridInteriorCover (mesh : ℝ) (region : Set Plane) : Set Plane :=
  ⋃ index ∈ squareGridCellsMeeting mesh region, interior (regularSquareGridCell mesh index)

theorem regularSquareGridCover_eq_fineGridCover {mesh : ℝ} (mesh_pos : 0 < mesh)
    (region : Set Plane) :
    regularSquareGridCover mesh region = regularFineGridCover mesh region := by
  rw [regularSquareGridCover, regularFineGridCover, regularFineGridCellsMeeting]
  simp_rw [regularSquareGridCell_eq_fineGridUnion mesh_pos]
  ext point
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨index, index_meets, fineIndex, fineIndex_mem, point_mem⟩
    exact ⟨fineIndex, ⟨index, index_meets, fineIndex_mem⟩, point_mem⟩
  · rintro ⟨fineIndex, ⟨index, index_meets, fineIndex_mem⟩, point_mem⟩
    exact ⟨index, index_meets, fineIndex, fineIndex_mem, point_mem⟩

theorem subset_regularSquareGridCover {mesh : ℝ} (mesh_pos : 0 < mesh)
    (region : Set Plane) : region ⊆ regularSquareGridCover mesh region := by
  intro point point_mem
  let index := squareGridIndex mesh point
  have point_mem_cell := point_mem_squareGridCell mesh_pos point
  have index_meets : index ∈ squareGridCellsMeeting mesh region :=
    ⟨point, point_mem_cell, point_mem⟩
  rw [regularSquareGridCover, Set.mem_iUnion]
  exact ⟨index, Set.mem_iUnion.mpr ⟨index_meets,
    interior_subset (squareGridCell_subset_interior_regularSquareGridCell mesh_pos index
      point_mem_cell)⟩⟩

theorem subset_interior_regularSquareGridCover {mesh : ℝ} (mesh_pos : 0 < mesh)
    (region : Set Plane) : region ⊆ interior (regularSquareGridCover mesh region) := by
  intro point point_mem
  let index := squareGridIndex mesh point
  have point_mem_cell := point_mem_squareGridCell mesh_pos point
  have index_meets : index ∈ squareGridCellsMeeting mesh region :=
    ⟨point, point_mem_cell, point_mem⟩
  apply interior_mono (show regularSquareGridCell mesh index ⊆
    regularSquareGridCover mesh region by
      intro cellPoint cellPoint_mem
      rw [regularSquareGridCover, Set.mem_iUnion]
      exact ⟨index, Set.mem_iUnion.mpr ⟨index_meets, cellPoint_mem⟩⟩)
  exact squareGridCell_subset_interior_regularSquareGridCell mesh_pos index point_mem_cell

theorem subset_regularSquareGridInteriorCover {mesh : ℝ} (mesh_pos : 0 < mesh)
    (region : Set Plane) : region ⊆ regularSquareGridInteriorCover mesh region := by
  intro point point_mem
  let index := squareGridIndex mesh point
  have point_mem_cell := point_mem_squareGridCell mesh_pos point
  have index_meets : index ∈ squareGridCellsMeeting mesh region :=
    ⟨point, point_mem_cell, point_mem⟩
  rw [regularSquareGridInteriorCover, Set.mem_iUnion]
  exact ⟨index, Set.mem_iUnion.mpr ⟨index_meets,
    squareGridCell_subset_interior_regularSquareGridCell mesh_pos index point_mem_cell⟩⟩

theorem regularSquareGridCell_dist_cell_le {mesh : ℝ} (mesh_pos : 0 < mesh)
    {index : SquareGridIndex} {point cellPoint : Plane}
    (point_mem : point ∈ regularSquareGridCell mesh index)
    (cellPoint_mem : cellPoint ∈ squareGridCell mesh index) :
    dist point cellPoint ≤ 3 * mesh := by
  rw [mem_regularSquareGridCell_iff] at point_mem
  rw [mem_squareGridCell_iff] at cellPoint_mem
  have coordinate_bound (coordinate : Fin 2) :
      |point coordinate - cellPoint coordinate| ≤ 2 * mesh := by
    rw [abs_le]
    have point_bounds := point_mem coordinate
    have cellPoint_bounds := cellPoint_mem coordinate
    constructor <;> dsimp at point_bounds cellPoint_bounds ⊢ <;> linarith
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have sum_nonneg :
      0 ≤ ∑ coordinate : Fin 2, ‖(point - cellPoint) coordinate‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sum_le :
      ∑ coordinate : Fin 2, ‖(point - cellPoint) coordinate‖ ^ 2 ≤
        8 * mesh ^ 2 := by
    simp only [Fin.sum_univ_two]
    have bound_zero := coordinate_bound (0 : Fin 2)
    have bound_one := coordinate_bound (1 : Fin 2)
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    have square_zero : |point 0 - cellPoint 0| ^ 2 ≤ (2 * mesh) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) mesh_pos.le)).mpr bound_zero
    have square_one : |point 1 - cellPoint 1| ^ 2 ≤ (2 * mesh) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) mesh_pos.le)).mpr bound_one
    nlinarith
  have sqrt_sq := Real.sq_sqrt sum_nonneg
  have sqrt_nonneg :=
    Real.sqrt_nonneg (∑ coordinate : Fin 2, ‖(point - cellPoint) coordinate‖ ^ 2)
  nlinarith [sq_nonneg mesh]

theorem regularSquareGridCover_subset_thickening {mesh : ℝ} (mesh_pos : 0 < mesh)
    (region : Set Plane) :
    regularSquareGridCover mesh region ⊆ Metric.thickening (4 * mesh) region := by
  intro point point_mem
  rw [regularSquareGridCover, Set.mem_iUnion] at point_mem
  obtain ⟨index, point_mem⟩ := point_mem
  rw [Set.mem_iUnion] at point_mem
  obtain ⟨index_meets, point_mem_cell⟩ := point_mem
  obtain ⟨regionPoint, regionPoint_mem_cell, regionPoint_mem⟩ := index_meets
  rw [Metric.mem_thickening_iff]
  exact ⟨regionPoint, regionPoint_mem,
    (regularSquareGridCell_dist_cell_le mesh_pos point_mem_cell regionPoint_mem_cell).trans_lt
      (by linarith)⟩

theorem regularSquareGridCover_isCompact {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_isCompact : IsCompact region) :
    IsCompact (regularSquareGridCover mesh region) := by
  rw [regularSquareGridCover]
  exact (squareGridCellsMeeting_finite mesh_pos region_isCompact.isBounded).isCompact_biUnion
    fun index _ => regularSquareGridCell_isCompact mesh index

theorem regularSquareGridCover_isConnected {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_isConnected : IsConnected region) :
    IsConnected (regularSquareGridCover mesh region) := by
  let meeting := squareGridCellsMeeting mesh region
  let AttachedCell := {index : SquareGridIndex // index ∈ meeting}
  have attachedCell_nonempty : Nonempty AttachedCell := by
    obtain ⟨point, point_mem⟩ := region_isConnected.nonempty
    let index := squareGridIndex mesh point
    have point_mem_cell := point_mem_squareGridCell mesh_pos point
    exact ⟨⟨index, ⟨point, point_mem_cell, point_mem⟩⟩⟩
  obtain ⟨corePoint, corePoint_mem⟩ := region_isConnected.nonempty
  let attached (index : AttachedCell) : Set Plane :=
    region ∪ regularSquareGridCell mesh index
  have attached_isConnected (index : AttachedCell) : IsConnected (attached index) := by
    apply IsConnected.union
    · obtain ⟨point, point_mem_cell, point_mem_region⟩ := index.property
      exact ⟨point, point_mem_region,
        interior_subset (squareGridCell_subset_interior_regularSquareGridCell mesh_pos index
          point_mem_cell)⟩
    · exact region_isConnected
    · exact regularSquareGridCell_isConnected mesh_pos index
  have attached_iUnion_isPreconnected : IsPreconnected (⋃ index, attached index) := by
    apply isPreconnected_iUnion
    · refine ⟨corePoint, ?_⟩
      rw [Set.mem_iInter]
      exact fun _ => Or.inl corePoint_mem
    · exact fun index => (attached_isConnected index).isPreconnected
  have attached_iUnion_nonempty : (⋃ index, attached index).Nonempty := by
    let index : AttachedCell := Classical.choice attachedCell_nonempty
    exact ⟨corePoint, Set.mem_iUnion.mpr ⟨index, Or.inl corePoint_mem⟩⟩
  have attached_iUnion_isConnected : IsConnected (⋃ index, attached index) :=
    ⟨attached_iUnion_nonempty, attached_iUnion_isPreconnected⟩
  have attached_iUnion_eq :
      (⋃ index, attached index) = regularSquareGridCover mesh region := by
    apply Set.Subset.antisymm
    · intro point point_mem
      rw [Set.mem_iUnion] at point_mem
      obtain ⟨index, point_mem | point_mem⟩ := point_mem
      · exact subset_regularSquareGridCover mesh_pos region point_mem
      · rw [regularSquareGridCover, Set.mem_iUnion]
        exact ⟨index, Set.mem_iUnion.mpr ⟨index.property, point_mem⟩⟩
    · intro point point_mem
      rw [regularSquareGridCover, Set.mem_iUnion] at point_mem
      obtain ⟨index, point_mem⟩ := point_mem
      rw [Set.mem_iUnion] at point_mem
      obtain ⟨index_meeting, point_mem⟩ := point_mem
      rw [Set.mem_iUnion]
      exact ⟨⟨index, index_meeting⟩, Or.inr point_mem⟩
  rwa [attached_iUnion_eq] at attached_iUnion_isConnected

theorem regularSquareGridInteriorCover_isConnected {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_isConnected : IsConnected region) :
    IsConnected (regularSquareGridInteriorCover mesh region) := by
  let meeting := squareGridCellsMeeting mesh region
  let AttachedCell := {index : SquareGridIndex // index ∈ meeting}
  have attachedCell_nonempty : Nonempty AttachedCell := by
    obtain ⟨point, point_mem⟩ := region_isConnected.nonempty
    let index := squareGridIndex mesh point
    have point_mem_cell := point_mem_squareGridCell mesh_pos point
    exact ⟨⟨index, ⟨point, point_mem_cell, point_mem⟩⟩⟩
  obtain ⟨corePoint, corePoint_mem⟩ := region_isConnected.nonempty
  let attached (index : AttachedCell) : Set Plane :=
    region ∪ interior (regularSquareGridCell mesh index)
  have attached_isConnected (index : AttachedCell) : IsConnected (attached index) := by
    apply IsConnected.union
    · obtain ⟨point, point_mem_cell, point_mem_region⟩ := index.property
      exact ⟨point, point_mem_region,
        squareGridCell_subset_interior_regularSquareGridCell mesh_pos index point_mem_cell⟩
    · exact region_isConnected
    · exact interior_regularSquareGridCell_isConnected mesh_pos index
  have attached_iUnion_isPreconnected : IsPreconnected (⋃ index, attached index) := by
    apply isPreconnected_iUnion
    · refine ⟨corePoint, ?_⟩
      rw [Set.mem_iInter]
      exact fun _ => Or.inl corePoint_mem
    · exact fun index => (attached_isConnected index).isPreconnected
  have attached_iUnion_nonempty : (⋃ index, attached index).Nonempty := by
    let index : AttachedCell := Classical.choice attachedCell_nonempty
    exact ⟨corePoint, Set.mem_iUnion.mpr ⟨index, Or.inl corePoint_mem⟩⟩
  have attached_iUnion_isConnected : IsConnected (⋃ index, attached index) :=
    ⟨attached_iUnion_nonempty, attached_iUnion_isPreconnected⟩
  have attached_iUnion_eq :
      (⋃ index, attached index) = regularSquareGridInteriorCover mesh region := by
    apply Set.Subset.antisymm
    · intro point point_mem
      rw [Set.mem_iUnion] at point_mem
      obtain ⟨index, point_mem | point_mem⟩ := point_mem
      · exact subset_regularSquareGridInteriorCover mesh_pos region point_mem
      · rw [regularSquareGridInteriorCover, Set.mem_iUnion]
        exact ⟨index, Set.mem_iUnion.mpr ⟨index.property, point_mem⟩⟩
    · intro point point_mem
      rw [regularSquareGridInteriorCover, Set.mem_iUnion] at point_mem
      obtain ⟨index, point_mem⟩ := point_mem
      rw [Set.mem_iUnion] at point_mem
      obtain ⟨index_meeting, point_mem⟩ := point_mem
      rw [Set.mem_iUnion]
      exact ⟨⟨index, index_meeting⟩, Or.inr point_mem⟩
  rwa [attached_iUnion_eq] at attached_iUnion_isConnected

theorem regularSquareGridInteriorCover_subset_interior {mesh : ℝ} (region : Set Plane) :
    regularSquareGridInteriorCover mesh region ⊆
      interior (regularSquareGridCover mesh region) := by
  intro point point_mem
  rw [regularSquareGridInteriorCover, Set.mem_iUnion] at point_mem
  obtain ⟨index, point_mem⟩ := point_mem
  rw [Set.mem_iUnion] at point_mem
  obtain ⟨index_meeting, point_mem⟩ := point_mem
  exact interior_mono (show regularSquareGridCell mesh index ⊆
    regularSquareGridCover mesh region by
      intro cellPoint cellPoint_mem
      rw [regularSquareGridCover, Set.mem_iUnion]
      exact ⟨index, Set.mem_iUnion.mpr ⟨index_meeting, cellPoint_mem⟩⟩) point_mem

theorem regularSquareGridCover_subset_closure_interiorCover
    {mesh : ℝ} (mesh_pos : 0 < mesh) (region : Set Plane) :
    regularSquareGridCover mesh region ⊆
      closure (regularSquareGridInteriorCover mesh region) := by
  intro point point_mem
  rw [regularSquareGridCover, Set.mem_iUnion] at point_mem
  obtain ⟨index, point_mem⟩ := point_mem
  rw [Set.mem_iUnion] at point_mem
  obtain ⟨index_meeting, point_mem⟩ := point_mem
  have point_mem_closure : point ∈ closure (interior (regularSquareGridCell mesh index)) := by
    rw [closure_interior_regularSquareGridCell mesh_pos index]
    exact point_mem
  exact closure_mono (show interior (regularSquareGridCell mesh index) ⊆
    regularSquareGridInteriorCover mesh region by
      intro cellPoint cellPoint_mem
      rw [regularSquareGridInteriorCover, Set.mem_iUnion]
      exact ⟨index, Set.mem_iUnion.mpr ⟨index_meeting, cellPoint_mem⟩⟩) point_mem_closure

theorem interior_regularSquareGridCover_isConnected {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_isConnected : IsConnected region) :
    IsConnected (interior (regularSquareGridCover mesh region)) := by
  exact (regularSquareGridInteriorCover_isConnected mesh_pos region_isConnected).subset_closure
    (regularSquareGridInteriorCover_subset_interior region)
    (interior_subset.trans
      (regularSquareGridCover_subset_closure_interiorCover mesh_pos region))

theorem closure_interior_regularSquareGridCover {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_isCompact : IsCompact region) :
    closure (interior (regularSquareGridCover mesh region)) =
      regularSquareGridCover mesh region := by
  apply Set.Subset.antisymm
  · exact (regularSquareGridCover_isCompact mesh_pos region_isCompact).isClosed.closure_subset_iff.mpr
      interior_subset
  · exact (regularSquareGridCover_subset_closure_interiorCover mesh_pos region).trans
      (closure_mono (regularSquareGridInteriorCover_subset_interior region))

structure RegularSquareGridNeighborhoodData (compactSet region : Set Plane) where
  mesh : ℝ
  mesh_pos : 0 < mesh
  compactSet_subset_interior :
    compactSet ⊆ interior (regularSquareGridCover mesh compactSet)
  cover_subset_region : regularSquareGridCover mesh compactSet ⊆ region
  cover_isCompact : IsCompact (regularSquareGridCover mesh compactSet)
  cover_isConnected : IsConnected (regularSquareGridCover mesh compactSet)

theorem exists_regularSquareGridNeighborhoodData {compactSet region : Set Plane}
    (compactSet_isCompact : IsCompact compactSet)
    (compactSet_isConnected : IsConnected compactSet) (region_isOpen : IsOpen region)
    (compactSet_subset : compactSet ⊆ region) :
    Nonempty (RegularSquareGridNeighborhoodData compactSet region) := by
  obtain ⟨buffer, buffer_pos, buffer_subset⟩ :=
    compactSet_isCompact.exists_thickening_subset_open region_isOpen compactSet_subset
  let mesh := buffer / 5
  have mesh_pos : 0 < mesh := by
    dsimp [mesh]
    positivity
  exact ⟨{
    mesh := mesh
    mesh_pos := mesh_pos
    compactSet_subset_interior := subset_interior_regularSquareGridCover mesh_pos compactSet
    cover_subset_region :=
      (regularSquareGridCover_subset_thickening mesh_pos compactSet).trans
        ((Metric.thickening_mono (by dsimp [mesh]; linarith) compactSet).trans buffer_subset)
    cover_isCompact := regularSquareGridCover_isCompact mesh_pos compactSet_isCompact
    cover_isConnected := regularSquareGridCover_isConnected mesh_pos compactSet_isConnected }⟩

end

end Submission
