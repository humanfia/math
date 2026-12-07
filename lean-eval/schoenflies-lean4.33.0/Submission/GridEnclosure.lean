import Submission.JordanTransfer

namespace Submission

noncomputable section

abbrev SquareGridIndex := Fin 2 → ℤ

def squareGridLower (mesh : ℝ) (index : SquareGridIndex) : Fin 2 → ℝ :=
  fun coordinate => mesh * (index coordinate : ℝ)

def squareGridUpper (mesh : ℝ) (index : SquareGridIndex) : Fin 2 → ℝ :=
  fun coordinate => mesh * ((index coordinate : ℝ) + 1)

def squareGridCell (mesh : ℝ) (index : SquareGridIndex) : Set Plane :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹'
    (Set.univ.pi fun coordinate => Set.Icc (squareGridLower mesh index coordinate)
      (squareGridUpper mesh index coordinate))

def squareGridIndex (mesh : ℝ) (point : Plane) : SquareGridIndex :=
  fun coordinate => ⌊point coordinate / mesh⌋

theorem mem_squareGridCell_iff {mesh : ℝ} {index : SquareGridIndex} {point : Plane} :
    point ∈ squareGridCell mesh index ↔
      ∀ coordinate, mesh * (index coordinate : ℝ) ≤ point coordinate ∧
        point coordinate ≤ mesh * ((index coordinate : ℝ) + 1) := by
  change (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) point ∈
      (Set.univ.pi fun coordinate => Set.Icc (squareGridLower mesh index coordinate)
        (squareGridUpper mesh index coordinate)) ↔ _
  rw [Set.mem_pi]
  simp only [Set.mem_univ, forall_const, Set.mem_Icc]
  rfl

theorem mem_interior_squareGridCell_iff
    {mesh : ℝ} {index : SquareGridIndex} {point : Plane} :
    point ∈ interior (squareGridCell mesh index) ↔
      ∀ coordinate, mesh * (index coordinate : ℝ) < point coordinate ∧
        point coordinate < mesh * ((index coordinate : ℝ) + 1) := by
  change point ∈ interior
      ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹'
        (Set.univ.pi fun coordinate => Set.Icc (squareGridLower mesh index coordinate)
          (squareGridUpper mesh index coordinate))) ↔ _
  rw [← (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).preimage_interior]
  change (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) point ∈ interior
      (Set.univ.pi fun coordinate => Set.Icc (squareGridLower mesh index coordinate)
        (squareGridUpper mesh index coordinate)) ↔ _
  rw [interior_pi_set Set.finite_univ]
  simp only [interior_Icc, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
  rfl

theorem point_mem_squareGridCell {mesh : ℝ} (mesh_pos : 0 < mesh) (point : Plane) :
    point ∈ squareGridCell mesh (squareGridIndex mesh point) := by
  rw [mem_squareGridCell_iff]
  intro coordinate
  constructor
  · have floor_le :
        (squareGridIndex mesh point coordinate : ℝ) ≤ point coordinate / mesh :=
      Int.floor_le _
    have := (le_div_iff₀ mesh_pos).mp floor_le
    simpa [mul_comm] using this
  · have lt_floor :
        point coordinate / mesh < (squareGridIndex mesh point coordinate : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have := (div_lt_iff₀ mesh_pos).mp lt_floor
    simpa [mul_comm] using this.le

theorem squareGridCell_isCompact (mesh : ℝ) (index : SquareGridIndex) :
    IsCompact (squareGridCell mesh index) := by
  apply (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage.mpr
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem squareGridCell_isConvex (mesh : ℝ) (index : SquareGridIndex) :
    Convex ℝ (squareGridCell mesh index) := by
  exact (convex_pi fun _ _ => convex_Icc _ _).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

theorem squareGridCell_nonempty {mesh : ℝ} (mesh_pos : 0 < mesh)
    (index : SquareGridIndex) : (squareGridCell mesh index).Nonempty := by
  let point : Plane := WithLp.toLp 2 (squareGridLower mesh index)
  refine ⟨point, ?_⟩
  rw [mem_squareGridCell_iff]
  intro coordinate
  dsimp [point, squareGridLower, squareGridUpper]
  exact ⟨le_rfl, by nlinarith⟩

theorem interior_squareGridCell_nonempty {mesh : ℝ} (mesh_pos : 0 < mesh)
    (index : SquareGridIndex) : (interior (squareGridCell mesh index)).Nonempty := by
  let point : Plane := WithLp.toLp 2 fun coordinate =>
    mesh * ((index coordinate : ℝ) + 1 / 2)
  refine ⟨point, ?_⟩
  rw [mem_interior_squareGridCell_iff]
  intro coordinate
  dsimp [point]
  constructor <;> nlinarith

theorem closure_interior_squareGridCell {mesh : ℝ} (mesh_pos : 0 < mesh)
    (index : SquareGridIndex) :
    closure (interior (squareGridCell mesh index)) = squareGridCell mesh index := by
  rw [(squareGridCell_isConvex mesh index).closure_interior_eq_closure_of_nonempty_interior
    (interior_squareGridCell_nonempty mesh_pos index)]
  exact (squareGridCell_isCompact mesh index).isClosed.closure_eq

theorem squareGridCell_index_eq_of_mem_interior_of_mem {mesh : ℝ} (mesh_pos : 0 < mesh)
    {first second : SquareGridIndex} {point : Plane}
    (point_mem_first : point ∈ interior (squareGridCell mesh first))
    (point_mem_second : point ∈ squareGridCell mesh second) :
    first = second := by
  rw [mem_interior_squareGridCell_iff] at point_mem_first
  rw [mem_squareGridCell_iff] at point_mem_second
  funext coordinate
  have first_bounds := point_mem_first coordinate
  have second_bounds := point_mem_second coordinate
  have second_lt_first_add_real :
      (second coordinate : ℝ) < (first coordinate : ℝ) + 1 := by
    nlinarith
  have first_lt_second_add_real :
      (first coordinate : ℝ) < (second coordinate : ℝ) + 1 := by
    nlinarith
  have second_lt_first_add : second coordinate < first coordinate + 1 := by
    exact_mod_cast second_lt_first_add_real
  have first_lt_second_add : first coordinate < second coordinate + 1 := by
    exact_mod_cast first_lt_second_add_real
  omega

theorem interior_squareGridCell_disjoint_cellUnion_of_not_mem
    {mesh : ℝ} (mesh_pos : 0 < mesh) {cells : Set SquareGridIndex}
    {cell : SquareGridIndex} (cell_not_mem : cell ∉ cells) :
    Disjoint (interior (squareGridCell mesh cell))
      (⋃ selected ∈ cells, squareGridCell mesh selected) := by
  rw [Set.disjoint_left]
  intro point point_mem_cell point_mem_union
  rw [Set.mem_iUnion] at point_mem_union
  obtain ⟨selected, point_mem_union⟩ := point_mem_union
  rw [Set.mem_iUnion] at point_mem_union
  obtain ⟨selected_mem, point_mem_selected⟩ := point_mem_union
  exact cell_not_mem
    (squareGridCell_index_eq_of_mem_interior_of_mem mesh_pos point_mem_cell
      point_mem_selected ▸ selected_mem)

theorem squareGridCell_isConnected {mesh : ℝ} (mesh_pos : 0 < mesh)
    (index : SquareGridIndex) : IsConnected (squareGridCell mesh index) :=
  (squareGridCell_isConvex mesh index).isConnected
    (squareGridCell_nonempty mesh_pos index)

theorem squareGridCell_dist_le {mesh : ℝ} (mesh_pos : 0 < mesh)
    {index : SquareGridIndex} {first second : Plane}
    (first_mem : first ∈ squareGridCell mesh index)
    (second_mem : second ∈ squareGridCell mesh index) :
    dist first second ≤ 2 * mesh := by
  rw [mem_squareGridCell_iff] at first_mem second_mem
  have coordinate_bound (coordinate : Fin 2) :
      |first coordinate - second coordinate| ≤ mesh := by
    rw [abs_le]
    constructor
    · have first_bounds := first_mem coordinate
      have second_bounds := second_mem coordinate
      dsimp at first_bounds second_bounds
      linarith
    · have first_bounds := first_mem coordinate
      have second_bounds := second_mem coordinate
      dsimp at first_bounds second_bounds
      linarith
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have sum_nonneg :
      0 ≤ ∑ coordinate : Fin 2, ‖(first - second) coordinate‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sum_le :
      ∑ coordinate : Fin 2, ‖(first - second) coordinate‖ ^ 2 ≤ 2 * mesh ^ 2 := by
    simp only [Fin.sum_univ_two]
    have bound_zero := coordinate_bound (0 : Fin 2)
    have bound_one := coordinate_bound (1 : Fin 2)
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    have square_zero : |first 0 - second 0| ^ 2 ≤ mesh ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) mesh_pos.le).mpr bound_zero
    have square_one : |first 1 - second 1| ^ 2 ≤ mesh ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) mesh_pos.le).mpr bound_one
    linarith
  have sqrt_sq := Real.sq_sqrt sum_nonneg
  have sqrt_nonneg :=
    Real.sqrt_nonneg (∑ coordinate : Fin 2, ‖(first - second) coordinate‖ ^ 2)
  nlinarith [sq_nonneg mesh]

def squareGridCellsMeeting (mesh : ℝ) (region : Set Plane) : Set SquareGridIndex :=
  {index | (squareGridCell mesh index ∩ region).Nonempty}

theorem squareGridCellsMeeting_finite {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_isBounded : Bornology.IsBounded region) :
    (squareGridCellsMeeting mesh region).Finite := by
  obtain ⟨radius, region_subset_ball⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp region_isBounded
  let lower : ℤ := ⌊-radius / mesh - 1⌋
  let upper : ℤ := ⌊radius / mesh⌋
  apply (Set.Finite.pi fun _ : Fin 2 => Set.finite_Icc lower upper).subset
  intro index index_mem
  rw [Set.mem_pi]
  intro coordinate _
  obtain ⟨point, point_mem_cell, point_mem_region⟩ := index_mem
  have point_norm_le : ‖point‖ ≤ radius := by
    have := region_subset_ball point_mem_region
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have point_coordinate_le : point coordinate ≤ radius :=
    (le_abs_self _).trans
      ((abs_planeCoordinate_le_norm point coordinate).trans point_norm_le)
  have neg_radius_le_coordinate : -radius ≤ point coordinate :=
    (neg_le_neg ((abs_planeCoordinate_le_norm point coordinate).trans point_norm_le)).trans
      (neg_abs_le (point coordinate))
  rw [mem_squareGridCell_iff] at point_mem_cell
  have lower_real : -radius / mesh - 1 ≤ (index coordinate : ℝ) := by
    have upper_cell := (point_mem_cell coordinate).2
    have divided : -radius / mesh ≤ (index coordinate : ℝ) + 1 := by
      rw [div_le_iff₀ mesh_pos]
      nlinarith
    linarith
  have upper_real : (index coordinate : ℝ) ≤ radius / mesh := by
    rw [le_div_iff₀ mesh_pos]
    have lower_cell := (point_mem_cell coordinate).1
    nlinarith
  exact ⟨Int.cast_le.mp ((Int.floor_le (-radius / mesh - 1)).trans lower_real),
    Int.le_floor.mpr upper_real⟩

def squareGridCover (mesh : ℝ) (region : Set Plane) : Set Plane :=
  ⋃ index ∈ squareGridCellsMeeting mesh region, squareGridCell mesh index

theorem subset_squareGridCover {mesh : ℝ} (mesh_pos : 0 < mesh) (region : Set Plane) :
    region ⊆ squareGridCover mesh region := by
  intro point point_mem
  have point_mem_cell := point_mem_squareGridCell mesh_pos point
  rw [squareGridCover, Set.mem_iUnion]
  refine ⟨squareGridIndex mesh point, ?_⟩
  rw [Set.mem_iUnion]
  exact ⟨⟨point, point_mem_cell, point_mem⟩, point_mem_cell⟩

theorem squareGridCover_subset_thickening {mesh : ℝ} (mesh_pos : 0 < mesh)
    (region : Set Plane) :
    squareGridCover mesh region ⊆ Metric.thickening (3 * mesh) region := by
  intro point point_mem
  rw [squareGridCover, Set.mem_iUnion] at point_mem
  obtain ⟨index, point_mem⟩ := point_mem
  rw [Set.mem_iUnion] at point_mem
  obtain ⟨index_meets, point_mem_cell⟩ := point_mem
  obtain ⟨regionPoint, regionPoint_mem_cell, regionPoint_mem⟩ := index_meets
  rw [Metric.mem_thickening_iff]
  exact ⟨regionPoint, regionPoint_mem,
    (squareGridCell_dist_le mesh_pos point_mem_cell regionPoint_mem_cell).trans_lt (by linarith)⟩

theorem squareGridCover_isCompact {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_isCompact : IsCompact region) :
    IsCompact (squareGridCover mesh region) := by
  rw [squareGridCover]
  exact (squareGridCellsMeeting_finite mesh_pos region_isCompact.isBounded).isCompact_biUnion
    fun index _ => squareGridCell_isCompact mesh index

theorem exists_compact_squareGridCover_subset_isOpen {compactSet region : Set Plane}
    (compactSet_isCompact : IsCompact compactSet) (region_isOpen : IsOpen region)
    (compactSet_subset : compactSet ⊆ region) :
    ∃ mesh > 0, compactSet ⊆ squareGridCover mesh compactSet ∧
      squareGridCover mesh compactSet ⊆ region ∧
        IsCompact (squareGridCover mesh compactSet) := by
  obtain ⟨buffer, buffer_pos, buffer_subset⟩ :=
    compactSet_isCompact.exists_thickening_subset_open region_isOpen compactSet_subset
  let mesh := buffer / 4
  have mesh_pos : 0 < mesh := by
    dsimp [mesh]
    positivity
  refine ⟨mesh, mesh_pos, subset_squareGridCover mesh_pos compactSet, ?_,
    squareGridCover_isCompact mesh_pos compactSet_isCompact⟩
  exact (squareGridCover_subset_thickening mesh_pos compactSet).trans
    ((Metric.thickening_mono (by dsimp [mesh]; linarith) compactSet).trans buffer_subset)

theorem squareGridCover_isConnected {mesh : ℝ} (mesh_pos : 0 < mesh)
    {region : Set Plane} (region_isConnected : IsConnected region) :
    IsConnected (squareGridCover mesh region) := by
  let meeting := squareGridCellsMeeting mesh region
  let AttachedCell := {index : SquareGridIndex // index ∈ meeting}
  have attachedCell_nonempty : Nonempty AttachedCell := by
    obtain ⟨point, point_mem⟩ := region_isConnected.nonempty
    let index := squareGridIndex mesh point
    have point_mem_cell := point_mem_squareGridCell mesh_pos point
    exact ⟨⟨index, ⟨point, point_mem_cell, point_mem⟩⟩⟩
  obtain ⟨corePoint, corePoint_mem⟩ := region_isConnected.nonempty
  let attached (index : AttachedCell) : Set Plane :=
    region ∪ squareGridCell mesh index
  have attached_isConnected (index : AttachedCell) : IsConnected (attached index) := by
    apply IsConnected.union
    · obtain ⟨point, point_mem_cell, point_mem_region⟩ := index.property
      exact ⟨point, point_mem_region, point_mem_cell⟩
    · exact region_isConnected
    · exact squareGridCell_isConnected mesh_pos index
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
  have attached_iUnion_eq : (⋃ index, attached index) = squareGridCover mesh region := by
    apply Set.Subset.antisymm
    · intro point point_mem
      rw [Set.mem_iUnion] at point_mem
      obtain ⟨index, point_mem | point_mem⟩ := point_mem
      · exact subset_squareGridCover mesh_pos region point_mem
      · rw [squareGridCover, Set.mem_iUnion]
        exact ⟨index, Set.mem_iUnion.mpr ⟨index.property, point_mem⟩⟩
    · intro point point_mem
      rw [squareGridCover, Set.mem_iUnion] at point_mem
      obtain ⟨index, point_mem⟩ := point_mem
      rw [Set.mem_iUnion] at point_mem
      obtain ⟨index_meeting, point_mem⟩ := point_mem
      rw [Set.mem_iUnion]
      exact ⟨⟨index, index_meeting⟩, Or.inr point_mem⟩
  rwa [attached_iUnion_eq] at attached_iUnion_isConnected

def squareGridCoordinateLower (mesh : ℝ) (point : Plane) (coordinate : Fin 2) : ℝ :=
  mesh * (squareGridIndex mesh point coordinate : ℝ)

def squareGridCoordinateUpper (mesh : ℝ) (point : Plane) (coordinate : Fin 2) : ℝ :=
  mesh * ((squareGridIndex mesh point coordinate : ℝ) + 1)

def squareGridLowerMargin (mesh : ℝ) (point : Plane) (coordinate : Fin 2) : ℝ :=
  if point coordinate = squareGridCoordinateLower mesh point coordinate then mesh
  else point coordinate - squareGridCoordinateLower mesh point coordinate

def squareGridUpperMargin (mesh : ℝ) (point : Plane) (coordinate : Fin 2) : ℝ :=
  squareGridCoordinateUpper mesh point coordinate - point coordinate

def squareGridStarRadius (mesh : ℝ) (point : Plane) : ℝ :=
  min (min (squareGridLowerMargin mesh point 0) (squareGridUpperMargin mesh point 0))
    (min (squareGridLowerMargin mesh point 1) (squareGridUpperMargin mesh point 1))

theorem squareGridCoordinateLower_le {mesh : ℝ} (mesh_pos : 0 < mesh)
    (point : Plane) (coordinate : Fin 2) :
    squareGridCoordinateLower mesh point coordinate ≤ point coordinate := by
  have floor_le :
      (squareGridIndex mesh point coordinate : ℝ) ≤ point coordinate / mesh :=
    Int.floor_le _
  have := (le_div_iff₀ mesh_pos).mp floor_le
  simpa [squareGridCoordinateLower, mul_comm] using this

theorem lt_squareGridCoordinateUpper {mesh : ℝ} (mesh_pos : 0 < mesh)
    (point : Plane) (coordinate : Fin 2) :
    point coordinate < squareGridCoordinateUpper mesh point coordinate := by
  have lt_floor :
      point coordinate / mesh < (squareGridIndex mesh point coordinate : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have := (div_lt_iff₀ mesh_pos).mp lt_floor
  simpa [squareGridCoordinateUpper, mul_comm] using this

theorem squareGridLowerMargin_pos {mesh : ℝ} (mesh_pos : 0 < mesh)
    (point : Plane) (coordinate : Fin 2) :
    0 < squareGridLowerMargin mesh point coordinate := by
  rw [squareGridLowerMargin]
  split_ifs with coordinate_eq
  · exact mesh_pos
  · exact sub_pos.mpr (lt_of_le_of_ne
      (squareGridCoordinateLower_le mesh_pos point coordinate) (Ne.symm coordinate_eq))

theorem squareGridUpperMargin_pos {mesh : ℝ} (mesh_pos : 0 < mesh)
    (point : Plane) (coordinate : Fin 2) :
    0 < squareGridUpperMargin mesh point coordinate :=
  sub_pos.mpr (lt_squareGridCoordinateUpper mesh_pos point coordinate)

theorem squareGridStarRadius_pos {mesh : ℝ} (mesh_pos : 0 < mesh) (point : Plane) :
    0 < squareGridStarRadius mesh point := by
  simp only [squareGridStarRadius, lt_min_iff]
  exact ⟨⟨squareGridLowerMargin_pos mesh_pos point 0,
    squareGridUpperMargin_pos mesh_pos point 0⟩,
    ⟨squareGridLowerMargin_pos mesh_pos point 1,
      squareGridUpperMargin_pos mesh_pos point 1⟩⟩

def squareGridNeighborIndex (mesh : ℝ) (center point : Plane) : SquareGridIndex :=
  fun coordinate =>
    if point coordinate < squareGridCoordinateLower mesh center coordinate then
      squareGridIndex mesh center coordinate - 1
    else squareGridIndex mesh center coordinate

theorem squareGridStarRadius_le_lower (mesh : ℝ) (point : Plane) (coordinate : Fin 2) :
    squareGridStarRadius mesh point ≤ squareGridLowerMargin mesh point coordinate := by
  fin_cases coordinate <;> simp [squareGridStarRadius]

theorem squareGridStarRadius_le_upper (mesh : ℝ) (point : Plane) (coordinate : Fin 2) :
    squareGridStarRadius mesh point ≤ squareGridUpperMargin mesh point coordinate := by
  fin_cases coordinate <;> simp [squareGridStarRadius]

theorem mem_squareGridNeighborCell {mesh : ℝ} (mesh_pos : 0 < mesh)
    (center point : Plane)
    (point_mem : point ∈ Metric.ball center (squareGridStarRadius mesh center)) :
    center ∈ squareGridCell mesh (squareGridNeighborIndex mesh center point) ∧
      point ∈ squareGridCell mesh (squareGridNeighborIndex mesh center point) := by
  have dist_lt : dist point center < squareGridStarRadius mesh center := by
    simpa [Metric.mem_ball] using point_mem
  have coordinate_abs_lt (coordinate : Fin 2) :
      |point coordinate - center coordinate| < squareGridStarRadius mesh center := by
    have coordinate_le_norm := abs_planeCoordinate_le_norm (point - center) coordinate
    simp only [PiLp.sub_apply] at coordinate_le_norm
    exact coordinate_le_norm.trans_lt (by simpa [dist_eq_norm] using dist_lt)
  constructor <;> rw [mem_squareGridCell_iff] <;> intro coordinate
  · dsimp [squareGridNeighborIndex]
    split_ifs with point_left
    · have center_lower := squareGridCoordinateLower_le mesh_pos center coordinate
      have radius_le := squareGridStarRadius_le_lower mesh center coordinate
      have coordinate_diff := coordinate_abs_lt coordinate
      have diff_bounds := abs_lt.mp coordinate_diff
      have center_eq : center coordinate = squareGridCoordinateLower mesh center coordinate := by
        by_contra center_ne
        rw [squareGridLowerMargin, if_neg center_ne] at radius_le
        have point_gt : squareGridCoordinateLower mesh center coordinate < point coordinate := by
          linarith
        exact (not_lt_of_ge point_left.le point_gt).elim
      constructor
      · push_cast
        dsimp [squareGridCoordinateLower] at center_eq
        rw [center_eq]
        nlinarith
      · push_cast
        dsimp [squareGridCoordinateLower] at center_eq
        rw [center_eq]
        ring_nf
        exact le_refl (mesh * (squareGridIndex mesh center coordinate : ℝ))
    · have center_lower := squareGridCoordinateLower_le mesh_pos center coordinate
      have center_upper := (lt_squareGridCoordinateUpper mesh_pos center coordinate).le
      exact ⟨by simpa [squareGridCoordinateLower] using center_lower,
        by simpa [squareGridCoordinateUpper] using center_upper⟩
  · dsimp [squareGridNeighborIndex]
    split_ifs with point_left
    · have radius_le := squareGridStarRadius_le_lower mesh center coordinate
      have coordinate_diff := coordinate_abs_lt coordinate
      have diff_bounds := abs_lt.mp coordinate_diff
      have center_eq : center coordinate = squareGridCoordinateLower mesh center coordinate := by
        by_contra center_ne
        rw [squareGridLowerMargin, if_neg center_ne] at radius_le
        have point_gt : squareGridCoordinateLower mesh center coordinate < point coordinate := by
          linarith
        exact (not_lt_of_ge point_left.le point_gt).elim
      rw [squareGridLowerMargin, if_pos center_eq] at radius_le
      constructor
      · push_cast
        dsimp [squareGridCoordinateLower] at center_eq
        nlinarith
      · have upper_eq :
            mesh * (((squareGridIndex mesh center coordinate - 1 : ℤ) : ℝ) + 1) =
              squareGridCoordinateLower mesh center coordinate := by
          push_cast
          simp [squareGridCoordinateLower]
        rw [upper_eq]
        exact point_left.le
    · have radius_le := squareGridStarRadius_le_upper mesh center coordinate
      have coordinate_diff := coordinate_abs_lt coordinate
      have diff_bounds := abs_lt.mp coordinate_diff
      exact ⟨le_of_not_gt point_left, by
        rw [squareGridUpperMargin] at radius_le
        dsimp [squareGridCoordinateUpper] at radius_le
        linarith⟩

theorem subset_interior_squareGridCover {mesh : ℝ} (mesh_pos : 0 < mesh)
    (region : Set Plane) : region ⊆ interior (squareGridCover mesh region) := by
  intro center center_mem
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨squareGridStarRadius mesh center, squareGridStarRadius_pos mesh_pos center, ?_⟩
  intro point point_mem
  obtain ⟨center_mem_cell, point_mem_cell⟩ :=
    mem_squareGridNeighborCell mesh_pos center point point_mem
  rw [squareGridCover, Set.mem_iUnion]
  refine ⟨squareGridNeighborIndex mesh center point, ?_⟩
  rw [Set.mem_iUnion]
  exact ⟨⟨center, center_mem_cell, center_mem⟩, point_mem_cell⟩

structure SquareGridNeighborhoodData (compactSet region : Set Plane) where
  mesh : ℝ
  mesh_pos : 0 < mesh
  compactSet_subset_interior : compactSet ⊆ interior (squareGridCover mesh compactSet)
  cover_subset_region : squareGridCover mesh compactSet ⊆ region
  cover_isCompact : IsCompact (squareGridCover mesh compactSet)
  cover_isConnected : IsConnected (squareGridCover mesh compactSet)

theorem exists_squareGridNeighborhoodData {compactSet region : Set Plane}
    (compactSet_isCompact : IsCompact compactSet)
    (compactSet_isConnected : IsConnected compactSet) (region_isOpen : IsOpen region)
    (compactSet_subset : compactSet ⊆ region) :
    Nonempty (SquareGridNeighborhoodData compactSet region) := by
  obtain ⟨mesh, mesh_pos, _, cover_subset, cover_isCompact⟩ :=
    exists_compact_squareGridCover_subset_isOpen compactSet_isCompact region_isOpen
      compactSet_subset
  exact ⟨{
    mesh := mesh
    mesh_pos := mesh_pos
    compactSet_subset_interior := subset_interior_squareGridCover mesh_pos compactSet
    cover_subset_region := cover_subset
    cover_isCompact := cover_isCompact
    cover_isConnected := squareGridCover_isConnected mesh_pos compactSet_isConnected }⟩

end

end Submission
