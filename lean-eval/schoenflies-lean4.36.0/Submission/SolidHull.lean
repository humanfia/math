import Submission.GridPolygon

namespace Submission

noncomputable section

theorem radialExterior_not_isBounded {radius : ℝ} (radius_pos : 0 < radius) :
    ¬Bornology.IsBounded (radialExterior radius) := by
  intro exterior_isBounded
  obtain ⟨bound, bound_spec⟩ :=
    (isBounded_iff_forall_norm_le.mp exterior_isBounded)
  let direction : Plane := EuclideanSpace.single (0 : Fin 2) 1
  have direction_norm : ‖direction‖ = 1 := by simp [direction]
  let scale : ℝ := |bound| + radius + 1
  have scale_pos : 0 < scale := by
    dsimp [scale]
    linarith [abs_nonneg bound]
  have scaled_norm : ‖scale • direction‖ = scale := by
    simp [norm_smul, direction_norm, Real.norm_eq_abs, abs_of_pos scale_pos]
  have scaled_mem : scale • direction ∈ radialExterior radius := by
    rw [radialExterior, Set.mem_setOf_eq, scaled_norm]
    dsimp [scale]
    linarith [abs_nonneg bound]
  have bounded := bound_spec (scale • direction) scaled_mem
  rw [scaled_norm] at bounded
  dsimp [scale] at bounded
  linarith [le_abs_self bound]

structure SolidHullData (seed : Set Plane) where
  radius : ℝ
  radius_pos : 0 < radius
  outsidePoint : Plane
  outsidePoint_mem : outsidePoint ∈ seedᶜ
  radial_subset :
    radialExterior radius ⊆ connectedComponentIn seedᶜ outsidePoint

namespace SolidHullData

def exterior {seed : Set Plane} (data : SolidHullData seed) : Set Plane :=
  connectedComponentIn seedᶜ data.outsidePoint

def hull {seed : Set Plane} (data : SolidHullData seed) : Set Plane :=
  data.exteriorᶜ

theorem exterior_subset {seed : Set Plane} (data : SolidHullData seed) :
    data.exterior ⊆ seedᶜ :=
  connectedComponentIn_subset seedᶜ data.outsidePoint

theorem seed_subset_hull {seed : Set Plane} (data : SolidHullData seed) :
    seed ⊆ data.hull := by
  exact Set.subset_compl_comm.mp data.exterior_subset

theorem outsidePoint_mem_exterior {seed : Set Plane} (data : SolidHullData seed) :
    data.outsidePoint ∈ data.exterior :=
  mem_connectedComponentIn data.outsidePoint_mem

theorem exterior_isConnected {seed : Set Plane} (data : SolidHullData seed) :
    IsConnected data.exterior :=
  isConnected_connectedComponentIn_iff.mpr data.outsidePoint_mem

theorem exterior_not_isBounded {seed : Set Plane} (data : SolidHullData seed) :
    ¬Bornology.IsBounded data.exterior := by
  intro exterior_isBounded
  exact radialExterior_not_isBounded data.radius_pos
    (exterior_isBounded.subset data.radial_subset)

theorem exterior_isOpen {seed : Set Plane} (data : SolidHullData seed)
    (seed_isClosed : IsClosed seed) : IsOpen data.exterior :=
  seed_isClosed.isOpen_compl.connectedComponentIn

theorem hull_isClosed {seed : Set Plane} (data : SolidHullData seed)
    (seed_isClosed : IsClosed seed) : IsClosed data.hull :=
  (data.exterior_isOpen seed_isClosed).isClosed_compl

theorem hull_isBounded {seed : Set Plane} (data : SolidHullData seed) :
    Bornology.IsBounded data.hull := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mpr
  refine ⟨data.radius, ?_⟩
  intro point point_mem
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra radius_lt
  have point_mem_radial : point ∈ radialExterior data.radius := le_of_not_ge radius_lt
  exact point_mem (data.radial_subset point_mem_radial)

theorem hull_isCompact {seed : Set Plane} (data : SolidHullData seed)
    (seed_isClosed : IsClosed seed) : IsCompact data.hull := by
  rw [← (data.hull_isClosed seed_isClosed).closure_eq]
  exact data.hull_isBounded.isCompact_closure

theorem connectedComponentIn_eq_exterior_of_not_isBounded {seed : Set Plane}
    (data : SolidHullData seed) {point : Plane}
    (component_not_isBounded :
      ¬Bornology.IsBounded (connectedComponentIn seedᶜ point)) :
    connectedComponentIn seedᶜ point = data.exterior := by
  have exists_far :
      ∃ farPoint ∈ connectedComponentIn seedᶜ point, data.radius ≤ ‖farPoint‖ := by
    by_contra no_far
    push Not at no_far
    apply component_not_isBounded
    exact isBounded_iff_forall_norm_le.mpr
      ⟨data.radius, fun farPoint farPoint_mem => (no_far farPoint farPoint_mem).le⟩
  obtain ⟨farPoint, farPoint_mem_component, farPoint_far⟩ := exists_far
  have farPoint_mem_exterior : farPoint ∈ data.exterior :=
    data.radial_subset farPoint_far
  exact (connectedComponentIn_eq farPoint_mem_component).trans
    (connectedComponentIn_eq farPoint_mem_exterior).symm

end SolidHullData

theorem frontier_connectedComponentIn_compl_subset {seed : Set Plane}
    (seed_isClosed : IsClosed seed) {point : Plane} (_point_mem : point ∈ seedᶜ) :
    frontier (connectedComponentIn seedᶜ point) ⊆ seed := by
  have complement_isOpen : IsOpen seedᶜ := seed_isClosed.isOpen_compl
  have component_isOpen (base : Plane) : IsOpen (connectedComponentIn seedᶜ base) :=
    complement_isOpen.connectedComponentIn
  intro frontierPoint frontierPoint_mem
  by_contra frontierPoint_not_mem
  have frontierPoint_mem_complement : frontierPoint ∈ seedᶜ := frontierPoint_not_mem
  have frontierPoint_not_mem_component :
      frontierPoint ∉ connectedComponentIn seedᶜ point := by
    intro frontierPoint_mem_component
    exact frontierPoint_mem.2 (mem_interior_iff_mem_nhds.mpr
      ((component_isOpen point).mem_nhds frontierPoint_mem_component))
  have frontierPoint_mem_own :
      frontierPoint ∈ connectedComponentIn seedᶜ frontierPoint :=
    mem_connectedComponentIn frontierPoint_mem_complement
  obtain ⟨nearPoint, nearPoint_mem_own, nearPoint_mem_component⟩ :=
    mem_closure_iff.mp frontierPoint_mem.1
      (connectedComponentIn seedᶜ frontierPoint)
      (component_isOpen frontierPoint) frontierPoint_mem_own
  have own_eq_near :
      connectedComponentIn seedᶜ frontierPoint = connectedComponentIn seedᶜ nearPoint :=
    connectedComponentIn_eq nearPoint_mem_own
  have component_eq_near :
      connectedComponentIn seedᶜ point = connectedComponentIn seedᶜ nearPoint :=
    connectedComponentIn_eq nearPoint_mem_component
  have own_eq_component :
      connectedComponentIn seedᶜ frontierPoint = connectedComponentIn seedᶜ point :=
    own_eq_near.trans component_eq_near.symm
  exact frontierPoint_not_mem_component (own_eq_component ▸ frontierPoint_mem_own)

theorem frontier_connectedComponentIn_compl_nonempty {seed : Set Plane}
    (seed_nonempty : seed.Nonempty) {point : Plane} (point_mem : point ∈ seedᶜ) :
    (frontier (connectedComponentIn seedᶜ point)).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨⟨point, mem_connectedComponentIn point_mem⟩, ?_⟩
  intro component_eq_univ
  obtain ⟨seedPoint, seedPoint_mem⟩ := seed_nonempty
  have seedPoint_mem_component : seedPoint ∈ connectedComponentIn seedᶜ point := by
    rw [component_eq_univ]
    trivial
  exact (connectedComponentIn_subset seedᶜ point seedPoint_mem_component) seedPoint_mem

namespace SolidHullData

abbrev HolePoint {seed : Set Plane} (data : SolidHullData seed) :=
  {point : Plane // point ∈ seedᶜ ∧ point ∉ data.exterior}

def holeComponent {seed : Set Plane} (data : SolidHullData seed)
    (point : data.HolePoint) : Set Plane :=
  connectedComponentIn seedᶜ point

def filledPiece {seed : Set Plane} (data : SolidHullData seed) :
    Option data.HolePoint → Set Plane
  | none => seed
  | some point => seed ∪ closure (data.holeComponent point)

theorem holeComponent_isConnected {seed : Set Plane} (data : SolidHullData seed)
    (point : data.HolePoint) : IsConnected (data.holeComponent point) :=
  isConnected_connectedComponentIn_iff.mpr point.property.1

theorem seed_inter_closure_holeComponent_nonempty {seed : Set Plane}
    (data : SolidHullData seed) (seed_isClosed : IsClosed seed)
    (seed_nonempty : seed.Nonempty) (point : data.HolePoint) :
    (seed ∩ closure (data.holeComponent point)).Nonempty := by
  obtain ⟨frontierPoint, frontierPoint_mem⟩ :=
    frontier_connectedComponentIn_compl_nonempty seed_nonempty point.property.1
  exact ⟨frontierPoint,
    frontier_connectedComponentIn_compl_subset seed_isClosed point.property.1
      frontierPoint_mem,
    frontier_subset_closure frontierPoint_mem⟩

theorem filledPiece_isConnected {seed : Set Plane} (data : SolidHullData seed)
    (seed_isClosed : IsClosed seed) (seed_isConnected : IsConnected seed)
    (piece : Option data.HolePoint) : IsConnected (data.filledPiece piece) := by
  cases piece with
  | none => exact seed_isConnected
  | some point =>
      exact IsConnected.union
        (data.seed_inter_closure_holeComponent_nonempty seed_isClosed
          seed_isConnected.nonempty point)
        seed_isConnected (data.holeComponent_isConnected point).closure

theorem holeComponent_subset_hull {seed : Set Plane} (data : SolidHullData seed)
    (point : data.HolePoint) : data.holeComponent point ⊆ data.hull := by
  intro componentPoint componentPoint_mem componentPoint_mem_exterior
  have component_eq_point :
      data.holeComponent point = connectedComponentIn seedᶜ componentPoint :=
    connectedComponentIn_eq componentPoint_mem
  have exterior_eq_point :
      data.exterior = connectedComponentIn seedᶜ componentPoint :=
    connectedComponentIn_eq componentPoint_mem_exterior
  have component_eq_exterior : data.holeComponent point = data.exterior :=
    component_eq_point.trans exterior_eq_point.symm
  have point_mem_component : (point : Plane) ∈ data.holeComponent point :=
    mem_connectedComponentIn point.property.1
  rw [component_eq_exterior] at point_mem_component
  exact point.property.2 point_mem_component

theorem closure_holeComponent_subset_hull {seed : Set Plane}
    (data : SolidHullData seed) (seed_isClosed : IsClosed seed)
    (point : data.HolePoint) : closure (data.holeComponent point) ⊆ data.hull :=
  closure_minimal (data.holeComponent_subset_hull point) (data.hull_isClosed seed_isClosed)

theorem filledPiece_subset_hull {seed : Set Plane} (data : SolidHullData seed)
    (seed_isClosed : IsClosed seed) (piece : Option data.HolePoint) :
    data.filledPiece piece ⊆ data.hull := by
  cases piece with
  | none => exact data.seed_subset_hull
  | some point =>
      exact Set.union_subset data.seed_subset_hull
        (data.closure_holeComponent_subset_hull seed_isClosed point)

theorem iUnion_filledPiece_eq_hull {seed : Set Plane} (data : SolidHullData seed)
    (seed_isClosed : IsClosed seed) : ⋃ piece, data.filledPiece piece = data.hull := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun piece => data.filledPiece_subset_hull seed_isClosed piece
  · intro hullPoint hullPoint_mem
    by_cases hullPoint_mem_seed : hullPoint ∈ seed
    · exact Set.mem_iUnion.mpr ⟨none, hullPoint_mem_seed⟩
    · have hullPoint_mem_complement : hullPoint ∈ seedᶜ := hullPoint_mem_seed
      have hullPoint_not_mem_exterior : hullPoint ∉ data.exterior := hullPoint_mem
      let holePoint : data.HolePoint :=
        ⟨hullPoint, hullPoint_mem_complement, hullPoint_not_mem_exterior⟩
      apply Set.mem_iUnion.mpr
      refine ⟨some holePoint, Or.inr ?_⟩
      exact subset_closure (mem_connectedComponentIn hullPoint_mem_complement)

theorem hull_isConnected {seed : Set Plane} (data : SolidHullData seed)
    (seed_isClosed : IsClosed seed) (seed_isConnected : IsConnected seed) :
    IsConnected data.hull := by
  have common_intersection : (⋂ piece, data.filledPiece piece).Nonempty := by
    obtain ⟨seedPoint, seedPoint_mem⟩ := seed_isConnected.nonempty
    refine ⟨seedPoint, ?_⟩
    rw [Set.mem_iInter]
    intro piece
    cases piece <;> simp [filledPiece, seedPoint_mem]
  have union_isPreconnected : IsPreconnected (⋃ piece, data.filledPiece piece) :=
    isPreconnected_iUnion common_intersection fun piece =>
      (data.filledPiece_isConnected seed_isClosed seed_isConnected piece).isPreconnected
  have union_nonempty : (⋃ piece, data.filledPiece piece).Nonempty := by
    obtain ⟨seedPoint, seedPoint_mem⟩ := seed_isConnected.nonempty
    exact ⟨seedPoint, Set.mem_iUnion.mpr ⟨none, seedPoint_mem⟩⟩
  rw [← data.iUnion_filledPiece_eq_hull seed_isClosed]
  exact ⟨union_nonempty, union_isPreconnected⟩

theorem compl_hull {seed : Set Plane} (data : SolidHullData seed) :
    data.hullᶜ = data.exterior := by
  simp [hull]

theorem hull_compl_isConnected {seed : Set Plane} (data : SolidHullData seed) :
    IsConnected data.hullᶜ := by
  rw [data.compl_hull]
  exact data.exterior_isConnected

theorem hull_subset_of_compl_isConnected_not_isBounded {seed region : Set Plane}
    (data : SolidHullData seed) (seed_subset_region : seed ⊆ region)
    (region_compl_isConnected : IsConnected regionᶜ)
    (region_compl_not_isBounded : ¬Bornology.IsBounded regionᶜ) :
    data.hull ⊆ region := by
  have region_compl_subset_seed_compl : regionᶜ ⊆ seedᶜ := by
    intro point point_not_mem_region point_mem_seed
    exact point_not_mem_region (seed_subset_region point_mem_seed)
  have exists_far : ∃ point ∈ regionᶜ, data.radius ≤ ‖point‖ := by
    by_contra no_far
    push Not at no_far
    apply region_compl_not_isBounded
    exact isBounded_iff_forall_norm_le.mpr
      ⟨data.radius, fun point point_mem => (no_far point point_mem).le⟩
  obtain ⟨farPoint, farPoint_mem_region_compl, farPoint_far⟩ := exists_far
  have farPoint_mem_exterior : farPoint ∈ data.exterior :=
    data.radial_subset farPoint_far
  have region_compl_subset_far_component :
      regionᶜ ⊆ connectedComponentIn seedᶜ farPoint :=
    region_compl_isConnected.isPreconnected.subset_connectedComponentIn
      farPoint_mem_region_compl region_compl_subset_seed_compl
  have exterior_eq_far_component :
      data.exterior = connectedComponentIn seedᶜ farPoint :=
    connectedComponentIn_eq farPoint_mem_exterior
  have region_compl_subset_exterior : regionᶜ ⊆ data.exterior := by
    rw [exterior_eq_far_component]
    exact region_compl_subset_far_component
  intro point point_mem_hull
  by_contra point_not_mem_region
  exact point_mem_hull (region_compl_subset_exterior point_not_mem_region)

end SolidHullData

theorem exists_solidHullData {seed : Set Plane} (seed_isCompact : IsCompact seed) :
    Nonempty (SolidHullData seed) := by
  obtain ⟨bound, seed_subset⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp seed_isCompact.isBounded
  let radius : ℝ := |bound| + 1
  have radius_pos : 0 < radius := by
    dsimp [radius]
    linarith [abs_nonneg bound]
  let direction : Plane := EuclideanSpace.single (0 : Fin 2) 1
  have direction_norm : ‖direction‖ = 1 := by simp [direction]
  let outsidePoint := radius • direction
  have outsidePoint_norm : ‖outsidePoint‖ = radius := by
    simp [outsidePoint, norm_smul, direction_norm, Real.norm_eq_abs, abs_of_pos radius_pos]
  have radial_subset_complement : radialExterior radius ⊆ seedᶜ := by
    intro point point_mem point_mem_seed
    have point_mem_ball := seed_subset point_mem_seed
    rw [Metric.mem_closedBall, dist_zero_right] at point_mem_ball
    have bound_lt_norm : bound < ‖point‖ := by
      exact (lt_of_le_of_lt (le_abs_self bound) (by simp [radius])).trans_le point_mem
    exact (not_le_of_gt bound_lt_norm) point_mem_ball
  have outsidePoint_mem_radial : outsidePoint ∈ radialExterior radius := by
    simp [radialExterior, outsidePoint_norm]
  have outsidePoint_mem : outsidePoint ∈ seedᶜ :=
    radial_subset_complement outsidePoint_mem_radial
  exact ⟨{
    radius := radius
    radius_pos := radius_pos
    outsidePoint := outsidePoint
    outsidePoint_mem := outsidePoint_mem
    radial_subset :=
      (radialExterior_isConnected radius_pos).isPreconnected.subset_connectedComponentIn
        outsidePoint_mem_radial radial_subset_complement }⟩

structure SolidGridNeighborhoodData (compactSet region : Set Plane) where
  grid : SquareGridNeighborhoodData compactSet region
  solid : SolidHullData (squareGridCover grid.mesh compactSet)
  compactSet_subset_interior_hull : compactSet ⊆ interior solid.hull
  hull_subset_region : solid.hull ⊆ region
  hull_isCompact : IsCompact solid.hull
  hull_isConnected : IsConnected solid.hull
  hull_compl_isConnected : IsConnected solid.hullᶜ

theorem exists_solidGridNeighborhoodData {compactSet region : Set Plane}
    (compactSet_isCompact : IsCompact compactSet)
    (compactSet_isConnected : IsConnected compactSet) (region_isOpen : IsOpen region)
    (compactSet_subset : compactSet ⊆ region)
    (region_compl_isConnected : IsConnected regionᶜ)
    (region_compl_not_isBounded : ¬Bornology.IsBounded regionᶜ) :
    Nonempty (SolidGridNeighborhoodData compactSet region) := by
  obtain ⟨grid⟩ := exists_squareGridNeighborhoodData compactSet_isCompact
    compactSet_isConnected region_isOpen compactSet_subset
  obtain ⟨solid⟩ := exists_solidHullData grid.cover_isCompact
  have cover_isClosed : IsClosed (squareGridCover grid.mesh compactSet) :=
    grid.cover_isCompact.isClosed
  exact ⟨{
    grid := grid
    solid := solid
    compactSet_subset_interior_hull :=
      grid.compactSet_subset_interior.trans (interior_mono solid.seed_subset_hull)
    hull_subset_region :=
      solid.hull_subset_of_compl_isConnected_not_isBounded grid.cover_subset_region
        region_compl_isConnected region_compl_not_isBounded
    hull_isCompact := solid.hull_isCompact cover_isClosed
    hull_isConnected := solid.hull_isConnected cover_isClosed grid.cover_isConnected
    hull_compl_isConnected := solid.hull_compl_isConnected }⟩

structure RegularSolidGridNeighborhoodData (compactSet region : Set Plane) where
  grid : RegularSquareGridNeighborhoodData compactSet region
  solid : SolidHullData (regularSquareGridCover grid.mesh compactSet)
  compactSet_subset_interior_hull : compactSet ⊆ interior solid.hull
  hull_subset_region : solid.hull ⊆ region
  cover_interior_isConnected :
    IsConnected (interior (regularSquareGridCover grid.mesh compactSet))
  cover_eq_closure_interior :
    closure (interior (regularSquareGridCover grid.mesh compactSet)) =
      regularSquareGridCover grid.mesh compactSet
  hull_isCompact : IsCompact solid.hull
  hull_isConnected : IsConnected solid.hull
  hull_compl_isConnected : IsConnected solid.hullᶜ

theorem exists_regularSolidGridNeighborhoodData {compactSet region : Set Plane}
    (compactSet_isCompact : IsCompact compactSet)
    (compactSet_isConnected : IsConnected compactSet) (region_isOpen : IsOpen region)
    (compactSet_subset : compactSet ⊆ region)
    (region_compl_isConnected : IsConnected regionᶜ)
    (region_compl_not_isBounded : ¬Bornology.IsBounded regionᶜ) :
    Nonempty (RegularSolidGridNeighborhoodData compactSet region) := by
  obtain ⟨grid⟩ := exists_regularSquareGridNeighborhoodData compactSet_isCompact
    compactSet_isConnected region_isOpen compactSet_subset
  obtain ⟨solid⟩ := exists_solidHullData grid.cover_isCompact
  have cover_isClosed : IsClosed (regularSquareGridCover grid.mesh compactSet) :=
    grid.cover_isCompact.isClosed
  exact ⟨{
    grid := grid
    solid := solid
    compactSet_subset_interior_hull :=
      grid.compactSet_subset_interior.trans (interior_mono solid.seed_subset_hull)
    hull_subset_region :=
      solid.hull_subset_of_compl_isConnected_not_isBounded grid.cover_subset_region
        region_compl_isConnected region_compl_not_isBounded
    cover_interior_isConnected :=
      interior_regularSquareGridCover_isConnected grid.mesh_pos compactSet_isConnected
    cover_eq_closure_interior :=
      closure_interior_regularSquareGridCover grid.mesh_pos compactSet_isCompact
    hull_isCompact := solid.hull_isCompact cover_isClosed
    hull_isConnected := solid.hull_isConnected cover_isClosed grid.cover_isConnected
    hull_compl_isConnected := solid.hull_compl_isConnected }⟩

end

end Submission
