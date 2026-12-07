import Submission.Plane

noncomputable section

namespace Submission

theorem unitSphere_isPathConnected : IsPathConnected (UnitSphere : Set Plane) := by
  have hfinrank : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hone_lt_two : (1 : ℕ) < 2 := by norm_num
  have hone_lt_finrank : 1 < Module.finrank ℝ Plane := hfinrank.symm ▸ hone_lt_two
  exact isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank hone_lt_finrank) 0 (by norm_num)

theorem unitSphere_isConnected : IsConnected (UnitSphere : Set Plane) :=
  unitSphere_isPathConnected.isConnected

abbrev CurveComplement (r : UnitSphere → Plane) := (Set.range r)ᶜ

def radialExterior (radius : ℝ) : Set Plane := { point | radius ≤ ‖point‖ }

theorem radialExterior_isConnected {radius : ℝ} (radius_pos : 0 < radius) :
    IsConnected (radialExterior radius) := by
  let radialMap : ℝ × Plane → Plane := fun point ↦ point.1 • point.2
  have radialMap_continuous : Continuous radialMap := continuous_fst.smul continuous_snd
  have domain_isConnected : IsConnected (Set.Ici radius ×ˢ (UnitSphere : Set Plane)) :=
    isConnected_Ici.prod unitSphere_isConnected
  have image_isConnected := domain_isConnected.image radialMap radialMap_continuous.continuousOn
  rw [← show radialMap '' (Set.Ici radius ×ˢ (UnitSphere : Set Plane)) = radialExterior radius by
    ext point
    constructor
    · rintro ⟨⟨scale, direction⟩, ⟨scale_mem, direction_mem⟩, rfl⟩
      have scale_nonneg : 0 ≤ scale := radius_pos.le.trans scale_mem
      have direction_norm : ‖direction‖ = 1 := by
        simpa [Metric.mem_sphere, dist_eq_norm] using direction_mem
      simpa [radialMap, radialExterior, norm_smul, direction_norm, Real.norm_eq_abs,
        abs_of_nonneg scale_nonneg] using scale_mem
    · intro point_mem
      have point_norm_pos : 0 < ‖point‖ := radius_pos.trans_le point_mem
      let direction : Plane := ‖point‖⁻¹ • point
      have direction_norm : ‖direction‖ = 1 := by
        simp [direction, norm_smul, point_norm_pos.ne']
      refine ⟨⟨‖point‖, direction⟩, ⟨point_mem, ?_⟩, ?_⟩
      · simpa [Metric.mem_sphere, dist_eq_norm] using direction_norm
      · simp [radialMap, direction, smul_smul, point_norm_pos.ne']]
  exact image_isConnected

theorem exists_radialExterior_subset_connectedComponentIn_curveComplement
    (r : UnitSphere → Plane) (curve_isCompact : IsCompact (Set.range r)) :
    ∃ radius, 0 < radius ∧ ∃ point ∈ CurveComplement r,
      radialExterior radius ⊆ connectedComponentIn (CurveComplement r) point := by
  obtain ⟨bound, curve_subset⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp curve_isCompact.isBounded
  let radius : ℝ := |bound| + 1
  have radius_pos : 0 < radius := by
    dsimp [radius]
    linarith [abs_nonneg bound]
  let direction : Plane := EuclideanSpace.single (0 : Fin 2) 1
  have direction_norm : ‖direction‖ = 1 := by simp [direction]
  let point := radius • direction
  have point_norm : ‖point‖ = radius := by
    simp [point, norm_smul, direction_norm, Real.norm_eq_abs, abs_of_pos radius_pos]
  have exterior_subset : radialExterior radius ⊆ CurveComplement r := by
    intro x hx x_mem_curve
    have x_mem_ball := curve_subset x_mem_curve
    rw [Metric.mem_closedBall] at x_mem_ball
    have norm_le_bound : ‖x‖ ≤ bound := by simpa [dist_eq_norm] using x_mem_ball
    have bound_lt_norm : bound < ‖x‖ := by
      have bound_lt_radius : bound < radius :=
        lt_of_le_of_lt (le_abs_self bound) (by simp [radius])
      exact bound_lt_radius.trans_le hx
    exact (not_le_of_gt bound_lt_norm) norm_le_bound
  have point_mem_exterior : point ∈ radialExterior radius := by
    simp [radialExterior, point_norm]
  have point_mem_complement : point ∈ CurveComplement r := exterior_subset point_mem_exterior
  refine ⟨radius, radius_pos, point, point_mem_complement, ?_⟩
  exact (radialExterior_isConnected radius_pos).isPreconnected.subset_connectedComponentIn
    point_mem_exterior exterior_subset

theorem embeddedCircle_range_isConnected (r : UnitSphere → Plane)
    (embedding : Topology.IsClosedEmbedding r) : IsConnected (Set.range r) := by
  letI : ConnectedSpace UnitSphere := isConnected_iff_connectedSpace.mp unitSphere_isConnected
  exact isConnected_range embedding.continuous

structure ComplementComponentData (r : UnitSphere → Plane) where
  point : Plane
  point_mem : point ∈ CurveComplement r
  carrier : Set Plane
  carrier_eq : carrier = connectedComponentIn (CurveComplement r) point
  point_mem_carrier : point ∈ carrier
  carrier_isOpen : IsOpen carrier
  carrier_isConnected : IsConnected carrier
  carrier_subset : carrier ⊆ CurveComplement r

def complementComponentData (r : UnitSphere → Plane) (curve_isClosed : IsClosed (Set.range r))
    (point : Plane) (point_mem : point ∈ CurveComplement r) : ComplementComponentData r where
  point := point
  point_mem := point_mem
  carrier := connectedComponentIn (CurveComplement r) point
  carrier_eq := rfl
  point_mem_carrier := mem_connectedComponentIn point_mem
  carrier_isOpen := curve_isClosed.isOpen_compl.connectedComponentIn
  carrier_isConnected := isConnected_connectedComponentIn_iff.mpr point_mem
  carrier_subset := connectedComponentIn_subset _ _

theorem iUnion_connectedComponentIn_curveComplement (r : UnitSphere → Plane) :
    (⋃ point : CurveComplement r, connectedComponentIn (CurveComplement r) point) =
      CurveComplement r := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun point ↦ connectedComponentIn_subset _ _
  · intro point point_mem
    exact Set.mem_iUnion_of_mem (⟨point, point_mem⟩ : CurveComplement r)
      (mem_connectedComponentIn point_mem)

theorem connectedComponentIn_curveComplement_eq_or_disjoint (r : UnitSphere → Plane)
    (x y : Plane) :
    connectedComponentIn (CurveComplement r) x = connectedComponentIn (CurveComplement r) y ∨
      Disjoint (connectedComponentIn (CurveComplement r) x)
        (connectedComponentIn (CurveComplement r) y) := by
  by_cases components_eq :
      connectedComponentIn (CurveComplement r) x = connectedComponentIn (CurveComplement r) y
  · exact Or.inl components_eq
  · right
    exact Set.disjoint_left.mpr fun point point_mem_x point_mem_y ↦
      components_eq ((connectedComponentIn_eq point_mem_x).trans
        (connectedComponentIn_eq point_mem_y).symm)

theorem exists_unbounded_connectedComponentIn_curveComplement (r : UnitSphere → Plane)
    (curve_isCompact : IsCompact (Set.range r)) :
    ∃ point ∈ CurveComplement r,
      ¬Bornology.IsBounded (connectedComponentIn (CurveComplement r) point) := by
  obtain ⟨radius, curve_subset⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp curve_isCompact.isBounded
  let direction : Plane := EuclideanSpace.single (0 : Fin 2) 1
  have direction_norm : ‖direction‖ = 1 := by simp [direction]
  let start : ℝ := |radius| + 1
  have start_pos : 0 < start := by
    dsimp [start]
    linarith [abs_nonneg radius]
  let ray : Set Plane := (fun t : ℝ ↦ t • direction) '' Set.Ici start
  have norm_smul_direction {t : ℝ} (ht : start ≤ t) : ‖t • direction‖ = t := by
    rw [norm_smul, direction_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg]
    exact start_pos.le.trans ht
  have ray_subset : ray ⊆ CurveComplement r := by
    rintro _ ⟨t, ht, rfl⟩ point_mem_curve
    have point_mem_ball := curve_subset point_mem_curve
    rw [Metric.mem_closedBall] at point_mem_ball
    have t_le_radius : t ≤ radius := by
      simpa [dist_eq_norm, norm_smul_direction ht] using point_mem_ball
    have radius_lt_t : radius < t := by
      have : radius < start := lt_of_le_of_lt (le_abs_self radius) (by simp [start])
      exact this.trans_le ht
    exact (not_le_of_gt radius_lt_t) t_le_radius
  have ray_isConnected : IsConnected ray := by
    have ray_map_continuous : Continuous (fun t : ℝ ↦ t • direction) :=
      continuous_id.smul continuous_const
    exact isConnected_Ici.image _ ray_map_continuous.continuousOn
  have start_mem_ray : start • direction ∈ ray :=
    ⟨start, Set.mem_Ici.mpr le_rfl, rfl⟩
  have ray_not_isBounded : ¬Bornology.IsBounded ray := by
    intro ray_isBounded
    obtain ⟨bound, ray_subset_ball⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp ray_isBounded
    let t := max start (|bound| + 1)
    have start_le_t : start ≤ t := le_max_left _ _
    have bound_lt_t : bound < t := by
      have : bound < |bound| + 1 := lt_of_le_of_lt (le_abs_self bound) (by simp)
      exact this.trans_le (le_max_right _ _)
    have point_mem_ball := ray_subset_ball
      (show t • direction ∈ ray from ⟨t, Set.mem_Ici.mpr start_le_t, rfl⟩)
    rw [Metric.mem_closedBall] at point_mem_ball
    have t_le_bound : t ≤ bound := by
      simpa [dist_eq_norm, norm_smul_direction start_le_t] using point_mem_ball
    exact (not_le_of_gt bound_lt_t) t_le_bound
  refine ⟨start • direction, ray_subset start_mem_ray, ?_⟩
  intro component_isBounded
  apply ray_not_isBounded
  apply component_isBounded.subset
  exact ray_isConnected.isPreconnected.subset_connectedComponentIn start_mem_ray ray_subset

abbrev OtherComponentPoint (r : UnitSphere → Plane) (outsidePoint : Plane) :=
  { point : Plane // point ∈ CurveComplement r ∧
    point ∉ connectedComponentIn (CurveComplement r) outsidePoint }

def otherComponents (r : UnitSphere → Plane) (outsidePoint : Plane) : Set Plane :=
  ⋃ point : OtherComponentPoint r outsidePoint,
    connectedComponentIn (CurveComplement r) point

theorem otherComponents_isOpen (r : UnitSphere → Plane) (curve_isClosed : IsClosed (Set.range r))
    (outsidePoint : Plane) : IsOpen (otherComponents r outsidePoint) :=
  isOpen_iUnion fun _ ↦ curve_isClosed.isOpen_compl.connectedComponentIn

theorem otherComponents_subset (r : UnitSphere → Plane) (outsidePoint : Plane) :
    otherComponents r outsidePoint ⊆ CurveComplement r :=
  Set.iUnion_subset fun _ ↦ connectedComponentIn_subset _ _

theorem otherComponents_disjoint (r : UnitSphere → Plane) (outsidePoint : Plane) :
    Disjoint (otherComponents r outsidePoint)
      (connectedComponentIn (CurveComplement r) outsidePoint) := by
  apply Set.disjoint_left.mpr
  intro point point_mem_other point_mem_outside
  rw [otherComponents, Set.mem_iUnion] at point_mem_other
  obtain ⟨otherPoint, point_mem_component⟩ := point_mem_other
  have components_eq :
      connectedComponentIn (CurveComplement r) otherPoint =
        connectedComponentIn (CurveComplement r) outsidePoint :=
    (connectedComponentIn_eq point_mem_component).trans
      (connectedComponentIn_eq point_mem_outside).symm
  have otherPoint_mem_component := mem_connectedComponentIn otherPoint.property.1
  rw [components_eq] at otherPoint_mem_component
  exact otherPoint.property.2 otherPoint_mem_component

theorem otherComponents_union (r : UnitSphere → Plane) (outsidePoint : Plane) :
    otherComponents r outsidePoint ∪ connectedComponentIn (CurveComplement r) outsidePoint =
      CurveComplement r := by
  apply Set.Subset.antisymm
  · exact Set.union_subset (otherComponents_subset r outsidePoint)
      (connectedComponentIn_subset _ _)
  · intro point point_mem
    by_cases point_mem_outside :
        point ∈ connectedComponentIn (CurveComplement r) outsidePoint
    · exact Or.inr point_mem_outside
    · left
      rw [otherComponents, Set.mem_iUnion]
      exact ⟨⟨point, point_mem, point_mem_outside⟩, mem_connectedComponentIn point_mem⟩

end Submission
