import Submission.GridOuterBoundary
import Submission.JordanCurveExt.Thm

noncomputable section

namespace Submission

structure JordanRegionData (r : UnitSphere → Plane) where
  inside : Set Plane
  outside : Set Plane
  inside_isOpen : IsOpen inside
  outside_isOpen : IsOpen outside
  inside_isConnected : IsConnected inside
  outside_isConnected : IsConnected outside
  inside_isBounded : Bornology.IsBounded inside
  complement_eq : (Set.range r)ᶜ = inside ∪ outside
  inside_outside_disjoint : Disjoint inside outside
  frontier_inside : frontier inside = Set.range r
  frontier_outside : frontier outside = Set.range r
  inside_isSimplyConnected : IsSimplyConnected inside

theorem frontier_inside_subset_curve {r : UnitSphere → Plane} {inside outside : Set Plane}
    (inside_isOpen : IsOpen inside) (outside_isOpen : IsOpen outside)
    (complement_eq : CurveComplement r = inside ∪ outside)
    (inside_outside_disjoint : Disjoint inside outside) :
    frontier inside ⊆ Set.range r := by
  have frontier_disjoint_complement : Disjoint (frontier inside) (CurveComplement r) := by
    rw [complement_eq]
    exact (disjoint_frontier_iff_isOpen.mpr inside_isOpen).union_right
      (inside_outside_disjoint.frontier_left outside_isOpen)
  simpa [CurveComplement] using
    Set.subset_compl_iff_disjoint_right.mpr frontier_disjoint_complement

theorem frontier_outside_subset_curve {r : UnitSphere → Plane} {inside outside : Set Plane}
    (inside_isOpen : IsOpen inside) (outside_isOpen : IsOpen outside)
    (complement_eq : CurveComplement r = inside ∪ outside)
    (inside_outside_disjoint : Disjoint inside outside) :
    frontier outside ⊆ Set.range r := by
  have frontier_disjoint_complement : Disjoint (frontier outside) (CurveComplement r) := by
    rw [complement_eq]
    exact (inside_outside_disjoint.symm.frontier_left inside_isOpen).union_right
      (disjoint_frontier_iff_isOpen.mpr outside_isOpen)
  simpa [CurveComplement] using
    Set.subset_compl_iff_disjoint_right.mpr frontier_disjoint_complement

theorem curve_subset_frontier_of_bounded_open
    {r : UnitSphere → Plane} {region : Set Plane}
    (embedding : Topology.IsClosedEmbedding r)
    (region_isOpen : IsOpen region) (region_isBounded : Bornology.IsBounded region)
    (x : Plane) (x_mem_region : x ∈ region) (x_not_curve : x ∉ Set.range r)
    (frontier_subset_curve : frontier region ⊆ Set.range r) :
    Set.range r ⊆ frontier region := by
  rintro point ⟨w, rfl⟩
  by_contra point_not_frontier
  let planeEquiv := JordanCurveExt.Transport.planeEquiv
  let curveHomeomorph : UnitSphere ≃ₜ Set.range r :=
    embedding.isEmbedding.toHomeomorph
  letI : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    simp⟩
  let stereo := stereographic' 1 w
  let sourcePoint : EuclideanSpace ℝ (Fin 1) → UnitSphere :=
    fun coordinate ↦ stereo.symm coordinate
  have sourcePoint_mem (coordinate : EuclideanSpace ℝ (Fin 1)) :
      sourcePoint coordinate ∈ stereo.source := by
    apply stereo.map_target
    simp [stereo]
  have sourcePoint_continuous : Continuous sourcePoint := by
    exact stereo.continuousOn_symm.comp_continuous continuous_id fun coordinate ↦ by
      simp [stereo]
  have sourcePoint_ne (coordinate : EuclideanSpace ℝ (Fin 1)) :
      sourcePoint coordinate ≠ w := by
    have := sourcePoint_mem coordinate
    rw [stereographic'_source] at this
    simpa using this
  let around : C(EuclideanSpace ℝ (Fin 1), ℂ) :=
    ⟨fun coordinate ↦ planeEquiv (r (sourcePoint coordinate) - x),
      planeEquiv.continuous.comp
        ((embedding.continuous.comp sourcePoint_continuous).sub continuous_const)⟩
  have around_ne_zero (coordinate : EuclideanSpace ℝ (Fin 1)) :
      around coordinate ≠ 0 := by
    intro around_eq_zero
    have point_eq : r (sourcePoint coordinate) = x := by
      apply sub_eq_zero.mp
      apply planeEquiv.injective
      simpa [around] using around_eq_zero
    exact x_not_curve ⟨sourcePoint coordinate, point_eq⟩
  obtain ⟨aroundLog, aroundLog_spec, _aroundLog_unique⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts around
      (a₀ := (0 : EuclideanSpace ℝ (Fin 1)))
      (e₀ := Complex.log (around 0)) (Complex.exp_log (around_ne_zero 0))
      (fun coordinate ↦ by
        change around coordinate ≠ 0
        exact around_ne_zero coordinate)
  have aroundLog_exp (coordinate : EuclideanSpace ℝ (Fin 1)) :
      Complex.exp (aroundLog coordinate) = around coordinate := by
    exact congrFun aroundLog_spec.2 coordinate
  let frontierToCurve : frontier region → UnitSphere := fun point ↦
    curveHomeomorph.symm ⟨point, frontier_subset_curve point.property⟩
  have frontierToCurve_continuous : Continuous frontierToCurve := by
    exact curveHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun point ↦ frontier_subset_curve point.property)
  have r_frontierToCurve (point : frontier region) :
      r (frontierToCurve point) = point := by
    exact congrArg Subtype.val
      (curveHomeomorph.apply_symm_apply ⟨point, frontier_subset_curve point.property⟩)
  have frontierToCurve_ne (point : frontier region) : frontierToCurve point ≠ w := by
    intro point_eq_w
    apply point_not_frontier
    have r_w_eq : r w = point :=
      (congrArg r point_eq_w.symm).trans (r_frontierToCurve point)
    rw [r_w_eq]
    exact point.property
  have frontierToCurve_mem_source (point : frontier region) :
      frontierToCurve point ∈ stereo.source := by
    rw [stereographic'_source]
    simpa using frontierToCurve_ne point
  let frontierCoordinate : frontier region → EuclideanSpace ℝ (Fin 1) :=
    fun point ↦ stereo (frontierToCurve point)
  have frontierCoordinate_continuous : Continuous frontierCoordinate := by
    exact stereo.continuousOn.comp_continuous frontierToCurve_continuous
      frontierToCurve_mem_source
  let boundaryLog : C(frontier region, ℂ) :=
    aroundLog.comp ⟨frontierCoordinate, frontierCoordinate_continuous⟩
  have boundaryLog_exp (point : frontier region) :
      Complex.exp (boundaryLog point) = planeEquiv (point - x) := by
    rw [show boundaryLog point = aroundLog (frontierCoordinate point) by rfl,
      aroundLog_exp]
    change planeEquiv (r (sourcePoint (frontierCoordinate point)) - x) =
      planeEquiv (point - x)
    congr 1
    rw [show sourcePoint (frontierCoordinate point) = frontierToCurve point by
      exact stereo.left_inv (frontierToCurve_mem_source point), r_frontierToCurve]
  obtain ⟨extendedLog, extendedLog_eq⟩ :=
    boundaryLog.exists_extension isClosed_frontier.isClosedEmbedding_subtypeVal
  let complexRegion : Set ℂ := planeEquiv '' region
  have complexRegion_isOpen : IsOpen complexRegion := by
    exact planeEquiv.toHomeomorph.isOpen_image.mpr region_isOpen
  have complexRegion_isBounded : Bornology.IsBounded complexRegion := by
    exact planeEquiv.isometry.lipschitz.isBounded_image region_isBounded
  have complex_x_mem : planeEquiv x ∈ complexRegion := ⟨x, x_mem_region, rfl⟩
  let extension : ℂ → ℂ := fun z ↦ Complex.exp (extendedLog (planeEquiv.symm z))
  have extension_continuous : Continuous extension := by
    exact Complex.continuous_exp.comp
      (extendedLog.continuous.comp planeEquiv.symm.continuous)
  have extension_ne_zero (z : ℂ) : extension z ≠ 0 := Complex.exp_ne_zero _
  have extension_frontier (z : ℂ) (z_mem : z ∈ frontier complexRegion) :
      extension z = (z - planeEquiv x) ^ (1 : ℤ) := by
    have z_mem_image : z ∈ planeEquiv '' frontier region := by
      change z ∈ planeEquiv.toHomeomorph '' frontier region
      rw [planeEquiv.toHomeomorph.image_frontier]
      exact z_mem
    obtain ⟨point, point_mem, rfl⟩ := z_mem_image
    have extendedLog_apply : extendedLog point = boundaryLog ⟨point, point_mem⟩ := by
      exact DFunLike.congr_fun extendedLog_eq ⟨point, point_mem⟩
    rw [show extension (planeEquiv point) = Complex.exp (extendedLog point) by
      simp [extension], extendedLog_apply, boundaryLog_exp]
    simp [planeEquiv.map_sub]
  exact JordanCurveExt.Separation.no_nonzero_extension_over_bounded_open
    complexRegion complexRegion_isOpen complexRegion_isBounded (planeEquiv x) complex_x_mem
    1 one_ne_zero extension extension_continuous.continuousOn
    (fun z _ ↦ extension_ne_zero z) extension_frontier

theorem compl_left_eq_curve_union_right {r : UnitSphere → Plane}
    {inside outside : Set Plane}
    (complement_eq : CurveComplement r = inside ∪ outside)
    (inside_outside_disjoint : Disjoint inside outside) :
    insideᶜ = Set.range r ∪ outside := by
  ext point
  constructor
  · intro point_not_mem_inside
    by_cases point_mem_curve : point ∈ Set.range r
    · exact Or.inl point_mem_curve
    · right
      have point_mem_complement : point ∈ CurveComplement r := point_mem_curve
      rw [complement_eq] at point_mem_complement
      exact point_mem_complement.resolve_left point_not_mem_inside
  · rintro (point_mem_curve | point_mem_outside) point_mem_inside
    · have point_mem_complement : point ∈ CurveComplement r := by
        rw [complement_eq]
        exact Or.inl point_mem_inside
      exact point_mem_complement point_mem_curve
    · exact Set.disjoint_left.mp inside_outside_disjoint point_mem_inside point_mem_outside

theorem curve_subset_both_frontiers_of_embeddedCircle_partition
    {r : UnitSphere → Plane} {inside outside : Set Plane}
    (embedding : Topology.IsClosedEmbedding r)
    (inside_isOpen : IsOpen inside) (outside_isOpen : IsOpen outside)
    (inside_nonempty : inside.Nonempty)
    (inside_isBounded : Bornology.IsBounded inside)
    (complement_eq : CurveComplement r = inside ∪ outside)
    (inside_outside_disjoint : Disjoint inside outside) :
    Set.range r ⊆ frontier inside ∧ Set.range r ⊆ frontier outside := by
  obtain ⟨insidePoint, insidePoint_mem⟩ := inside_nonempty
  have insidePoint_not_curve : insidePoint ∉ Set.range r := by
    have inside_subset_complement : inside ⊆ CurveComplement r := by
      rw [complement_eq]
      exact Set.subset_union_left
    exact inside_subset_complement insidePoint_mem
  have frontier_inside_subset : frontier inside ⊆ Set.range r :=
    frontier_inside_subset_curve inside_isOpen outside_isOpen complement_eq
      inside_outside_disjoint
  have frontier_outside_subset : frontier outside ⊆ Set.range r :=
    frontier_outside_subset_curve inside_isOpen outside_isOpen complement_eq
      inside_outside_disjoint
  have curve_subset_frontier_inside : Set.range r ⊆ frontier inside :=
    curve_subset_frontier_of_bounded_open embedding inside_isOpen inside_isBounded
      insidePoint insidePoint_mem insidePoint_not_curve frontier_inside_subset
  let outsideCore := interior outsideᶜ
  have outsideCore_isOpen : IsOpen outsideCore := isOpen_interior
  have inside_subset_outside_compl : inside ⊆ outsideᶜ :=
    Set.subset_compl_iff_disjoint_right.mpr inside_outside_disjoint
  have inside_subset_outsideCore : inside ⊆ outsideCore :=
    inside_isOpen.subset_interior_iff.mpr inside_subset_outside_compl
  have insidePoint_mem_outsideCore : insidePoint ∈ outsideCore :=
    inside_subset_outsideCore insidePoint_mem
  have outside_compl_eq : outsideᶜ = Set.range r ∪ inside := by
    apply compl_left_eq_curve_union_right
    · simpa [Set.union_comm] using complement_eq
    · exact inside_outside_disjoint.symm
  have outsideCore_isBounded : Bornology.IsBounded outsideCore := by
    apply ((isCompact_range embedding.continuous).isBounded.union inside_isBounded).subset
    exact interior_subset.trans_eq outside_compl_eq
  have frontier_outsideCore_subset_outside : frontier outsideCore ⊆ frontier outside := by
    dsimp [outsideCore]
    rw [← frontier_compl outside]
    exact frontier_interior_subset
  have frontier_outsideCore_subset_curve : frontier outsideCore ⊆ Set.range r :=
    frontier_outsideCore_subset_outside.trans frontier_outside_subset
  have curve_subset_frontier_outsideCore : Set.range r ⊆ frontier outsideCore :=
    curve_subset_frontier_of_bounded_open embedding outsideCore_isOpen outsideCore_isBounded
      insidePoint insidePoint_mem_outsideCore insidePoint_not_curve
      frontier_outsideCore_subset_curve
  exact ⟨curve_subset_frontier_inside,
    curve_subset_frontier_outsideCore.trans frontier_outsideCore_subset_outside⟩

theorem union_isConnected_of_frontier_subset {curve region : Set Plane}
    (curve_isConnected : IsConnected curve) (region_isConnected : IsConnected region)
    (region_subset_curve_compl : region ⊆ curveᶜ)
    (frontier_region_subset_curve : frontier region ⊆ curve) :
    IsConnected (curve ∪ region) := by
  have region_ne_univ : region ≠ Set.univ := by
    obtain ⟨curvePoint, curvePoint_mem⟩ := curve_isConnected.nonempty
    intro region_eq_univ
    have curvePoint_mem_region : curvePoint ∈ region := by
      rw [region_eq_univ]
      trivial
    exact region_subset_curve_compl curvePoint_mem_region curvePoint_mem
  obtain ⟨frontierPoint, frontierPoint_mem⟩ :=
    nonempty_frontier_iff.mpr ⟨region_isConnected.nonempty, region_ne_univ⟩
  have curve_inter_closure_nonempty : (curve ∩ closure region).Nonempty :=
    ⟨frontierPoint, frontier_region_subset_curve frontierPoint_mem,
      frontier_subset_closure frontierPoint_mem⟩
  have curve_union_closure_isConnected : IsConnected (curve ∪ closure region) :=
    IsConnected.union curve_inter_closure_nonempty curve_isConnected region_isConnected.closure
  have closure_subset : closure region ⊆ region ∪ curve := by
    rw [closure_eq_self_union_frontier]
    exact Set.union_subset Set.subset_union_left
      (frontier_region_subset_curve.trans Set.subset_union_right)
  have closure_subset' : closure region ⊆ curve ∪ region := by
    intro point point_mem
    rcases closure_subset point_mem with point_mem | point_mem
    · exact Or.inr point_mem
    · exact Or.inl point_mem
  have curve_union_closure_eq : curve ∪ closure region = curve ∪ region := by
    apply Set.Subset.antisymm
    · exact Set.union_subset Set.subset_union_left
        closure_subset'
    · exact Set.union_subset Set.subset_union_left
        (subset_closure.trans Set.subset_union_right)
  rwa [curve_union_closure_eq] at curve_union_closure_isConnected

theorem left_compl_isConnected {r : UnitSphere → Plane} {inside outside : Set Plane}
    (inside_isOpen : IsOpen inside) (outside_isOpen : IsOpen outside)
    (curve_isConnected : IsConnected (Set.range r))
    (outside_isConnected : IsConnected outside)
    (complement_eq : CurveComplement r = inside ∪ outside)
    (inside_outside_disjoint : Disjoint inside outside) :
    IsConnected insideᶜ := by
  have outside_subset_complement : outside ⊆ CurveComplement r := by
    rw [complement_eq]
    exact Set.subset_union_right
  have outside_subset_curve_compl : outside ⊆ (Set.range r)ᶜ :=
    outside_subset_complement
  have frontier_outside_subset : frontier outside ⊆ Set.range r :=
    frontier_outside_subset_curve inside_isOpen outside_isOpen complement_eq
      inside_outside_disjoint
  rw [compl_left_eq_curve_union_right complement_eq inside_outside_disjoint]
  exact union_isConnected_of_frontier_subset curve_isConnected outside_isConnected
    outside_subset_curve_compl frontier_outside_subset

theorem left_compl_not_isBounded {r : UnitSphere → Plane} {inside outside : Set Plane}
    (complement_eq : CurveComplement r = inside ∪ outside)
    (inside_outside_disjoint : Disjoint inside outside) {radius : ℝ}
    (radius_pos : 0 < radius) (radial_subset_outside : radialExterior radius ⊆ outside) :
    ¬Bornology.IsBounded insideᶜ := by
  intro inside_compl_isBounded
  have outside_subset_inside_compl : outside ⊆ insideᶜ := by
    rw [compl_left_eq_curve_union_right complement_eq inside_outside_disjoint]
    exact Set.subset_union_right
  have outside_isBounded := inside_compl_isBounded.subset outside_subset_inside_compl
  exact radialExterior_not_isBounded radius_pos
    (outside_isBounded.subset radial_subset_outside)

theorem exists_solidGridNeighborhoodData_in_jordanInside
    {r : UnitSphere → Plane} {inside outside compactSet : Set Plane}
    (embedding : Topology.IsClosedEmbedding r)
    (inside_isOpen : IsOpen inside) (outside_isOpen : IsOpen outside)
    (outside_isConnected : IsConnected outside)
    (complement_eq : CurveComplement r = inside ∪ outside)
    (inside_outside_disjoint : Disjoint inside outside) {radius : ℝ}
    (radius_pos : 0 < radius) (radial_subset_outside : radialExterior radius ⊆ outside)
    (compactSet_isCompact : IsCompact compactSet)
    (compactSet_isConnected : IsConnected compactSet)
    (compactSet_subset_inside : compactSet ⊆ inside) :
    Nonempty (SolidGridNeighborhoodData compactSet inside) := by
  exact exists_solidGridNeighborhoodData compactSet_isCompact compactSet_isConnected
    inside_isOpen compactSet_subset_inside
    (left_compl_isConnected inside_isOpen outside_isOpen
      (embeddedCircle_range_isConnected r embedding) outside_isConnected complement_eq
      inside_outside_disjoint)
    (left_compl_not_isBounded complement_eq inside_outside_disjoint radius_pos
      radial_subset_outside)

theorem exists_regularSolidGridNeighborhoodData_in_jordanInside
    {r : UnitSphere → Plane} {inside outside compactSet : Set Plane}
    (embedding : Topology.IsClosedEmbedding r)
    (inside_isOpen : IsOpen inside) (outside_isOpen : IsOpen outside)
    (outside_isConnected : IsConnected outside)
    (complement_eq : CurveComplement r = inside ∪ outside)
    (inside_outside_disjoint : Disjoint inside outside) {radius : ℝ}
    (radius_pos : 0 < radius) (radial_subset_outside : radialExterior radius ⊆ outside)
    (compactSet_isCompact : IsCompact compactSet)
    (compactSet_isConnected : IsConnected compactSet)
    (compactSet_subset_inside : compactSet ⊆ inside) :
    Nonempty (RegularSolidGridNeighborhoodData compactSet inside) := by
  exact exists_regularSolidGridNeighborhoodData compactSet_isCompact compactSet_isConnected
    inside_isOpen compactSet_subset_inside
    (left_compl_isConnected inside_isOpen outside_isOpen
      (embeddedCircle_range_isConnected r embedding) outside_isConnected complement_eq
      inside_outside_disjoint)
    (left_compl_not_isBounded complement_eq inside_outside_disjoint radius_pos
      radial_subset_outside)

theorem otherComponents_isConnected_of_natCard_eq_two
    (r : UnitSphere → Plane) (outsidePoint : Plane)
    (outsidePoint_mem : outsidePoint ∈ CurveComplement r)
    (component_card : Nat.card (ConnectedComponents (CurveComplement r : Set Plane)) = 2) :
    IsConnected (otherComponents r outsidePoint) := by
  let complementSubtype := (CurveComplement r : Set Plane)
  let outsideSubtype : complementSubtype := ⟨outsidePoint, outsidePoint_mem⟩
  let outsideClass : ConnectedComponents complementSubtype := outsideSubtype
  have component_class_eq (first second : complementSubtype) :
      (first : ConnectedComponents complementSubtype) = second ↔
        connectedComponentIn (CurveComplement r) first =
          connectedComponentIn (CurveComplement r) second := by
    rw [ConnectedComponents.coe_eq_coe,
      connectedComponentIn_eq_image first.property,
      connectedComponentIn_eq_image second.property]
    constructor
    · exact fun components_eq => congrArg (fun points => Subtype.val '' points) components_eq
    · exact fun images_eq => Set.image_injective.mpr Subtype.val_injective images_eq
  obtain ⟨otherClass, otherClass_ne, otherClass_unique⟩ :=
    (Nat.card_eq_two_iff' outsideClass).mp component_card
  obtain ⟨otherRepresentative, representative_class⟩ :=
    ConnectedComponents.surjective_coe otherClass
  have representative_not_outside :
      (otherRepresentative : Plane) ∉
        connectedComponentIn (CurveComplement r) outsidePoint := by
    intro representative_mem
    apply otherClass_ne
    rw [← representative_class]
    apply (component_class_eq otherRepresentative outsideSubtype).mpr
    exact (connectedComponentIn_eq representative_mem).symm
  let selectedPoint : OtherComponentPoint r outsidePoint :=
    ⟨otherRepresentative, otherRepresentative.property, representative_not_outside⟩
  have other_point_class_ne (point : OtherComponentPoint r outsidePoint) :
      ((⟨point, point.property.1⟩ : complementSubtype) :
          ConnectedComponents complementSubtype) ≠ outsideClass := by
    intro point_class_eq
    have components_eq :=
      component_class_eq
        (⟨point, point.property.1⟩ : complementSubtype) outsideSubtype |>.mp point_class_eq
    have point_mem_component := mem_connectedComponentIn point.property.1
    rw [components_eq] at point_mem_component
    exact point.property.2 point_mem_component
  have other_components_eq (point : OtherComponentPoint r outsidePoint) :
      connectedComponentIn (CurveComplement r) point =
        connectedComponentIn (CurveComplement r) selectedPoint := by
    apply (component_class_eq
      (⟨point, point.property.1⟩ : complementSubtype)
      (⟨selectedPoint, selectedPoint.property.1⟩ : complementSubtype)).mp
    have point_class_eq :
        ((⟨point, point.property.1⟩ : complementSubtype) :
            ConnectedComponents complementSubtype) = otherClass :=
      otherClass_unique _ (other_point_class_ne point)
    have selected_class_eq :
        ((⟨selectedPoint, selectedPoint.property.1⟩ : complementSubtype) :
            ConnectedComponents complementSubtype) = otherClass :=
      otherClass_unique _ (other_point_class_ne selectedPoint)
    exact point_class_eq.trans selected_class_eq.symm
  have union_eq_component :
      otherComponents r outsidePoint =
        connectedComponentIn (CurveComplement r) selectedPoint := by
    apply Set.Subset.antisymm
    · intro point point_mem
      rw [otherComponents, Set.mem_iUnion] at point_mem
      obtain ⟨index, point_mem_component⟩ := point_mem
      rwa [other_components_eq index] at point_mem_component
    · intro point point_mem
      rw [otherComponents, Set.mem_iUnion]
      exact ⟨selectedPoint, point_mem⟩
  rw [union_eq_component]
  exact isConnected_connectedComponentIn_iff.mpr selectedPoint.property.1

structure JordanCoreData (r : UnitSphere → Plane) (inside outside : Set Plane) where
  inside_isConnected : IsConnected inside
  curve_subset_frontier_inside : Set.range r ⊆ frontier inside
  curve_subset_frontier_outside : Set.range r ⊆ frontier outside
  inside_isSimplyConnected : IsSimplyConnected inside

structure JordanRemainingCoreData (r : UnitSphere → Plane) (inside outside : Set Plane) where
  curve_subset_frontier_inside : Set.range r ⊆ frontier inside
  curve_subset_frontier_outside : Set.range r ⊆ frontier outside

theorem JordanRemainingCoreData.toJordanCoreData {r : UnitSphere → Plane}
    {inside outside : Set Plane} (remaining : JordanRemainingCoreData r inside outside)
    (inside_isConnected : IsConnected inside)
    (inside_isSimplyConnected : IsSimplyConnected inside) : JordanCoreData r inside outside where
  inside_isConnected := inside_isConnected
  curve_subset_frontier_inside := remaining.curve_subset_frontier_inside
  curve_subset_frontier_outside := remaining.curve_subset_frontier_outside
  inside_isSimplyConnected := inside_isSimplyConnected

structure JordanDomainData (r : UnitSphere → Plane) extends JordanRegionData r where
  embedding : Topology.IsClosedEmbedding r
  curve_isCompact : IsCompact (Set.range r)
  curve_isClosed : IsClosed (Set.range r)
  curve_isConnected : IsConnected (Set.range r)
  complement_isOpen : IsOpen (Set.range r)ᶜ
  complement_nonempty : (Set.range r)ᶜ.Nonempty
  inside_nonempty : inside.Nonempty
  outside_nonempty : outside.Nonempty
  outside_not_isBounded : ¬Bornology.IsBounded outside
  inside_ne_univ : inside ≠ Set.univ
  outside_ne_univ : outside ≠ Set.univ
  closure_union : closure inside ∪ closure outside = Set.univ

abbrev InsideClosure {r : UnitSphere → Plane} (domains : JordanDomainData r) :=
  (closure domains.inside : Set Plane)

abbrev OutsideClosure {r : UnitSphere → Plane} (domains : JordanDomainData r) :=
  (closure domains.outside : Set Plane)

namespace JordanCoreData

def toJordanRegionData {r : UnitSphere → Plane} {inside outside : Set Plane}
    (core : JordanCoreData r inside outside) (inside_isOpen : IsOpen inside)
    (outside_isOpen : IsOpen outside) (outside_isConnected : IsConnected outside)
    (inside_isBounded : Bornology.IsBounded inside)
    (complement_eq : CurveComplement r = inside ∪ outside)
    (inside_outside_disjoint : Disjoint inside outside) : JordanRegionData r where
  inside := inside
  outside := outside
  inside_isOpen := inside_isOpen
  outside_isOpen := outside_isOpen
  inside_isConnected := core.inside_isConnected
  outside_isConnected := outside_isConnected
  inside_isBounded := inside_isBounded
  complement_eq := complement_eq
  inside_outside_disjoint := inside_outside_disjoint
  frontier_inside := Set.Subset.antisymm
    (frontier_inside_subset_curve inside_isOpen outside_isOpen complement_eq
      inside_outside_disjoint)
    core.curve_subset_frontier_inside
  frontier_outside := Set.Subset.antisymm
    (frontier_outside_subset_curve inside_isOpen outside_isOpen complement_eq
      inside_outside_disjoint)
    core.curve_subset_frontier_outside
  inside_isSimplyConnected := core.inside_isSimplyConnected

end JordanCoreData

namespace JordanRegionData

noncomputable def toJordanDomainData {r : UnitSphere → Plane} (regions : JordanRegionData r)
    (embedding : Topology.IsClosedEmbedding r) (curve_isCompact : IsCompact (Set.range r))
    (curve_isClosed : IsClosed (Set.range r)) : JordanDomainData r where
  toJordanRegionData := regions
  embedding := embedding
  curve_isCompact := curve_isCompact
  curve_isClosed := curve_isClosed
  curve_isConnected := embeddedCircle_range_isConnected r embedding
  complement_isOpen := curve_isClosed.isOpen_compl
  complement_nonempty := Set.nonempty_compl.mpr curve_isCompact.ne_univ
  inside_nonempty := regions.inside_isConnected.nonempty
  outside_nonempty := regions.outside_isConnected.nonempty
  outside_not_isBounded := by
    intro outside_isBounded
    apply NormedSpace.unbounded_univ ℝ Plane
    have hbounded : Bornology.IsBounded
        (Set.range r ∪ (regions.inside ∪ regions.outside)) :=
      curve_isCompact.isBounded.union (regions.inside_isBounded.union outside_isBounded)
    apply hbounded.subset
    intro x _
    by_cases hx : x ∈ Set.range r
    · exact Or.inl hx
    · right
      rw [← regions.complement_eq]
      exact hx
  inside_ne_univ := by
    intro inside_eq
    apply NormedSpace.unbounded_univ ℝ Plane
    simpa [inside_eq] using regions.inside_isBounded
  outside_ne_univ := by
    intro outside_eq
    obtain ⟨x, hx⟩ := regions.inside_isConnected.nonempty
    exact Set.disjoint_left.mp regions.inside_outside_disjoint hx (outside_eq ▸ Set.mem_univ x)
  closure_union := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hx : x ∈ Set.range r
    · left
      apply frontier_subset_closure
      rw [regions.frontier_inside]
      exact hx
    · have hxcomplement : x ∈ (Set.range r)ᶜ := hx
      rw [regions.complement_eq] at hxcomplement
      rcases hxcomplement with hxinside | hxoutside
      · exact Or.inl (subset_closure hxinside)
      · exact Or.inr (subset_closure hxoutside)

end JordanRegionData

namespace JordanDomainData

noncomputable def curveHomeomorph {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    UnitSphere ≃ₜ Set.range r :=
  domains.embedding.isEmbedding.toHomeomorph

@[simp]
theorem coe_curveHomeomorph_apply {r : UnitSphere → Plane} (domains : JordanDomainData r)
    (z : UnitSphere) : ↑(domains.curveHomeomorph z) = r z :=
  rfl

theorem inside_subset_complement {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    domains.inside ⊆ (Set.range r)ᶜ := by
  rw [domains.complement_eq]
  exact Set.subset_union_left

theorem outside_subset_complement {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    domains.outside ⊆ (Set.range r)ᶜ := by
  rw [domains.complement_eq]
  exact Set.subset_union_right

theorem curve_disjoint_inside {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    Disjoint (Set.range r) domains.inside :=
  Set.disjoint_left.mpr fun _ hcurve hinside ↦ domains.inside_subset_complement hinside hcurve

theorem curve_disjoint_outside {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    Disjoint (Set.range r) domains.outside :=
  Set.disjoint_left.mpr fun _ hcurve houtside ↦ domains.outside_subset_complement houtside hcurve

theorem closure_inside_eq {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    closure domains.inside = domains.inside ∪ Set.range r := by
  rw [closure_eq_self_union_frontier, domains.frontier_inside]

theorem closure_outside_eq {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    closure domains.outside = domains.outside ∪ Set.range r := by
  rw [closure_eq_self_union_frontier, domains.frontier_outside]

theorem closure_inter {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    closure domains.inside ∩ closure domains.outside = Set.range r := by
  rw [domains.closure_inside_eq, domains.closure_outside_eq]
  ext x
  constructor
  · rintro ⟨hxinside | hxcurve, hxoutside | hxcurve'⟩
    · exact (Set.disjoint_left.mp domains.inside_outside_disjoint hxinside hxoutside).elim
    · exact hxcurve'
    · exact hxcurve
    · exact hxcurve
  · exact fun hxcurve ↦ ⟨Or.inr hxcurve, Or.inr hxcurve⟩

theorem closure_inside_isCompact {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    IsCompact (closure domains.inside) :=
  domains.inside_isBounded.isCompact_closure

theorem inside_eq_connectedComponentIn {r : UnitSphere → Plane} (domains : JordanDomainData r)
    {x : Plane} (hx : x ∈ domains.inside) :
    domains.inside = connectedComponentIn (Set.range r)ᶜ x := by
  apply Set.Subset.antisymm
  · exact domains.inside_isConnected.isPreconnected.subset_connectedComponentIn hx
      domains.inside_subset_complement
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      domains.inside_isOpen domains.outside_isOpen domains.inside_outside_disjoint ?_ ?_
    · rw [← domains.complement_eq]
      exact connectedComponentIn_subset _ _
    · exact ⟨x, mem_connectedComponentIn (domains.inside_subset_complement hx), hx⟩

theorem outside_eq_connectedComponentIn {r : UnitSphere → Plane} (domains : JordanDomainData r)
    {x : Plane} (hx : x ∈ domains.outside) :
    domains.outside = connectedComponentIn (Set.range r)ᶜ x := by
  apply Set.Subset.antisymm
  · exact domains.outside_isConnected.isPreconnected.subset_connectedComponentIn hx
      domains.outside_subset_complement
  · refine isPreconnected_connectedComponentIn.subset_right_of_subset_union
      domains.inside_isOpen domains.outside_isOpen domains.inside_outside_disjoint ?_ ?_
    · rw [← domains.complement_eq]
      exact connectedComponentIn_subset _ _
    · exact ⟨x, mem_connectedComponentIn (domains.outside_subset_complement hx), hx⟩

end JordanDomainData

noncomputable def jordanDomainData (r : UnitSphere → Plane) (embedding : Topology.IsClosedEmbedding r)
    (curve_isCompact : IsCompact (Set.range r)) (curve_isClosed : IsClosed (Set.range r)) :
    JordanDomainData r := by
  let radial_exists :=
    exists_radialExterior_subset_connectedComponentIn_curveComplement r curve_isCompact
  let radius := Classical.choose radial_exists
  have radius_spec := Classical.choose_spec radial_exists
  have radius_pos : 0 < radius := radius_spec.1
  let outside_exists := radius_spec.2
  let outsidePoint := Classical.choose outside_exists
  have outsidePoint_spec := Classical.choose_spec outside_exists
  have outsidePoint_mem : outsidePoint ∈ CurveComplement r := outsidePoint_spec.1
  have radial_subset_outside :
      radialExterior radius ⊆ connectedComponentIn (CurveComplement r) outsidePoint :=
    outsidePoint_spec.2
  let outside := connectedComponentIn (CurveComplement r) outsidePoint
  let inside := otherComponents r outsidePoint
  have outside_isOpen : IsOpen outside := curve_isClosed.isOpen_compl.connectedComponentIn
  have outside_isConnected : IsConnected outside :=
    isConnected_connectedComponentIn_iff.mpr outsidePoint_mem
  have inside_isOpen : IsOpen inside := otherComponents_isOpen r curve_isClosed outsidePoint
  have complement_eq : CurveComplement r = inside ∪ outside :=
    (otherComponents_union r outsidePoint).symm
  have inside_outside_disjoint : Disjoint inside outside :=
    otherComponents_disjoint r outsidePoint
  have inside_isBounded : Bornology.IsBounded inside := by
    apply (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mpr
    refine ⟨radius, ?_⟩
    intro point point_mem_inside
    rw [Metric.mem_closedBall]
    simp only [dist_zero_right]
    by_contra point_not_mem_ball
    have point_mem_exterior : point ∈ radialExterior radius :=
      lt_of_not_ge point_not_mem_ball |>.le
    have point_mem_outside : point ∈ outside := radial_subset_outside point_mem_exterior
    exact Set.disjoint_left.mp inside_outside_disjoint point_mem_inside point_mem_outside
  have complement_component_card :
      Nat.card (ConnectedComponents (CurveComplement r : Set Plane)) = 2 :=
    Submission.JordanCurveExt.jordan_curve r embedding.continuous embedding.injective
  have inside_isConnected : IsConnected inside :=
    otherComponents_isConnected_of_natCard_eq_two r outsidePoint outsidePoint_mem
      complement_component_card
  have curve_isConnected : IsConnected (Set.range r) :=
    embeddedCircle_range_isConnected r embedding
  have inside_compl_isConnected : IsConnected insideᶜ :=
    left_compl_isConnected inside_isOpen outside_isOpen curve_isConnected outside_isConnected
      complement_eq inside_outside_disjoint
  have inside_compl_not_isBounded : ¬Bornology.IsBounded insideᶜ :=
    left_compl_not_isBounded complement_eq inside_outside_disjoint radius_pos
      radial_subset_outside
  have inside_polygon_enclosure : CompactConnectedPolygonEnclosure inside :=
    compactConnectedPolygonEnclosure_of_compl_isConnected_not_isBounded inside_isOpen
      inside_compl_isConnected inside_compl_not_isBounded
  have inside_isSimplyConnected : IsSimplyConnected inside :=
    isSimplyConnected_of_compactConnectedPolygonEnclosure inside_isOpen inside_isConnected
      inside_polygon_enclosure
  have curve_subset_frontiers :=
    curve_subset_both_frontiers_of_embeddedCircle_partition embedding inside_isOpen
      outside_isOpen inside_isConnected.nonempty inside_isBounded complement_eq
      inside_outside_disjoint
  let remainingCore : JordanRemainingCoreData r inside outside := by
    exact
      { curve_subset_frontier_inside := curve_subset_frontiers.1
        curve_subset_frontier_outside := curve_subset_frontiers.2 }
  let core : JordanCoreData r inside outside :=
    remainingCore.toJordanCoreData inside_isConnected inside_isSimplyConnected
  exact JordanRegionData.toJordanDomainData
    (core.toJordanRegionData inside_isOpen outside_isOpen outside_isConnected inside_isBounded
      complement_eq inside_outside_disjoint)
    embedding curve_isCompact curve_isClosed

end Submission
