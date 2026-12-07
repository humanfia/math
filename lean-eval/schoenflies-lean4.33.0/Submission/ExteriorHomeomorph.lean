import Submission.ExteriorInvertedSide

open Set Metric Function Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real OnePoint

namespace Submission

noncomputable section

noncomputable def jordanInsideRiemannDataAt
    {r : UnitSphere → Plane} (domains : JordanDomainData r)
    (basePoint : domains.inside) : JordanInsideRiemannData domains := by
  let complexInside : Set ℂ := planeComplexHomeomorph '' domains.inside
  have complexInside_isOpen : IsOpen complexInside :=
    planeComplexHomeomorph.isOpen_image.mpr domains.inside_isOpen
  have complexInside_isSimplyConnected : IsSimplyConnected complexInside := by
    change IsSimplyConnected (planeComplexHomeomorph '' domains.inside)
    exact planeComplexHomeomorph.isSimplyConnected_image.mpr
      domains.inside_isSimplyConnected
  have complexInside_ne_univ : complexInside ≠ Set.univ := by
    intro complexInside_eq
    apply domains.inside_ne_univ
    ext point
    constructor
    · exact fun _ ↦ Set.mem_univ point
    · intro _
      have image_mem : planeComplexHomeomorph point ∈ complexInside :=
        complexInside_eq.symm ▸ Set.mem_univ _
      obtain ⟨source, source_mem, source_image⟩ := image_mem
      exact planeComplexHomeomorph.injective source_image ▸ source_mem
  have complexBasePoint_mem : planeComplexHomeomorph basePoint ∈ complexInside :=
    ⟨basePoint, basePoint.property, rfl⟩
  have complexDataExists :=
    Complex.exists_riemannHomeomorphData_map_eq_zero complexInside_isOpen
      complexInside_isSimplyConnected complexInside_ne_univ complexBasePoint_mem
  let complexData := Classical.choose complexDataExists
  have complexBasePoint_image := Classical.choose_spec complexDataExists
  let homeomorph : domains.inside ≃ₜ Metric.ball (0 : Plane) 1 :=
    (planeComplexHomeomorph.image domains.inside).trans
      (complexData.homeomorph.trans planeUnitBallComplexHomeomorph.symm)
  refine {
    basePoint := basePoint
    homeomorph := homeomorph
    basePoint_image := ?_
    complexMap := complexData.map
    complexMap_differentiable := complexData.map_differentiable
    complexMap_agrees := ?_
    complexInverseMap := complexData.inverseMap
    complexInverseMap_differentiable := complexData.inverseMap_differentiable
    complexMap_inverse := ?_
    complexInverseMap_map := ?_
    complexInverseMap_deriv_energy := complexData.inverseMap_deriv_energy }
  · change planeComplexLinearIsometry.symm
      (complexData.homeomorph ⟨planeComplexHomeomorph basePoint, complexBasePoint_mem⟩) = 0
    rw [complexData.homeomorph_apply, complexBasePoint_image]
    exact map_zero planeComplexLinearIsometry.symm
  · intro point
    change planeComplexLinearIsometry
        (planeComplexLinearIsometry.symm
          (complexData.homeomorph
            ⟨planeComplexHomeomorph point, ⟨point, point.property, rfl⟩⟩)) =
      complexData.map (planeComplexHomeomorph point)
    rw [planeComplexLinearIsometry.apply_symm_apply, complexData.homeomorph_apply]
  · intro point point_mem
    rw [complexData.inverseMap_of_mem point_mem, ← complexData.homeomorph_apply]
    exact congrArg Subtype.val
      (complexData.homeomorph.apply_symm_apply ⟨point, point_mem⟩)
  · intro point
    have map_mem : complexData.map point ∈ Metric.ball (0 : ℂ) 1 := by
      rw [← complexData.homeomorph_apply]
      exact (complexData.homeomorph point).property
    rw [complexData.inverseMap_of_mem map_mem]
    have target_eq :
        (⟨complexData.map point, map_mem⟩ : Metric.ball (0 : ℂ) 1) =
          complexData.homeomorph point := by
      apply Subtype.ext
      exact (complexData.homeomorph_apply point).symm
    rw [target_eq, complexData.homeomorph.symm_apply_apply]

namespace JordanInsideRiemannData

@[simp]
theorem jordanInsideRiemannDataAt_basePoint
    {r : UnitSphere → Plane} (domains : JordanDomainData r)
    (basePoint : domains.inside) :
    (jordanInsideRiemannDataAt domains basePoint).basePoint = basePoint :=
  rfl

theorem complexInverseMap_zero_eq_basePoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    data.complexInverseMap 0 = planeComplexHomeomorph data.basePoint := by
  let complexBasePoint : complexJordanInside domains :=
    ⟨planeComplexHomeomorph data.basePoint,
      ⟨data.basePoint, data.basePoint.property, rfl⟩⟩
  have inverse_map := data.complexInverseMap_map complexBasePoint
  have map_eq : data.complexMap (complexBasePoint : ℂ) = 0 := by
    change data.complexMap (planeComplexHomeomorph data.basePoint) = 0
    exact data.complexMap_planeComplex_basePoint
  rw [map_eq] at inverse_map
  exact inverse_map

theorem normalizedInversePlaneClosedDiskHomeomorph_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    data.normalizedInversePlaneClosedDiskHomeomorph 0 =
      ⟨data.basePoint, subset_closure data.basePoint.property⟩ := by
  change data.normalizedInversePlaneComplexClosedDiskHomeomorph
      (planeClosedUnitDiskComplexHomeomorph 0) =
    ⟨data.basePoint, subset_closure data.basePoint.property⟩
  rw [data.normalizedInversePlaneComplexClosedDiskHomeomorph_apply]
  have zero_mem_ball : ((0 : ComplexClosedUnitDisk) : ℂ) ∈ Metric.ball 0 1 := by
    simp
  have complex_disk_zero : planeClosedUnitDiskComplexHomeomorph (0 : ClosedUnitDisk) =
      (0 : ComplexClosedUnitDisk) := by
    apply Subtype.ext
    exact map_zero planeComplexLinearIsometry
  rw [complex_disk_zero,
    data.normalizedInversePlaneClosedDiskMap_apply_of_mem_ball 0 zero_mem_ball]
  apply Subtype.ext
  change planeComplexHomeomorph.symm (data.complexInverseMap 0) = data.basePoint
  rw [data.complexInverseMap_zero_eq_basePoint,
    planeComplexHomeomorph.symm_apply_apply]

noncomputable def invertedExteriorZeroRiemannData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    JordanInsideRiemannData data.invertedExteriorJordanDomainData :=
  jordanInsideRiemannDataAt data.invertedExteriorJordanDomainData
    ⟨0, by
      rw [← data.insert_zero_invertedOriginalOutside_eq_invertedInside]
      exact Set.mem_insert 0 data.invertedOriginalOutside⟩

@[simp]
theorem invertedExteriorZeroRiemannData_basePoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    (data.invertedExteriorZeroRiemannData.basePoint : Plane) = 0 :=
  rfl

noncomputable def invertedExteriorInsideHomeomorphData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    JordanInsideHomeomorphData data.invertedExteriorJordanDomainData :=
  data.invertedExteriorZeroRiemannData.jordanInsideHomeomorphData

@[simp]
theorem invertedExteriorInsideHomeomorphData_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    data.invertedExteriorInsideHomeomorphData.homeomorph 0 =
      ⟨0, by
        exact subset_closure (by
          rw [← data.insert_zero_invertedOriginalOutside_eq_invertedInside]
          exact Set.mem_insert 0 data.invertedOriginalOutside)⟩ := by
  rw [invertedExteriorInsideHomeomorphData, jordanInsideHomeomorphData]
  simpa using data.invertedExteriorZeroRiemannData
    |>.normalizedInversePlaneClosedDiskHomeomorph_zero

end JordanInsideRiemannData

def onePointCompactificationSet (source : Set Plane) : Set (OnePoint Plane) :=
  ((↑) : Plane → OnePoint Plane) '' source ∪ {OnePoint.infty}

noncomputable def onePointCoeImageHomeomorph (source : Set Plane) :
    source ≃ₜ (((↑) : Plane → OnePoint Plane) '' source) := by
  let embedding : Topology.IsEmbedding
      (fun point : source ↦ ((point : Plane) : OnePoint Plane)) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  apply embedding.toHomeomorph.trans
  apply Homeomorph.setCongr
  rw [show (fun point : source ↦ ((point : Plane) : OnePoint Plane)) =
      ((↑) : Plane → OnePoint Plane) ∘ ((↑) : source → Plane) from rfl,
    Set.range_comp, Subtype.range_val]

@[simp]
theorem coe_onePointCoeImageHomeomorph_apply
    (source : Set Plane) (point : source) :
    ((onePointCoeImageHomeomorph source point : OnePoint Plane)) =
      ((point : Plane) : OnePoint Plane) :=
  rfl

def onePointCompactificationFinitePart (source : Set Plane) :
    Set (onePointCompactificationSet source) :=
  fun point ↦ (point : OnePoint Plane) ∈
    ((↑) : Plane → OnePoint Plane) '' source

noncomputable def onePointCoeImageFinitePartHomeomorph (source : Set Plane) :
    (((↑) : Plane → OnePoint Plane) '' source) ≃ₜ
      onePointCompactificationFinitePart source where
  toFun point := ⟨⟨point, Or.inl point.property⟩, point.property⟩
  invFun point := ⟨point, point.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    fun_prop
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      fun point ↦ point.property

noncomputable def onePointFinitePartHomeomorph (source : Set Plane) :
    source ≃ₜ onePointCompactificationFinitePart source :=
  (onePointCoeImageHomeomorph source).trans
    (onePointCoeImageFinitePartHomeomorph source)

@[simp]
theorem coe_onePointFinitePartHomeomorph_apply
    (source : Set Plane) (point : source) :
    ((onePointFinitePartHomeomorph source point :
      onePointCompactificationSet source) : OnePoint Plane) =
        ((point : Plane) : OnePoint Plane) :=
  coe_onePointCoeImageHomeomorph_apply source point

@[simp]
theorem coe_onePointFinitePartHomeomorph_symm_apply
    (source : Set Plane) (point : onePointCompactificationFinitePart source) :
    ((((onePointFinitePartHomeomorph source).symm point : source) : Plane) :
      OnePoint Plane) = (point : onePointCompactificationSet source) := by
  have forward_eq := coe_onePointFinitePartHomeomorph_apply source
    ((onePointFinitePartHomeomorph source).symm point)
  rw [(onePointFinitePartHomeomorph source).apply_symm_apply] at forward_eq
  exact forward_eq.symm

theorem onePointCompactificationFinitePart_preimage
    {source target : Set Plane}
    (homeomorph : onePointCompactificationSet source ≃ₜ
      onePointCompactificationSet target)
    (infty_eq : homeomorph ⟨OnePoint.infty, Or.inr rfl⟩ =
      ⟨OnePoint.infty, Or.inr rfl⟩) :
    onePointCompactificationFinitePart source =
      homeomorph ⁻¹' onePointCompactificationFinitePart target := by
  ext point
  constructor
  · intro point_finite
    change (point : OnePoint Plane) ∈
      ((↑) : Plane → OnePoint Plane) '' source at point_finite
    have target_ne_infty :
        ((homeomorph point : onePointCompactificationSet target) : OnePoint Plane) ≠
          OnePoint.infty := by
      intro target_eq_infty
      have mapped_eq : homeomorph point = ⟨OnePoint.infty, Or.inr rfl⟩ :=
        Subtype.ext target_eq_infty
      have point_eq : point = ⟨OnePoint.infty, Or.inr rfl⟩ :=
        homeomorph.injective (mapped_eq.trans infty_eq.symm)
      have point_value_eq := congrArg Subtype.val point_eq
      exact OnePoint.infty_notMem_image_coe
        (point_value_eq ▸ point_finite)
    rcases (homeomorph point).property with target_finite | target_infty
    · exact target_finite
    · exact (target_ne_infty (Set.mem_singleton_iff.mp target_infty)).elim
  · intro target_finite
    change ((homeomorph point : onePointCompactificationSet target) : OnePoint Plane) ∈
      ((↑) : Plane → OnePoint Plane) '' target at target_finite
    rcases point.property with source_finite | source_infty
    · exact source_finite
    · have point_eq : point = ⟨OnePoint.infty, Or.inr rfl⟩ :=
        Subtype.ext (Set.mem_singleton_iff.mp source_infty)
      have mapped_eq : homeomorph point = ⟨OnePoint.infty, Or.inr rfl⟩ := by
        rw [point_eq, infty_eq]
      have target_value_eq := congrArg Subtype.val mapped_eq
      exact (OnePoint.infty_notMem_image_coe
        (target_value_eq ▸ target_finite)).elim

noncomputable def onePointHomeomorphRestrictFinite
    {source target : Set Plane}
    (homeomorph : onePointCompactificationSet source ≃ₜ
      onePointCompactificationSet target)
    (infty_eq : homeomorph ⟨OnePoint.infty, Or.inr rfl⟩ =
      ⟨OnePoint.infty, Or.inr rfl⟩) : source ≃ₜ target :=
  (onePointFinitePartHomeomorph source).trans
    ((homeomorph.sets
      (onePointCompactificationFinitePart_preimage homeomorph infty_eq)).trans
        (onePointFinitePartHomeomorph target).symm)

@[simp]
theorem coe_onePointHomeomorphRestrictFinite_apply
    {source target : Set Plane}
    (homeomorph : onePointCompactificationSet source ≃ₜ
      onePointCompactificationSet target)
    (infty_eq : homeomorph ⟨OnePoint.infty, Or.inr rfl⟩ =
      ⟨OnePoint.infty, Or.inr rfl⟩) (point : source) :
    (((onePointHomeomorphRestrictFinite homeomorph infty_eq point : target) : Plane) :
      OnePoint Plane) =
        (homeomorph ⟨((point : Plane) : OnePoint Plane),
          Or.inl ⟨point, point.property, rfl⟩⟩ :
            onePointCompactificationSet target) :=
  coe_onePointFinitePartHomeomorph_symm_apply target _

theorem planeInversionAroundInverse_zero_eq (point : Plane) :
    planeInversionAroundInverse 0 point = planeInversionAround 0 point := by
  apply planeComplexHomeomorph.injective
  simp [planeInversionAroundInverse, planeInversionAround]

theorem norm_planeInversionAroundInverse_zero (point : Plane) :
    ‖planeInversionAroundInverse 0 point‖ = ‖point‖⁻¹ := by
  rw [planeInversionAroundInverse_zero_eq, norm_planeInversionAround, sub_zero]

theorem image_compactifiedClosedUnitExterior_eq_closedUnitDisk :
    planeOnePointInversionAround 0 '' onePointCompactificationSet ClosedUnitExterior =
      ((↑) : Plane → OnePoint Plane) '' ClosedUnitDisk := by
  ext point
  constructor
  · rintro ⟨sourcePoint, sourcePoint_mem, rfl⟩
    rcases sourcePoint_mem with sourcePoint_mem | sourcePoint_mem
    · obtain ⟨sourcePoint, sourcePoint_exterior, rfl⟩ := sourcePoint_mem
      have sourcePoint_norm_ge : 1 ≤ ‖sourcePoint‖ := by
        rw [← not_lt]
        intro sourcePoint_norm_lt
        exact sourcePoint_exterior (mem_ball_zero_iff.mpr sourcePoint_norm_lt)
      have sourcePoint_ne_zero : sourcePoint ≠ 0 := by
        intro sourcePoint_eq
        rw [sourcePoint_eq, norm_zero] at sourcePoint_norm_ge
        norm_num at sourcePoint_norm_ge
      rw [planeOnePointInversionAround_coe_of_ne sourcePoint_ne_zero]
      refine ⟨planeInversionAround 0 sourcePoint, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, norm_planeInversionAround, sub_zero]
      exact inv_le_one_of_one_le₀ sourcePoint_norm_ge
    · rw [Set.mem_singleton_iff] at sourcePoint_mem
      subst sourcePoint
      rw [planeOnePointInversionAround_infty]
      exact ⟨0, by simp, rfl⟩
  · rintro ⟨targetPoint, targetPoint_disk, rfl⟩
    by_cases targetPoint_eq_zero : targetPoint = 0
    · subst targetPoint
      exact ⟨OnePoint.infty, Or.inr rfl, by simp⟩
    · have targetPoint_norm_pos : 0 < ‖targetPoint‖ :=
        norm_pos_iff.mpr targetPoint_eq_zero
      have targetPoint_norm_le : ‖targetPoint‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp targetPoint_disk
      let sourcePoint := planeInversionAroundInverse 0 targetPoint
      have sourcePoint_exterior : sourcePoint ∈ ClosedUnitExterior := by
        intro sourcePoint_ball
        have sourcePoint_norm_lt : ‖sourcePoint‖ < 1 :=
          mem_ball_zero_iff.mp sourcePoint_ball
        rw [norm_planeInversionAroundInverse_zero] at sourcePoint_norm_lt
        exact (not_lt_of_ge ((one_le_inv₀ targetPoint_norm_pos).mpr targetPoint_norm_le))
          sourcePoint_norm_lt
      refine ⟨(sourcePoint : OnePoint Plane),
        Or.inl ⟨sourcePoint, sourcePoint_exterior, rfl⟩, ?_⟩
      rw [planeOnePointInversionAround_coe_of_ne
        (planeInversionAroundInverse_ne_center_of_ne_zero targetPoint_eq_zero),
        planeInversionAround_apply_inverse targetPoint_eq_zero]

noncomputable def standardCompactifiedExteriorToClosedDiskHomeomorph :
    onePointCompactificationSet ClosedUnitExterior ≃ₜ ClosedUnitDisk :=
  (planeOnePointInversionAround 0 |>.image
    (onePointCompactificationSet ClosedUnitExterior)).trans
      ((Homeomorph.setCongr image_compactifiedClosedUnitExterior_eq_closedUnitDisk).trans
        (onePointCoeImageHomeomorph ClosedUnitDisk).symm)

@[simp]
theorem standardCompactifiedExteriorToClosedDiskHomeomorph_infty :
    standardCompactifiedExteriorToClosedDiskHomeomorph
      ⟨OnePoint.infty, Or.inr rfl⟩ = 0 := by
  simp only [standardCompactifiedExteriorToClosedDiskHomeomorph,
    Homeomorph.trans_apply]
  apply (onePointCoeImageHomeomorph ClosedUnitDisk).injective
  rw [(onePointCoeImageHomeomorph ClosedUnitDisk).apply_symm_apply]
  apply Subtype.ext
  exact planeOnePointInversionAround_infty 0

namespace JordanInsideRiemannData

theorem image_compactifiedOutsideClosure_eq_invertedInsideClosure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    planeOnePointInversionAround data.basePoint ''
        onePointCompactificationSet (OutsideClosure domains) =
      ((↑) : Plane → OnePoint Plane) ''
        InsideClosure data.invertedExteriorJordanDomainData := by
  let loopDomains := data.invertedExteriorJordanDomainData
  ext point
  constructor
  · rintro ⟨sourcePoint, sourcePoint_mem, rfl⟩
    rcases sourcePoint_mem with sourcePoint_mem | sourcePoint_mem
    · obtain ⟨sourcePoint, sourcePoint_closure, rfl⟩ := sourcePoint_mem
      change sourcePoint ∈ closure domains.outside at sourcePoint_closure
      rw [domains.closure_outside_eq] at sourcePoint_closure
      rcases sourcePoint_closure with sourcePoint_outside | sourcePoint_curve
      · rw [planeOnePointInversionAround_coe_of_ne
          (data.outside_subset_compl_basePoint sourcePoint_outside)]
        refine ⟨planeInversionAround data.basePoint sourcePoint, ?_, rfl⟩
        apply subset_closure
        rw [← data.insert_zero_invertedOriginalOutside_eq_invertedInside]
        exact Or.inr ⟨sourcePoint, sourcePoint_outside, rfl⟩
      · obtain ⟨curvePoint, rfl⟩ := sourcePoint_curve
        rw [planeOnePointInversionAround_coe_of_ne (data.curve_ne_basePoint curvePoint)]
        refine ⟨data.invertedExteriorCurveMap curvePoint, ?_, rfl⟩
        change data.invertedExteriorCurveMap curvePoint ∈ closure loopDomains.inside
        rw [loopDomains.closure_inside_eq]
        exact Or.inr ⟨curvePoint, rfl⟩
    · rw [Set.mem_singleton_iff] at sourcePoint_mem
      subst sourcePoint
      rw [planeOnePointInversionAround_infty]
      refine ⟨0, subset_closure ?_, rfl⟩
      rw [← data.insert_zero_invertedOriginalOutside_eq_invertedInside]
      exact Set.mem_insert 0 data.invertedOriginalOutside
  · rintro ⟨targetPoint, targetPoint_closure, rfl⟩
    change targetPoint ∈ closure data.invertedExteriorJordanDomainData.inside at targetPoint_closure
    rw [data.invertedExteriorJordanDomainData.closure_inside_eq] at targetPoint_closure
    rcases targetPoint_closure with targetPoint_inside | targetPoint_curve
    · rw [← data.insert_zero_invertedOriginalOutside_eq_invertedInside] at targetPoint_inside
      rcases targetPoint_inside with targetPoint_eq | targetPoint_outside
      · subst targetPoint
        exact ⟨OnePoint.infty, Or.inr rfl, by simp⟩
      · obtain ⟨sourcePoint, sourcePoint_outside, rfl⟩ := targetPoint_outside
        refine ⟨(sourcePoint : OnePoint Plane), Or.inl ⟨sourcePoint, ?_, rfl⟩, ?_⟩
        · exact subset_closure sourcePoint_outside
        · exact planeOnePointInversionAround_coe_of_ne
            (data.outside_subset_compl_basePoint sourcePoint_outside)
    · obtain ⟨curvePoint, rfl⟩ := targetPoint_curve
      refine ⟨(r curvePoint : OnePoint Plane), Or.inl ⟨r curvePoint, ?_, rfl⟩, ?_⟩
      · change r curvePoint ∈ closure domains.outside
        rw [domains.closure_outside_eq]
        exact Or.inr ⟨curvePoint, rfl⟩
      · exact planeOnePointInversionAround_coe_of_ne (data.curve_ne_basePoint curvePoint)

noncomputable def invertedInsideClosureToCompactifiedOutsideClosureHomeomorph
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    InsideClosure data.invertedExteriorJordanDomainData ≃ₜ
      onePointCompactificationSet (OutsideClosure domains) :=
  (onePointCoeImageHomeomorph
    (InsideClosure data.invertedExteriorJordanDomainData)).trans
      ((Homeomorph.setCongr
        data.image_compactifiedOutsideClosure_eq_invertedInsideClosure.symm).trans
          (planeOnePointInversionAround data.basePoint |>.image
            (onePointCompactificationSet (OutsideClosure domains))).symm)

def invertedExteriorInsideClosureZero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    InsideClosure data.invertedExteriorJordanDomainData :=
  ⟨0, subset_closure (by
    rw [← data.insert_zero_invertedOriginalOutside_eq_invertedInside]
    exact Set.mem_insert 0 data.invertedOriginalOutside)⟩

@[simp]
theorem invertedInsideClosureToCompactifiedOutsideClosureHomeomorph_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    data.invertedInsideClosureToCompactifiedOutsideClosureHomeomorph
        data.invertedExteriorInsideClosureZero =
      ⟨OnePoint.infty, Or.inr rfl⟩ := by
  simp only [invertedInsideClosureToCompactifiedOutsideClosureHomeomorph,
    Homeomorph.trans_apply]
  apply (planeOnePointInversionAround data.basePoint |>.image
    (onePointCompactificationSet (OutsideClosure domains))).injective
  rw [(planeOnePointInversionAround data.basePoint |>.image
    (onePointCompactificationSet (OutsideClosure domains))).apply_symm_apply]
  apply Subtype.ext
  change ((onePointCoeImageHomeomorph
      (InsideClosure data.invertedExteriorJordanDomainData)
        data.invertedExteriorInsideClosureZero : OnePoint Plane)) =
    planeOnePointInversionAround data.basePoint OnePoint.infty
  rw [coe_onePointCoeImageHomeomorph_apply, planeOnePointInversionAround_infty]
  rfl

noncomputable def compactifiedExteriorHomeomorph
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    onePointCompactificationSet ClosedUnitExterior ≃ₜ
      onePointCompactificationSet (OutsideClosure domains) :=
  standardCompactifiedExteriorToClosedDiskHomeomorph.trans
    (data.invertedExteriorInsideHomeomorphData.homeomorph.trans
      data.invertedInsideClosureToCompactifiedOutsideClosureHomeomorph)

@[simp]
theorem compactifiedExteriorHomeomorph_infty
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    data.compactifiedExteriorHomeomorph ⟨OnePoint.infty, Or.inr rfl⟩ =
      ⟨OnePoint.infty, Or.inr rfl⟩ := by
  rw [compactifiedExteriorHomeomorph, Homeomorph.trans_apply,
    Homeomorph.trans_apply,
    standardCompactifiedExteriorToClosedDiskHomeomorph_infty,
    data.invertedExteriorInsideHomeomorphData_zero]
  exact data.invertedInsideClosureToCompactifiedOutsideClosureHomeomorph_zero

noncomputable def exteriorClosedHomeomorph
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    ClosedUnitExterior ≃ₜ OutsideClosure domains :=
  onePointHomeomorphRestrictFinite data.compactifiedExteriorHomeomorph
    data.compactifiedExteriorHomeomorph_infty

noncomputable def standardSphereInversionMap (point : UnitSphere) : UnitSphere :=
  ⟨planeInversionAround 0 point, by
    rw [mem_sphere_zero_iff_norm, norm_planeInversionAround, sub_zero,
      mem_sphere_zero_iff_norm.mp point.property]
    norm_num⟩

theorem standardSphereInversionMap_surjective :
    Function.Surjective standardSphereInversionMap := by
  intro target
  refine ⟨standardSphereInversionMap target, ?_⟩
  apply Subtype.ext
  change planeInversionAround 0 (planeInversionAround 0 target) = target
  rw [← planeInversionAroundInverse_zero_eq]
  apply planeInversionAroundInverse_apply
  intro target_eq_zero
  have target_norm := mem_sphere_zero_iff_norm.mp target.property
  rw [target_eq_zero, norm_zero] at target_norm
  norm_num at target_norm

def compactifiedUnitSpherePoint (point : UnitSphere) :
    onePointCompactificationSet ClosedUnitExterior :=
  ⟨((point : Plane) : OnePoint Plane),
    Or.inl ⟨point, (unitSphereToClosedUnitExterior point).property, rfl⟩⟩

theorem standardCompactifiedExteriorToClosedDiskHomeomorph_unitSphere
    (point : UnitSphere) :
    standardCompactifiedExteriorToClosedDiskHomeomorph
        (compactifiedUnitSpherePoint point) =
      unitSphereToClosedUnitDisk (standardSphereInversionMap point) := by
  simp only [standardCompactifiedExteriorToClosedDiskHomeomorph,
    Homeomorph.trans_apply]
  apply (onePointCoeImageHomeomorph ClosedUnitDisk).injective
  rw [(onePointCoeImageHomeomorph ClosedUnitDisk).apply_symm_apply]
  apply Subtype.ext
  change planeOnePointInversionAround 0 (point : OnePoint Plane) =
    ((standardSphereInversionMap point : Plane) : OnePoint Plane)
  rw [planeOnePointInversionAround_coe_of_ne]
  · rfl
  · intro point_eq_zero
    have point_norm := mem_sphere_zero_iff_norm.mp point.property
    rw [point_eq_zero, norm_zero] at point_norm
    norm_num at point_norm

def invertedExteriorCurveClosurePoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : UnitSphere) :
    InsideClosure data.invertedExteriorJordanDomainData :=
  ⟨data.invertedExteriorCurveMap point, by
    change data.invertedExteriorCurveMap point ∈
      closure data.invertedExteriorJordanDomainData.inside
    rw [data.invertedExteriorJordanDomainData.closure_inside_eq]
    exact Or.inr ⟨point, rfl⟩⟩

def originalCurveOutsideClosurePoint
    {r : UnitSphere → Plane} (domains : JordanDomainData r) (point : UnitSphere) :
    OutsideClosure domains :=
  ⟨r point, by
    change r point ∈ closure domains.outside
    rw [domains.closure_outside_eq]
    exact Or.inr ⟨point, rfl⟩⟩

theorem invertedInsideClosureToCompactifiedOutsideClosureHomeomorph_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : UnitSphere) :
    data.invertedInsideClosureToCompactifiedOutsideClosureHomeomorph
        (data.invertedExteriorCurveClosurePoint point) =
      ⟨((r point : Plane) : OnePoint Plane),
        Or.inl ⟨(r point : Plane),
          (originalCurveOutsideClosurePoint domains point).property, rfl⟩⟩ := by
  simp only [invertedInsideClosureToCompactifiedOutsideClosureHomeomorph,
    Homeomorph.trans_apply]
  apply (planeOnePointInversionAround data.basePoint |>.image
    (onePointCompactificationSet (OutsideClosure domains))).injective
  rw [(planeOnePointInversionAround data.basePoint |>.image
    (onePointCompactificationSet (OutsideClosure domains))).apply_symm_apply]
  apply Subtype.ext
  change ((onePointCoeImageHomeomorph
      (InsideClosure data.invertedExteriorJordanDomainData)
        (data.invertedExteriorCurveClosurePoint point) : OnePoint Plane)) =
    planeOnePointInversionAround data.basePoint (r point : OnePoint Plane)
  rw [planeOnePointInversionAround_coe_of_ne (data.curve_ne_basePoint point)]
  exact coe_onePointCoeImageHomeomorph_apply
    (InsideClosure data.invertedExteriorJordanDomainData) _ |>.symm

theorem compactifiedExteriorHomeomorph_unitSphere
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : UnitSphere) :
    data.compactifiedExteriorHomeomorph (compactifiedUnitSpherePoint point) =
      data.invertedInsideClosureToCompactifiedOutsideClosureHomeomorph
        (data.invertedExteriorInsideHomeomorphData.homeomorph
          (unitSphereToClosedUnitDisk (standardSphereInversionMap point))) := by
  rw [compactifiedExteriorHomeomorph, Homeomorph.trans_apply,
    Homeomorph.trans_apply,
    standardCompactifiedExteriorToClosedDiskHomeomorph_unitSphere]

theorem outsideBoundaryMap_exteriorClosedHomeomorph_eq
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (sourcePoint curvePoint : UnitSphere)
    (inside_eq :
      data.invertedExteriorInsideHomeomorphData.homeomorph
          (unitSphereToClosedUnitDisk (standardSphereInversionMap sourcePoint)) =
        data.invertedExteriorCurveClosurePoint curvePoint) :
    outsideBoundaryMap domains data.exteriorClosedHomeomorph sourcePoint = r curvePoint := by
  apply OnePoint.coe_injective
  calc
    ((outsideBoundaryMap domains data.exteriorClosedHomeomorph sourcePoint : Plane) :
        OnePoint Plane) =
      data.compactifiedExteriorHomeomorph (compactifiedUnitSpherePoint sourcePoint) :=
        coe_onePointHomeomorphRestrictFinite_apply
          data.compactifiedExteriorHomeomorph data.compactifiedExteriorHomeomorph_infty
          (unitSphereToClosedUnitExterior sourcePoint)
    _ = data.invertedInsideClosureToCompactifiedOutsideClosureHomeomorph
        (data.invertedExteriorInsideHomeomorphData.homeomorph
          (unitSphereToClosedUnitDisk (standardSphereInversionMap sourcePoint))) :=
      congrArg Subtype.val (data.compactifiedExteriorHomeomorph_unitSphere sourcePoint)
    _ = data.invertedInsideClosureToCompactifiedOutsideClosureHomeomorph
        (data.invertedExteriorCurveClosurePoint curvePoint) :=
      congrArg Subtype.val
        (congrArg data.invertedInsideClosureToCompactifiedOutsideClosureHomeomorph inside_eq)
    _ = ((r curvePoint : Plane) : OnePoint Plane) :=
      congrArg Subtype.val
        (data.invertedInsideClosureToCompactifiedOutsideClosureHomeomorph_curve curvePoint)

theorem outsideBoundaryMap_exteriorClosedHomeomorph_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Set.range (outsideBoundaryMap domains data.exteriorClosedHomeomorph) = Set.range r := by
  apply Set.Subset.antisymm
  · rintro target ⟨sourcePoint, rfl⟩
    have boundary_mem : insideBoundaryMap data.invertedExteriorJordanDomainData
        data.invertedExteriorInsideHomeomorphData.homeomorph
          (standardSphereInversionMap sourcePoint) ∈
        Set.range data.invertedExteriorCurveMap := by
      rw [← data.invertedExteriorInsideHomeomorphData.boundary_range]
      exact ⟨standardSphereInversionMap sourcePoint, rfl⟩
    obtain ⟨curvePoint, curve_eq⟩ := boundary_mem
    refine ⟨curvePoint, (data.outsideBoundaryMap_exteriorClosedHomeomorph_eq
      sourcePoint curvePoint ?_).symm⟩
    apply Subtype.ext
    exact curve_eq.symm
  · rintro target ⟨curvePoint, rfl⟩
    have inverted_curve_mem : data.invertedExteriorCurveMap curvePoint ∈
        Set.range (insideBoundaryMap data.invertedExteriorJordanDomainData
          data.invertedExteriorInsideHomeomorphData.homeomorph) := by
      rw [data.invertedExteriorInsideHomeomorphData.boundary_range]
      exact ⟨curvePoint, rfl⟩
    obtain ⟨invertedSpherePoint, invertedSpherePoint_eq⟩ := inverted_curve_mem
    obtain ⟨sourcePoint, sourcePoint_eq⟩ :=
      standardSphereInversionMap_surjective invertedSpherePoint
    refine ⟨sourcePoint, data.outsideBoundaryMap_exteriorClosedHomeomorph_eq
      sourcePoint curvePoint ?_⟩
    apply Subtype.ext
    rw [sourcePoint_eq]
    exact invertedSpherePoint_eq

noncomputable def jordanOutsideHomeomorphData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) : JordanOutsideHomeomorphData domains where
  homeomorph := data.exteriorClosedHomeomorph
  boundary_range := data.outsideBoundaryMap_exteriorClosedHomeomorph_range

end JordanInsideRiemannData

end

end Submission
