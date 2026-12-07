import Submission.ExteriorOnePointInversion

open Set Metric Function Filter Complex
open scoped ENNReal NNReal Topology Real OnePoint

namespace Submission

noncomputable section

noncomputable def planeInversionAroundInverse (center point : Plane) : Plane :=
  planeComplexHomeomorph.symm
    ((planeComplexHomeomorph point)⁻¹ + planeComplexHomeomorph center)

theorem planeInversionAround_ne_zero_of_ne
    {center point : Plane} (point_ne_center : point ≠ center) :
    planeInversionAround center point ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_planeInversionAround]
  exact inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr point_ne_center))

theorem planeInversionAroundInverse_ne_center_of_ne_zero
    {center point : Plane} (point_ne_zero : point ≠ 0) :
    planeInversionAroundInverse center point ≠ center := by
  intro inverse_eq
  have complex_eq := congrArg planeComplexHomeomorph inverse_eq
  simp only [planeInversionAroundInverse, planeComplexHomeomorph.apply_symm_apply] at complex_eq
  have inverse_eq_zero : (planeComplexHomeomorph point)⁻¹ = 0 := add_eq_right.mp complex_eq
  have point_complex_ne : planeComplexHomeomorph point ≠ 0 := by
    intro point_complex_eq
    apply point_ne_zero
    apply planeComplexHomeomorph.injective
    simpa using point_complex_eq
  exact inv_ne_zero point_complex_ne inverse_eq_zero

theorem planeInversionAround_apply_inverse
    {center point : Plane} (point_ne_zero : point ≠ 0) :
    planeInversionAround center (planeInversionAroundInverse center point) = point := by
  apply planeComplexHomeomorph.injective
  simp only [planeInversionAround, planeInversionAroundInverse,
    planeComplexHomeomorph.apply_symm_apply]
  have point_complex_ne : planeComplexHomeomorph point ≠ 0 :=
    fun point_complex_eq ↦ point_ne_zero (planeComplexHomeomorph.injective (by
      simpa using point_complex_eq))
  rw [add_sub_cancel_right, inv_inv]

theorem planeInversionAroundInverse_apply
    {center point : Plane} (point_ne_center : point ≠ center) :
    planeInversionAroundInverse center (planeInversionAround center point) = point := by
  apply planeComplexHomeomorph.injective
  simp only [planeInversionAroundInverse, planeInversionAround,
    planeComplexHomeomorph.apply_symm_apply]
  have difference_ne :
      planeComplexHomeomorph point - planeComplexHomeomorph center ≠ 0 := by
    rw [sub_ne_zero]
    exact fun values_eq ↦ point_ne_center (planeComplexHomeomorph.injective values_eq)
  simp only [inv_inv]
  ring

theorem planeInversionAroundInverse_continuousOn (center : Plane) :
    ContinuousOn (planeInversionAroundInverse center) ({0}ᶜ : Set Plane) := by
  intro point point_ne_zero
  have complex_point_ne : planeComplexHomeomorph point ≠ 0 :=
    fun point_complex_eq ↦ point_ne_zero (planeComplexHomeomorph.injective (by
      simpa using point_complex_eq))
  have inverse_continuous : ContinuousAt
      (fun nearby : Plane ↦ (planeComplexHomeomorph nearby)⁻¹) point := by
    have complex_inverse_continuous : ContinuousAt (fun value : ℂ ↦ value⁻¹)
        (planeComplexHomeomorph point) := continuousAt_inv₀ complex_point_ne
    simpa only [Function.comp_def] using complex_inverse_continuous.comp (x := point)
      planeComplexHomeomorph.continuous.continuousAt
  have translated_continuous : ContinuousAt
      (fun nearby : Plane ↦
        (planeComplexHomeomorph nearby)⁻¹ + planeComplexHomeomorph center) point :=
    inverse_continuous.add continuousAt_const
  have plane_continuous : ContinuousAt (planeInversionAroundInverse center) point := by
    change ContinuousAt (fun nearby : Plane ↦ planeComplexHomeomorph.symm
      ((planeComplexHomeomorph nearby)⁻¹ + planeComplexHomeomorph center)) point
    simpa only [Function.comp_def] using
      planeComplexHomeomorph.symm.continuous.continuousAt.comp (x := point)
        translated_continuous
  exact plane_continuous.continuousWithinAt

noncomputable def planeInversionAwayCenterHomeomorph (center : Plane) :
    ({center}ᶜ : Set Plane) ≃ₜ ({0}ᶜ : Set Plane) where
  toFun point :=
    ⟨planeInversionAround center point,
      by simpa only [mem_compl_iff, mem_singleton_iff] using
        planeInversionAround_ne_zero_of_ne point.property⟩
  invFun point :=
    ⟨planeInversionAroundInverse center point,
      by simpa only [mem_compl_iff, mem_singleton_iff] using
        planeInversionAroundInverse_ne_center_of_ne_zero point.property⟩
  left_inv point := Subtype.ext (planeInversionAroundInverse_apply point.property)
  right_inv point := Subtype.ext (planeInversionAround_apply_inverse point.property)
  continuous_toFun := (planeInversionAround_continuousOn center).restrict.subtype_mk _
  continuous_invFun := (planeInversionAroundInverse_continuousOn center).restrict.subtype_mk _

theorem planeInversionAround_isOpen_image
    {center : Plane} {source : Set Plane} (source_isOpen : IsOpen source)
    (source_avoids_center : source ⊆ ({center}ᶜ : Set Plane)) :
    IsOpen (planeInversionAround center '' source) := by
  let sourceInPunctured : Set ({center}ᶜ : Set Plane) :=
    ((↑) : ({center}ᶜ : Set Plane) → Plane) ⁻¹' source
  have sourceInPunctured_isOpen : IsOpen sourceInPunctured :=
    source_isOpen.preimage continuous_subtype_val
  have targetInPunctured_isOpen : IsOpen
      (planeInversionAwayCenterHomeomorph center '' sourceInPunctured) :=
    (planeInversionAwayCenterHomeomorph center).isOpen_image.mpr sourceInPunctured_isOpen
  have ambient_image_isOpen : IsOpen
      (((↑) : ({0}ᶜ : Set Plane) → Plane) ''
        (planeInversionAwayCenterHomeomorph center '' sourceInPunctured)) :=
    (show IsOpenMap ((↑) : ({(0 : Plane)}ᶜ : Set Plane) → Plane) from
      (show IsOpen ({(0 : Plane)}ᶜ : Set Plane) from isOpen_compl_singleton)
        |>.isOpenMap_subtype_val) _ targetInPunctured_isOpen
  convert ambient_image_isOpen using 1
  ext point
  constructor
  · rintro ⟨sourcePoint, sourcePoint_mem, rfl⟩
    let puncturedSource : ({center}ᶜ : Set Plane) :=
      ⟨sourcePoint, source_avoids_center sourcePoint_mem⟩
    let puncturedTarget := planeInversionAwayCenterHomeomorph center puncturedSource
    refine ⟨puncturedTarget, ⟨puncturedSource, sourcePoint_mem, rfl⟩, rfl⟩
  · rintro ⟨targetPoint, ⟨sourcePoint, sourcePoint_mem, targetPoint_eq⟩, rfl⟩
    refine ⟨sourcePoint, sourcePoint_mem, ?_⟩
    exact congrArg Subtype.val targetPoint_eq

namespace JordanInsideRiemannData

theorem curve_ne_basePoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : UnitSphere) :
    r point ≠ (data.basePoint : Plane) := by
  intro curve_eq_basePoint
  exact Set.disjoint_left.mp domains.curve_disjoint_inside ⟨point, rfl⟩
    (curve_eq_basePoint.symm ▸ data.basePoint.property)

noncomputable def invertedExteriorCurveMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : UnitSphere) : Plane :=
  planeInversionAround data.basePoint (r point)

theorem invertedExteriorCurveMap_continuous
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Continuous data.invertedExteriorCurveMap := by
  change Continuous (planeInversionAround data.basePoint ∘ r)
  exact (planeInversionAround_continuousOn data.basePoint).comp_continuous
    domains.embedding.continuous data.curve_ne_basePoint

theorem invertedExteriorCurveMap_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Function.Injective data.invertedExteriorCurveMap := by
  intro left right values_eq
  apply domains.embedding.injective
  exact planeInversionAround_injOn data.basePoint (data.curve_ne_basePoint left)
    (data.curve_ne_basePoint right) values_eq

theorem invertedExteriorCurveMap_isClosedEmbedding
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Topology.IsClosedEmbedding data.invertedExteriorCurveMap := by
  letI : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
  exact data.invertedExteriorCurveMap_continuous.isClosedEmbedding
    data.invertedExteriorCurveMap_injective

theorem invertedExteriorCurveMap_range_isCompact
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    IsCompact (Set.range data.invertedExteriorCurveMap) := by
  rw [← Set.image_univ]
  exact isCompact_univ.image data.invertedExteriorCurveMap_continuous

theorem invertedExteriorCurveMap_range_isClosed
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    IsClosed (Set.range data.invertedExteriorCurveMap) :=
  data.invertedExteriorCurveMap_range_isCompact.isClosed

noncomputable def invertedExteriorJordanDomainData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    JordanDomainData data.invertedExteriorCurveMap :=
  jordanDomainData data.invertedExteriorCurveMap
    data.invertedExteriorCurveMap_isClosedEmbedding
    data.invertedExteriorCurveMap_range_isCompact
    data.invertedExteriorCurveMap_range_isClosed

noncomputable def invertedOriginalOutside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) : Set Plane :=
  planeInversionAround data.basePoint '' domains.outside

theorem outside_subset_compl_basePoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    domains.outside ⊆ ({(data.basePoint : Plane)}ᶜ : Set Plane) := by
  intro point point_outside point_eq_basePoint
  exact Set.disjoint_left.mp domains.inside_outside_disjoint data.basePoint.property
    (point_eq_basePoint ▸ point_outside)

theorem invertedOriginalOutside_isOpen
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    IsOpen data.invertedOriginalOutside :=
  planeInversionAround_isOpen_image domains.outside_isOpen data.outside_subset_compl_basePoint

theorem invertedOriginalOutside_isConnected
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    IsConnected data.invertedOriginalOutside := by
  exact domains.outside_isConnected.image (planeInversionAround data.basePoint)
    ((planeInversionAround_continuousOn data.basePoint).mono
      data.outside_subset_compl_basePoint)

theorem invertedOriginalOutside_isBounded
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Bornology.IsBounded data.invertedOriginalOutside := by
  obtain ⟨radius, radius_pos, radius_ball⟩ :=
    Metric.mem_nhds_iff.mp (domains.inside_isOpen.mem_nhds data.basePoint.property)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨radius⁻¹, ?_⟩
  rintro point ⟨sourcePoint, sourcePoint_outside, rfl⟩
  have sourcePoint_ne_pole := data.outside_subset_compl_basePoint sourcePoint_outside
  have sourcePoint_dist_pos : 0 < dist sourcePoint data.basePoint :=
    dist_pos.mpr sourcePoint_ne_pole
  have radius_le_dist : radius ≤ dist sourcePoint data.basePoint := by
    apply le_of_not_gt
    intro sourcePoint_close
    exact Set.disjoint_left.mp domains.inside_outside_disjoint
      (radius_ball (Metric.mem_ball.mpr sourcePoint_close)) sourcePoint_outside
  rw [norm_planeInversionAround, ← dist_eq_norm]
  exact (inv_le_inv₀ sourcePoint_dist_pos radius_pos).mpr radius_le_dist

theorem invertedOriginalOutside_subset_curveComplement
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    data.invertedOriginalOutside ⊆ (Set.range data.invertedExteriorCurveMap)ᶜ := by
  rintro point ⟨sourcePoint, sourcePoint_outside, rfl⟩ point_curve
  obtain ⟨curvePoint, curve_eq⟩ := point_curve
  have sourcePoint_ne_pole := data.outside_subset_compl_basePoint sourcePoint_outside
  have source_eq_curve : sourcePoint = r curvePoint :=
    planeInversionAround_injOn data.basePoint sourcePoint_ne_pole
      (data.curve_ne_basePoint curvePoint)
      (by simpa only [invertedExteriorCurveMap] using curve_eq.symm)
  exact Set.disjoint_left.mp domains.curve_disjoint_outside ⟨curvePoint, source_eq_curve.symm⟩
    sourcePoint_outside

theorem zero_mem_invertedExteriorCurveComplement
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    (0 : Plane) ∈ (Set.range data.invertedExteriorCurveMap)ᶜ := by
  intro zero_curve
  obtain ⟨curvePoint, curve_eq⟩ := zero_curve
  exact planeInversionAround_ne_zero_of_ne (data.curve_ne_basePoint curvePoint)
    (by simpa only [invertedExteriorCurveMap] using curve_eq)

end JordanInsideRiemannData

end

end Submission
