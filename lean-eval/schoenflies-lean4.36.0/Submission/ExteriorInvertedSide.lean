import Submission.ExteriorInvertedCurve

open Set Metric Function Filter Complex
open scoped ENNReal NNReal Topology Real OnePoint

namespace Submission

noncomputable section

namespace JordanDomainData

theorem outside_eq_compl_closure_inside
    {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    domains.outside = (closure domains.inside)ᶜ := by
  rw [domains.closure_inside_eq]
  ext point
  constructor
  · intro point_outside point_mem_closure
    rcases point_mem_closure with point_inside | point_curve
    · exact Set.disjoint_left.mp domains.inside_outside_disjoint point_inside point_outside
    · exact Set.disjoint_left.mp domains.curve_disjoint_outside point_curve point_outside
  · intro point_not_closure
    have point_not_curve : point ∉ Set.range r := by
      intro point_curve
      exact point_not_closure (Or.inr point_curve)
    have point_mem_complement : point ∈ domains.inside ∪ domains.outside := by
      rw [← domains.complement_eq]
      exact point_not_curve
    rcases point_mem_complement with point_inside | point_outside
    · exact (point_not_closure (Or.inl point_inside)).elim
    · exact point_outside

end JordanDomainData

namespace JordanInsideRiemannData

def compactifiedOriginalOutside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (_data : JordanInsideRiemannData domains) : Set (OnePoint Plane) :=
  ((↑) : Plane → OnePoint Plane) '' domains.outside ∪ {OnePoint.infty}

theorem compactifiedOriginalOutside_isOpen
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    IsOpen data.compactifiedOriginalOutside := by
  rw [compactifiedOriginalOutside, domains.outside_eq_compl_closure_inside,
    ← OnePoint.compl_image_coe]
  exact (OnePoint.isClosed_image_coe.mpr
    ⟨isClosed_closure, domains.closure_inside_isCompact⟩).isOpen_compl

theorem image_compactifiedOriginalOutside_eq
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    planeOnePointInversionAround data.basePoint '' data.compactifiedOriginalOutside =
      ((↑) : Plane → OnePoint Plane) '' insert 0 data.invertedOriginalOutside := by
  ext point
  constructor
  · rintro ⟨sourcePoint, sourcePoint_mem, rfl⟩
    rcases sourcePoint_mem with sourcePoint_mem | sourcePoint_mem
    · obtain ⟨sourcePoint, sourcePoint_outside, rfl⟩ := sourcePoint_mem
      rw [planeOnePointInversionAround_coe_of_ne
        (data.outside_subset_compl_basePoint sourcePoint_outside)]
      exact ⟨planeInversionAround data.basePoint sourcePoint,
        Or.inr ⟨sourcePoint, sourcePoint_outside, rfl⟩, rfl⟩
    · rw [Set.mem_singleton_iff] at sourcePoint_mem
      subst sourcePoint
      rw [planeOnePointInversionAround_infty]
      exact ⟨0, Or.inl rfl, rfl⟩
  · rintro ⟨targetPoint, targetPoint_mem, rfl⟩
    rcases targetPoint_mem with targetPoint_eq | targetPoint_mem
    · subst targetPoint
      exact ⟨OnePoint.infty, Or.inr rfl, by simp⟩
    · obtain ⟨sourcePoint, sourcePoint_outside, rfl⟩ := targetPoint_mem
      refine ⟨(sourcePoint : OnePoint Plane),
        Or.inl ⟨sourcePoint, sourcePoint_outside, rfl⟩, ?_⟩
      exact planeOnePointInversionAround_coe_of_ne
        (data.outside_subset_compl_basePoint sourcePoint_outside)

theorem insert_zero_invertedOriginalOutside_isOpen
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    IsOpen (insert 0 data.invertedOriginalOutside) := by
  apply OnePoint.isOpen_image_coe.mp
  rw [← data.image_compactifiedOriginalOutside_eq]
  exact (planeOnePointInversionAround data.basePoint).isOpen_image.mpr
    data.compactifiedOriginalOutside_isOpen

theorem zero_mem_closure_invertedOriginalOutside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    (0 : Plane) ∈ closure data.invertedOriginalOutside := by
  rw [Metric.mem_closure_iff]
  intro epsilon epsilon_pos
  have exists_far : ∃ sourcePoint ∈ domains.outside,
      sourcePoint ∉ Metric.closedBall (data.basePoint : Plane) epsilon⁻¹ := by
    by_contra no_far_point
    apply domains.outside_not_isBounded
    apply Metric.isBounded_closedBall.subset
    intro sourcePoint sourcePoint_outside
    by_contra sourcePoint_far
    exact no_far_point ⟨sourcePoint, sourcePoint_outside, sourcePoint_far⟩
  obtain ⟨sourcePoint, sourcePoint_outside, sourcePoint_far⟩ := exists_far
  refine ⟨planeInversionAround data.basePoint sourcePoint,
    ⟨sourcePoint, sourcePoint_outside, rfl⟩, ?_⟩
  have sourcePoint_ne_basePoint :=
    data.outside_subset_compl_basePoint sourcePoint_outside
  have sourcePoint_norm_pos : 0 < ‖sourcePoint - data.basePoint‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr sourcePoint_ne_basePoint)
  have reciprocal_lt_norm : epsilon⁻¹ < ‖sourcePoint - data.basePoint‖ := by
    rw [← dist_eq_norm]
    exact lt_of_not_ge (fun distance_le ↦ sourcePoint_far
      (Metric.mem_closedBall.mpr distance_le))
  rw [dist_zero_left, norm_planeInversionAround]
  exact (inv_lt_comm₀ sourcePoint_norm_pos epsilon_pos).mpr reciprocal_lt_norm

theorem insert_zero_invertedOriginalOutside_isConnected
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    IsConnected (insert 0 data.invertedOriginalOutside) := by
  apply data.invertedOriginalOutside_isConnected.subset_closure
  · exact Set.subset_insert 0 data.invertedOriginalOutside
  · intro point point_mem
    rcases point_mem with point_eq | point_mem
    · simpa [point_eq] using data.zero_mem_closure_invertedOriginalOutside
    · exact subset_closure point_mem

theorem insert_zero_invertedOriginalOutside_isBounded
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Bornology.IsBounded (insert 0 data.invertedOriginalOutside) :=
  data.invertedOriginalOutside_isBounded.insert 0

def transformedPuncturedInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) : Set Plane :=
  planeInversionAround data.basePoint ''
    (domains.inside \ {(data.basePoint : Plane)})

theorem transformedPuncturedInside_isOpen
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    IsOpen data.transformedPuncturedInside := by
  apply planeInversionAround_isOpen_image
  · exact domains.inside_isOpen.sdiff isClosed_singleton
  · intro point point_mem
    exact point_mem.2

theorem transformedPuncturedInside_subset_curveComplement
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    data.transformedPuncturedInside ⊆
      (Set.range data.invertedExteriorCurveMap)ᶜ := by
  rintro point ⟨sourcePoint, ⟨sourcePoint_inside, sourcePoint_ne_basePoint⟩, rfl⟩
    point_curve
  obtain ⟨curvePoint, curve_eq⟩ := point_curve
  have source_eq_curve : sourcePoint = r curvePoint :=
    planeInversionAround_injOn data.basePoint sourcePoint_ne_basePoint
      (data.curve_ne_basePoint curvePoint)
      (by simpa only [invertedExteriorCurveMap] using curve_eq.symm)
  exact Set.disjoint_left.mp domains.curve_disjoint_inside
    ⟨curvePoint, source_eq_curve.symm⟩ sourcePoint_inside

theorem zeroAdjoinedOutside_disjoint_transformedPuncturedInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Disjoint (insert 0 data.invertedOriginalOutside) data.transformedPuncturedInside := by
  rw [Set.disjoint_left]
  intro point point_mem transformed_mem
  rcases point_mem with point_eq | point_outside
  · subst point
    obtain ⟨sourcePoint, ⟨_, sourcePoint_ne_basePoint⟩, sourcePoint_eq⟩ := transformed_mem
    exact planeInversionAround_ne_zero_of_ne sourcePoint_ne_basePoint sourcePoint_eq
  · obtain ⟨outsidePoint, outsidePoint_mem, outsidePoint_eq⟩ := point_outside
    obtain ⟨insidePoint, ⟨insidePoint_mem, insidePoint_ne_basePoint⟩,
      insidePoint_eq⟩ := transformed_mem
    have points_eq : outsidePoint = insidePoint :=
      planeInversionAround_injOn data.basePoint
        (data.outside_subset_compl_basePoint outsidePoint_mem) insidePoint_ne_basePoint
        (outsidePoint_eq.trans insidePoint_eq.symm)
    exact Set.disjoint_left.mp domains.inside_outside_disjoint insidePoint_mem
      (points_eq ▸ outsidePoint_mem)

theorem invertedExteriorCurveComplement_eq
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    (Set.range data.invertedExteriorCurveMap)ᶜ =
      insert 0 data.invertedOriginalOutside ∪ data.transformedPuncturedInside := by
  apply Set.Subset.antisymm
  · intro point point_not_curve
    by_cases point_eq_zero : point = 0
    · exact Or.inl (point_eq_zero ▸ Set.mem_insert 0 data.invertedOriginalOutside)
    · let sourcePoint := planeInversionAroundInverse data.basePoint point
      have sourcePoint_ne_basePoint : sourcePoint ≠ data.basePoint :=
        planeInversionAroundInverse_ne_center_of_ne_zero point_eq_zero
      have sourcePoint_not_curve : sourcePoint ∉ Set.range r := by
        rintro ⟨curvePoint, curve_eq⟩
        apply point_not_curve
        refine ⟨curvePoint, ?_⟩
        rw [invertedExteriorCurveMap, curve_eq]
        exact planeInversionAround_apply_inverse point_eq_zero
      have sourcePoint_mem : sourcePoint ∈ domains.inside ∪ domains.outside := by
        rw [← domains.complement_eq]
        exact sourcePoint_not_curve
      rcases sourcePoint_mem with sourcePoint_inside | sourcePoint_outside
      · exact Or.inr ⟨sourcePoint, ⟨sourcePoint_inside, sourcePoint_ne_basePoint⟩,
          planeInversionAround_apply_inverse point_eq_zero⟩
      · exact Or.inl (Or.inr ⟨sourcePoint, sourcePoint_outside,
          planeInversionAround_apply_inverse point_eq_zero⟩)
  · intro point point_mem
    rcases point_mem with point_mem | point_mem
    · rcases point_mem with point_eq | point_mem
      · simpa [point_eq] using data.zero_mem_invertedExteriorCurveComplement
      · exact data.invertedOriginalOutside_subset_curveComplement point_mem
    · exact data.transformedPuncturedInside_subset_curveComplement point_mem

theorem insert_zero_invertedOriginalOutside_eq_invertedInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    insert 0 data.invertedOriginalOutside =
      data.invertedExteriorJordanDomainData.inside := by
  let loopDomains := data.invertedExteriorJordanDomainData
  have candidate_cover : insert 0 data.invertedOriginalOutside ⊆
      loopDomains.inside ∪ loopDomains.outside := by
    rw [← loopDomains.complement_eq, data.invertedExteriorCurveComplement_eq]
    exact Set.subset_union_left
  have side_dichotomy : insert 0 data.invertedOriginalOutside ⊆ loopDomains.inside ∨
      insert 0 data.invertedOriginalOutside ⊆ loopDomains.outside :=
    IsPreconnected.subset_or_subset loopDomains.inside_isOpen loopDomains.outside_isOpen
      loopDomains.inside_outside_disjoint candidate_cover
      data.insert_zero_invertedOriginalOutside_isConnected.isPreconnected
  rcases side_dichotomy with candidate_subset_inside | candidate_subset_outside
  · apply Set.Subset.antisymm candidate_subset_inside
    apply loopDomains.inside_isConnected.isPreconnected.subset_left_of_subset_union
      data.insert_zero_invertedOriginalOutside_isOpen
      data.transformedPuncturedInside_isOpen
      data.zeroAdjoinedOutside_disjoint_transformedPuncturedInside
    · rw [← data.invertedExteriorCurveComplement_eq]
      exact loopDomains.inside_subset_complement
    · exact ⟨0, candidate_subset_inside (Set.mem_insert 0 data.invertedOriginalOutside),
        Set.mem_insert 0 data.invertedOriginalOutside⟩
  · have outside_subset_candidate : loopDomains.outside ⊆
        insert 0 data.invertedOriginalOutside := by
      apply loopDomains.outside_isConnected.isPreconnected.subset_left_of_subset_union
        data.insert_zero_invertedOriginalOutside_isOpen
        data.transformedPuncturedInside_isOpen
        data.zeroAdjoinedOutside_disjoint_transformedPuncturedInside
      · rw [← data.invertedExteriorCurveComplement_eq]
        exact loopDomains.outside_subset_complement
      · exact ⟨0, candidate_subset_outside (Set.mem_insert 0 data.invertedOriginalOutside),
          Set.mem_insert 0 data.invertedOriginalOutside⟩
    exfalso
    apply (loopDomains.outside_not_isBounded)
    exact data.insert_zero_invertedOriginalOutside_isBounded.subset outside_subset_candidate

end JordanInsideRiemannData

end

end Submission
